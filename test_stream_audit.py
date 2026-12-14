"""Offline only. Use env -i, and never open a real connection or run the audit."""
import contextlib
from concurrent.futures import ThreadPoolExecutor
import copy
from email.message import Message
import http.client
import io
import json
import threading
import unittest
import urllib.error
from unittest.mock import patch

import stream_audit as s

KEY = "fake-unit-test-key"
SCHEMA = {"type": "object", "properties": {"ok": {"type": "boolean"}}, "required": ["ok"],
          "additionalProperties": False}
PAYLOAD = {"input": [{"role": "user", "content": [{"type": "input_text", "text": "fixture"}]}],
           "model": "fixture-model", "reasoning": {"effort": "medium"}, "store": False, "tools": [],
           "text": {"format": {"type": "json_schema", "strict": True, "schema": SCHEMA}}}
PART = {"type": "output_text", "text": '{"ok": true}'}
MESSAGE = {"id": "message", "type": "message", "role": "assistant", "status": "completed",
           "content": [PART]}
CREATED = {"object": "response", "id": "resp_fixture", "model": "fixture-model",
           "status": "in_progress", "output": [], "error": None, "incomplete_details": None}
FINAL = dict(CREATED, status="completed", output=[MESSAGE], usage={"some_future_field": [12, 5]})
EVENTS = [
    {"type": "response.created", "response": CREATED},
    {"type": "response.in_progress", "response": CREATED},
    {"type": "response.output_item.added", "item": dict(MESSAGE, status="in_progress", content=[])},
    {"type": "response.output_text.delta", "delta": "ignored text"},
    {"type": "response.output_item.done", "item": MESSAGE},
    {"type": "response.completed", "response": FINAL},
]


def as_sse(events, named=True):
    return b"".join(((f"event: {e['type']}\n" if named else "") + "data: " +
                      json.dumps(dict(sequence_number=n, **e)) + "\n\n").encode()
                     for n, e in enumerate(events))


class Reply(io.BytesIO):
    status = 200
    def __init__(self, body=b"", media="text/event-stream"):
        super().__init__(body)
        self.headers = Message()
        self.headers["Content-Type"] = media + "; charset=utf-8"

    def geturl(self):
        return s.URL


class TransportTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.main = staticmethod(s.load_verify())
        cls.g = cls.main.__globals__
        cls.cfg = cls.g["APIConfigurationError"]
        cls.call = cls.g["ModelCallError"]

    def send(self, body=b"", media="text/event-stream", error=None):
        with patch.object(s.urllib.request, "build_opener") as build:
            op = build.return_value.open
            op.return_value = Reply(body, media)
            op.side_effect = error
            try:
                return self.g["request_openai"](PAYLOAD, KEY)
            finally:
                self.assertEqual(op.call_count, 1)
                req = op.call_args.args[0]
                self.assertEqual(req.full_url, s.URL)
                self.assertEqual(req.method, "POST")
                self.assertEqual(json.loads(req.data), dict(PAYLOAD, stream=True))
                self.assertEqual(req.get_header("Accept"), "text/event-stream")
                self.assertEqual(req.get_header("Authorization"), "Bearer " + KEY)
                self.assertEqual(op.call_args.kwargs, {"timeout": 900})
                redirect = build.call_args.args[0]
                self.assertIsNone(redirect.redirect_request(None, None, 307, None, None,
                                                           "https://example.invalid/"))

    def test_original_config_main_and_checks(self):
        self.assertEqual(self.g["ROOT"], s.ENGINE.parent)
        self.assertEqual(self.g["__file__"], str(s.ENGINE))
        self.assertIs(self.g, self.g["model_response"].__globals__)
        self.assertEqual(self.g["model_response"].__code__.co_filename, str(s.ENGINE))

    def test_completed_snapshot_is_returned(self):
        for named in (False, True):
            for tail in (b"", b"data: [DONE]\n\n"):
                body = (b": keepalive\n\n" + as_sse(EVENTS, named) + tail).replace(b"\n", b"\r\n")
                self.assertEqual(json.loads(self.send(body)), FINAL)
        raw = json.dumps(FINAL, indent=3)
        self.assertEqual(self.send(raw.encode(), "application/json"), raw)

    def test_reject_partial_bad_or_unsafe_stream(self):
        failed = {"type": "response.failed", "response": dict(CREATED, status="failed")}
        unsafe = {"type": "response.output_item.added", "item": {"type": "web_search_call"}}
        for body in (as_sse(EVENTS[:-1]), as_sse(EVENTS)[:-1], as_sse(EVENTS) + b"data: {",
                     b"data: [DONE]\n\n", as_sse([EVENTS[-1]]), as_sse(EVENTS + [failed]),
                     as_sse(EVENTS[:1] + [unsafe] + EVENTS[-1:]), as_sse(EVENTS + [EVENTS[-1]]),
                     as_sse([EVENTS[0], {"type": "ignore.this"}] + EVENTS[-1:]),
                     as_sse([EVENTS[0], {"type": "response.completed", "response": dict(FINAL, id="mixed")}]),
                     as_sse(EVENTS).replace(b'"sequence_number": 2', b'"sequence_number": 0'),
                     as_sse(EVENTS).replace(b"event: response.completed", b"event: response.failed"),
                     as_sse(EVENTS).replace(b'"status": "completed"', b'"status": "incomplete"'),
                     b"data: {\xff}\n\n", as_sse(EVENTS) + b"data: [DONE]\n\ndata: [DONE]\n\n"):
            with self.subTest(body=body[-32:]), self.assertRaises(self.call):
                self.send(body)

    def test_reject_bad_fallback_and_credential(self):
        for body in (b"{}", b"null", b'{"x":1,"x":0}', b'{"x":NaN}', b'{"truncated":',
                     json.dumps(dict(FINAL, status="in_progress")).encode(),
                     json.dumps(dict(FINAL, output=[dict(MESSAGE, type="function_call")])).encode()):
            with self.assertRaises(self.call):
                self.send(body, "application/json")
        with self.assertRaises(self.call):
            self.send(json.dumps(FINAL).encode(), "text/plain")
        split = dict(MESSAGE, content=[dict(PART, text=KEY[:6]), dict(PART, text=KEY[6:])])
        for raw, media in ((json.dumps(dict(FINAL, output=[split])).encode(), "application/json"),
                           (as_sse(EVENTS).replace(b"ignored text", KEY.encode()), "text/event-stream"),
                           (json.dumps(dict(FINAL, extra=KEY)).replace("fake", r"\u0066ake").encode(),
                            "application/json")):
            with self.assertRaises(self.cfg) as caught:
                self.send(raw, media)
            self.assertNotIn(KEY, str(caught.exception))

    def test_http_errors_and_network_errors(self):
        for status in (301, 307, 400, 401, 402, 403, 404, 408, 409, 429, 500, 502, 504):
            err = urllib.error.HTTPError(s.URL, status, KEY, {}, io.BytesIO(KEY.encode()))
            typ = self.cfg if status < 500 and status not in (408, 409) else self.call
            with self.assertRaises(typ) as caught:
                self.send(error=err)
            self.assertIn(str(status), str(caught.exception))
            self.assertNotIn(KEY, str(caught.exception))
        for exc in (TimeoutError(KEY), http.client.IncompleteRead(KEY.encode())):
            with self.assertRaises(self.call) as caught:
                self.send(error=exc)
            self.assertNotIn(KEY, str(caught.exception))
            self.assertIn(type(exc).__name__, str(caught.exception))

    def test_error_events(self):
        with self.assertRaises(self.cfg):
            self.send(b'{"error":{"code":"insufficient_quota"}}', "application/json")
        for error in ({"type": "error", "code": "insufficient_quota", "message": "omit"},
                      {"type": "response.failed", "response": {"error": {"code": "invalid_api_key"}}}):
            with self.assertRaises(self.cfg):
                self.send(as_sse([error]))

    def test_parallel_probe(self):
        for outcome in ("fail", "bad_schema", "ok"):
            calls, started, release = [], threading.Event(), threading.Event()
            def simulated(payload, key):
                calls.append(1)
                if len(calls) == 1:
                    started.set()
                    self.assertTrue(release.wait(4))
                if outcome == "fail":
                    raise self.call("OpenAI HTTP 504.")
                if outcome == "bad_schema":
                    value = copy.deepcopy(FINAL)
                    value["output"][0]["content"][0]["text"] = '{"unexpected":"SECRET_MODEL_OUTPUT"}'
                    return json.dumps(value)
                return json.dumps(FINAL)
            with contextlib.redirect_stderr(io.StringIO()) as log, ThreadPoolExecutor(5) as pool:
                guarded = s.gate_first(simulated, self.g)
                first = pool.submit(guarded, PAYLOAD, KEY)
                self.assertTrue(started.wait(4))
                rest = [pool.submit(guarded, PAYLOAD, KEY) for _ in range(4)]
                self.assertEqual(len(calls), 1)
                release.set()
                for f in [first] + rest:
                    if outcome == "ok":
                        self.assertEqual(json.loads(f.result(timeout=4)), FINAL)
                    else:
                        with self.assertRaises(self.cfg):
                            f.result(timeout=4)
                self.assertEqual(len(calls), 5 if outcome == "ok" else 1)
                self.assertNotIn(KEY, log.getvalue())
                self.assertNotIn("SECRET_MODEL_OUTPUT", log.getvalue())


if __name__ == "__main__":
    unittest.main()
