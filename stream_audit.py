#!/usr/bin/env python3
"""Run the deployed auditor's 'verify' command using Responses API HTTP streaming."""
import http.client
import json
from pathlib import Path
import runpy
import sys
import threading
import urllib.error
import urllib.request

ENGINE = Path(__file__).resolve().with_name("proof-audit")
URL = "https://api.openai.com/v1/responses"
LIMIT_CODES = {"insufficient_quota", "rate_limit_exceeded", "usage_limit_reached",
               "invalid_api_key", "model_not_found"}
TEXT_EVENTS = {
    "response.output_text.delta", "response.output_text.done",
    "response.reasoning_text.delta", "response.reasoning_text.done",
    "response.reasoning_summary_text.delta", "response.reasoning_summary_text.done",
}
BAD_STREAM = "无法核验完整 API 回执 / The complete API receipt could not be verified."


def unique_object(pairs):
    obj = {}
    for k, v in pairs:
        if k in obj:
            raise ValueError
        obj[k] = v
    return obj


def bad_constant(_):
    raise ValueError


def checked_json(raw, key, ConfigError):
    def check(x):
        if isinstance(x, str):
            if key in x:
                raise ConfigError("API 回执含凭据，已拒绝保存 / Credential in API receipt.")
        elif isinstance(x, dict):
            for k, v in x.items():
                check(k)
                check(v)
        elif isinstance(x, list):
            for v in x:
                check(v)

    check(raw)
    obj = json.loads(raw, object_pairs_hook=unique_object, parse_constant=bad_constant)
    check(obj)
    return obj


def frames(response):
    """Only dispatch blank-line-terminated records. An optional final [DONE] is data."""
    name, data = None, []
    for raw in response:
        if not raw.endswith(b"\n"):
            raise ValueError
        line = raw[:-1].removesuffix(b"\r").decode("utf-8")
        if not line:
            if data:
                yield name, "\n".join(data)
            elif name is not None:
                raise ValueError
            name, data = None, []
        elif not line.startswith(":"):
            field, _, value = line.partition(":")
            value = value.removeprefix(" ")
            if field == "event" and name is None:
                name = value
            elif field == "data":
                data.append(value)
            else:
                raise ValueError
    if name is not None or data or getattr(response, "length", None) not in (None, 0):
        raise ValueError


def reject_error(error, ConfigError):
    code = error.get("code") if isinstance(error, dict) else None
    if isinstance(code, str) and code in LIMIT_CODES:
        raise ConfigError("请检查 API 凭据、模型权限及额度 / Check API credentials, model access and quota.")
    raise ValueError


def safe_item(item):
    return isinstance(item, dict) and (
        item.get("type") == "reasoning" or
        (item.get("type") == "message" and item.get("role") == "assistant" and
         isinstance(item.get("content"), list) and
         all(isinstance(p, dict) and p.get("type") == "output_text" for p in item["content"])))


def read_sse(response, key, ConfigError):
    ident = None
    sequence = None
    completed = None
    done = False
    for name, data in frames(response):
        if data == "[DONE]":
            if done or completed is None or name is not None:
                raise ValueError
            done = True
            continue
        e = checked_json(data, key, ConfigError)
        if not isinstance(e, dict):
            raise ValueError
        kind = e.get("type")
        if name is not None and name != kind:
            raise ValueError
        if kind == "error":
            reject_error(e.get("error") or e, ConfigError)
        r = e.get("response")
        if kind in ("response.failed", "response.incomplete"):
            reject_error(r.get("error") if isinstance(r, dict) else None, ConfigError)
        n = e.get("sequence_number")
        if (completed is not None or type(n) is not int or n < 0 or
                (sequence is not None and n != sequence + 1) or
                ((sequence is None) != (kind == "response.created"))):
            raise ValueError
        sequence = n
        if kind in ("response.created", "response.in_progress", "response.completed"):
            if not isinstance(r, dict) or r.get("object") != "response":
                raise ValueError
            if r.get("error") is not None:
                reject_error(r["error"], ConfigError)
            pair = (r.get("id"), r.get("model"))
            if (not all(isinstance(x, str) and x for x in pair) or
                    (ident is not None and pair != ident) or r.get("incomplete_details") is not None or
                    not isinstance(r.get("output"), list) or not all(map(safe_item, r["output"]))):
                raise ValueError
            ident = pair
            if kind == "response.completed" and r.get("status") == "completed":
                completed = r
            elif kind == "response.completed" or r.get("status") != "in_progress":
                raise ValueError
        elif kind in ("response.output_item.added", "response.output_item.done"):
            if not safe_item(e.get("item")):
                raise ValueError
        elif kind in ("response.content_part.added", "response.content_part.done",
                      "response.reasoning_summary_part.added", "response.reasoning_summary_part.done"):
            allowed = ("summary_text",) if "reasoning_summary" in kind else ("output_text", "reasoning_text")
            if not isinstance(e.get("part"), dict) or e["part"].get("type") not in allowed:
                raise ValueError
        elif kind in TEXT_EVENTS:
            if not isinstance(e.get("delta" if kind.endswith(".delta") else "text"), str):
                raise ValueError
        else:
            raise ValueError
    if completed is None:
        raise ValueError
    # Preserve every field, including any that are unknown to this runner.
    return json.dumps(completed, ensure_ascii=False, allow_nan=False)


def make_request(g):
    CallError, ConfigError = g["ModelCallError"], g["APIConfigurationError"]
    if g["RESPONSES_URL"] != URL:
        raise ConfigError("API 端点不匹配 / Unexpected API endpoint.")

    def request_openai(payload, api_key):
        if (payload.get("store") is not False or payload.get("tools") != [] or
                payload.get("background", False) is not False):
            raise ConfigError("请求与本审查配置不符 / Unexpected audit request settings.")
        req = urllib.request.Request(URL, method="POST",
                data=json.dumps(dict(payload, stream=True), ensure_ascii=False).encode("utf-8"),
                headers={"Content-Type": "application/json", "Accept": "text/event-stream",
                         "Authorization": "Bearer " + api_key})
        try:
            opener = urllib.request.build_opener(g["NoAPIRedirect"]())
            with opener.open(req, timeout=15 * 60) as response:
                if response.geturl() != URL or response.status != 200:
                    raise ValueError
                media = response.headers.get_content_type()
                if media == "text/event-stream":
                    receipt = read_sse(response, api_key, ConfigError)
                elif media == "application/json":
                    receipt = response.read().decode("utf-8")
                    obj = checked_json(receipt, api_key, ConfigError)
                    if isinstance(obj, dict) and obj.get("error") is not None:
                        reject_error(obj["error"], ConfigError)
                else:
                    raise ValueError
            # model_response writes .log before response_output_text. Perform the
            # same check here first so malformed/unsafe transport results never persist.
            answer = g["response_output_text"](receipt)
            if api_key in answer:
                raise ConfigError("API 回答含凭据，已拒绝保存 / Credential in assistant output.")
            answer.encode("utf-8")
            receipt.encode("utf-8")
            return receipt
        except urllib.error.HTTPError as exc:
            code = exc.code
            exc.close()  # Never read or log HTTP error bodies.
            if code in (401, 403):
                error = ConfigError(f"OpenAI HTTP {code}. 请检查身份和权限 / Check credentials and permissions.")
            elif code in (402, 429):
                error = ConfigError(f"OpenAI HTTP {code}. 请检查额度和速率限制 / Check billing and rate limits.")
            elif 300 <= code < 500 and code not in (408, 409):
                error = ConfigError(f"OpenAI HTTP {code}. 请检查模型和请求配置 / Check model access and request settings.")
            else:
                error = CallError(f"OpenAI HTTP {code}. 模型请求失败 / The model request failed.")
            error.transport_diagnostic = f"HTTP {code}"
            raise error from None
        except (ConfigError, CallError):
            raise
        except (ValueError, TypeError, OSError, http.client.HTTPException, RecursionError) as exc:
            error = CallError(f"{BAD_STREAM} ({type(exc).__name__})")
            error.transport_diagnostic = type(exc).__name__
            raise error from None
    return request_openai


def gate_first(request, g):
    """Allow one new request to qualify the transport. On failure, close this run."""
    condition = threading.Condition()
    state, failure = "ready", None
    ConfigError = g["APIConfigurationError"]

    def gated(payload, key):
        nonlocal state, failure
        with condition:
            while state == "testing":
                condition.wait()
            if state == "stopped":
                raise ConfigError(failure)
            first = state == "ready"
            if first:
                state = "testing"
        if not first:
            return request(payload, key)
        print("SSE probe: starting one uncached request.", file=sys.stderr, flush=True)
        try:
            receipt = request(payload, key)
            # model_response still performs its own normal checks and caching.
            answer = g["response_output_text"](receipt)
            g["structured_answer"](answer, payload["text"]["format"]["schema"])
        except BaseException as exc:
            # HTTP transport errors only include a numeric status or exception type.
            # Schema errors can include model output: report the exception type only.
            detail = getattr(exc, "transport_diagnostic", type(exc).__name__)
            with condition:
                state, failure = "stopped", "SSE probe stopped. " + detail
                condition.notify_all()
            print(failure, file=sys.stderr, flush=True)
            if not isinstance(exc, Exception):
                raise
            raise ConfigError(failure) from None
        with condition:
            state = "open"
            condition.notify_all()
        print("SSE probe: completed receipt and schema verified. Resuming normal concurrency.",
              file=sys.stderr, flush=True)
        return receipt
    return gated


def load_verify(probe_first=False):
    main = runpy.run_path(str(ENGINE), run_name="proof_audit_deployed")["main"]
    # run_path returns a copy. Patch the actual globals resolved by model_response.
    g = main.__globals__
    request = make_request(g)
    g["request_openai"] = gate_first(request, g) if probe_first else request
    return main


if __name__ == "__main__":
    probe = "--probe-first" in sys.argv[1:]
    if probe:
        sys.argv.remove("--probe-first")
    if sys.argv[1:2] != ["verify"]:
        sys.exit("Usage: python3 stream_audit.py [--probe-first] verify PDF --out DIR [original verify options]")
    try:
        load_verify(probe)()
    except (ValueError, OSError, KeyError, TypeError, IndexError) as exc:
        print("审查未完成 / Audit incomplete — " + str(exc), file=sys.stderr)
        sys.exit(2)
