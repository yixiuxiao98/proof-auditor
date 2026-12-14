"""在安装了固定 Lean 的项目目录中执行 python3 -m unittest -v test_audit。"""
import base64
import copy
import contextlib
import io
import json
import os
import runpy
import subprocess
import sys
import tempfile
import unittest
import urllib.error
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent
audit = runpy.run_path(str(ROOT/"proof-audit"))

def responses_receipt(value, model="gpt-6.2-sol"):
    return dict(id="resp_test", object="response", status="completed", model=model, output=[
        dict(id="msg_test", type="message", role="assistant", status="completed",
             content=[dict(type="output_text", text=json.dumps(value), annotations=[])])])

def anchored(key,basis=(),later=()):
    return dict(start=key,end=key,cut="",basis=list(basis),later=list(later))

def basis(kind,key,target=""):
    return dict(kind=kind,target=target,start=key,end=key)

def write_test_pdf(path, lines):
    # One page of ASCII text. The extra spacing gives Poppler distinct line anchors.
    text = "\n0 -24 Td\n".join(f"({line}) Tj" for line in lines)
    stream = f"BT /F1 12 Tf 50 740 Td\n{text}\nET\n".encode("ascii")
    objects = [
        b"<< /Type /Catalog /Pages 2 0 R >>",
        b"<< /Type /Pages /Kids [3 0 R] /Count 1 >>",
        b"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] "
        b"/Resources << /Font << /F1 4 0 R >> >> /Contents 5 0 R >>",
        b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>",
        f"<< /Length {len(stream)} >>\nstream\n".encode() + stream + b"endstream",
    ]
    pdf = bytearray(b"%PDF-1.4\n")
    offsets = []
    for number, obj in enumerate(objects, 1):
        offsets.append(len(pdf))
        pdf.extend(f"{number} 0 obj\n".encode() + obj + b"\nendobj\n")
    xref = len(pdf)
    size = len(objects) + 1
    pdf.extend(f"xref\n0 {size}\n0000000000 65535 f \n".encode())
    for offset in offsets:
        pdf.extend(f"{offset:010d} 00000 n \n".encode())
    pdf.extend(f"trailer\n<< /Size {size} /Root 1 0 R >>\nstartxref\n{xref}\n%%EOF\n".encode())
    path.write_bytes(pdf)

class AuditTest(unittest.TestCase):
    def make_source_document(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        pdf = Path(temp.name) / "source.pdf"
        premise = "Take integers x and y with the same value."
        statement = "Theorem. x + 1 = y + 1."
        first = "Proof. Subtracting gives x - y = 1."
        last = "Adding one gives x + 1 = y + 1."
        write_test_pdf(pdf, [premise, statement, first, last])
        final = "∀ x y : Int, x = y → x + 1 = y + 1"
        steps = [
            dict(id="subtract", page=1, quote=first, needs=[], goal="∀ x y : Int, x = y → x - y = 1",
                 tactic="intro x y h\nomega", note="核对差值"),
            dict(id="add", page=1, quote=last, needs=["subtract"], goal=final,
                 tactic="intro x y h\nomega", note="核对结论"),
        ]
        item = dict(id="addition", name="Theorem", kind="proof", page=1, quote=statement,
                    assumptions=[premise], deps=[], complete=True, final=final, steps=steps)
        return pdf, dict(sha256=audit["digest"](pdf.read_bytes()), origin="临时测试输入", items=[item])

    def test_rosetta_finds_installed_native_lean(self):
        with tempfile.TemporaryDirectory() as td:
            deps=Path(td)
            native=deps/"toolchain/lean-4.24.0-darwin_aarch64/bin"
            native.mkdir(parents=True)
            (native/"lean").touch()
            self.assertEqual(native,audit["lean_bin"](deps,"Darwin","x86_64"))

    def test_bootstrap_check_uses_auditor_dependency_paths(self):
        with tempfile.TemporaryDirectory() as td:
            caller = Path(td)
            project = caller/"package with spaces"
            project.mkdir()
            script = project/"bootstrap.sh"
            script.write_bytes((ROOT/"bootstrap.sh").read_bytes())
            local = project/".local-deps"
            local.symlink_to(audit["DEPS"], target_is_directory=True)
            env = os.environ.copy()
            env.pop("PROOF_AUDIT_DEPS", None)

            def check():
                return subprocess.run(["bash", str(script), "--check"], cwd=caller, env=env,
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

            # With no root toolchain, the same cached installation works without an override.
            result = check()
            self.assertEqual(0, result.returncode, result.stdout)
            (project/"toolchain").mkdir()
            self.assertIn("缺少 Lean 或 Lake", check().stdout)

            # A relative override is resolved in the caller's directory and wins over both.
            env["PROOF_AUDIT_DEPS"] = str(local.relative_to(caller))
            result = check()
            self.assertEqual(0, result.returncode, result.stdout)
            env["PROOF_AUDIT_DEPS"] = "missing"
            result = check()
            self.assertNotEqual(0, result.returncode)
            self.assertIn("缺少 Lean 或 Lake", result.stdout)
            self.assertFalse((caller/"missing").exists())

    def test_independent_counter_and_scope(self):
        missing={"id":"pending","goal":"","note":"未译出"}
        wrong={"id":"wrong","goal":"∀ n : Nat, n = 0","needs":["pending"],
               "counter":"intro h\nhave bad := h 1\nomega","note":"错误步骤"}
        item={"kind":"proof","steps":[missing,wrong],"complete":False}
        review={"faithful":False,"reason":"整项未覆盖","steps":[
            {"id":"pending","faithful":False,"reason":"缺少条件","counter_domain":False},
            {"id":"wrong","faithful":True,"reason":"独立局部目标","counter_domain":False}]}
        item["semantic_review"]=review
        with tempfile.TemporaryDirectory() as td:
            folder=Path(td)
            for in_domain,status in [(False,"counter_only"),(True,"refuted")]:
                review["steps"][1]["counter_domain"]=in_domain
                out=audit["audit_item"](item,folder,{}, {},False)
                r=out["steps"][1]
                self.assertEqual(status,r["status"])
                self.assertTrue(r["counter"]["ok"])
                self.assertNotIn("h_pending",(folder/r["counter"]["file"]).read_text())
            wrong["counter"]="exact h_pending"
            self.assertFalse(audit["audit_item"](item,folder,{}, {},False)["steps"][1]["counter"]["ok"])

    def test_tactic_feedback_after_source_rejection(self):
        good={"goal":"True ∧ True","id":"s","note":"","tactic":"unsupported"}
        neg={"goal":"False","id":"n","note":"","tactic":"done","counter":"unsupported"}
        item={"kind":"proof","steps":[good,neg],"complete":False}
        def reply(prompt,path,schema):
            if path.name.startswith("s-"):
                self.assertIn("不支持的战术行",prompt)
                return {"tactic":"constructor\n· trivial\n· trivial"}
            if path.name.startswith("n_neg-"):
                self.assertIn("¬ (False)",prompt)
                return {"tactic":"intro h\nexact h"}
            return {"tactic":"done"}
        with tempfile.TemporaryDirectory() as td, patch.dict(audit["audit_item"].__globals__,model_response=reply):
            out=audit["audit_item"](item,Path(td),{}, {},True)
            self.assertEqual(["pass","counter_only"],[s["status"] for s in out["steps"]])
            self.assertIn("不支持的战术行",out["steps"][0]["diagnostics"][0]["detail"])
        for script in ["constructor <;> sorry","exact True.intro; done","· run_tac foo"]:
            with self.assertRaises(ValueError):
                audit["source"](dict(good,tactic=script),{})

    def test_equation_definition(self):
        pages=["By (3.22), we conclude.","See also (3.22).","(3.22)     x = y"]
        self.assertEqual([3],audit["equation_pages"](pages,[1]))

    def test_module_checked_against_pinned_checkout(self):
        audit["check_modules"]([{"imports":["Std","Mathlib.Data.Real.Sqrt"]}])
        with self.assertRaisesRegex(ValueError,"Mathlib.Data.Real.Sqrt"):
            audit["check_modules"]([{"imports":["Mathlib.Analysis.Real.Sqrt"]}])

    def test_bilingual_review_reasons_are_required_for_new_model_output(self):
        validate = audit["schema_value"]
        schema = audit["REVIEW_SCHEMA"]
        reason = "预设条件可用。 / The assumption is available."
        step = dict(id="one", faithful=True, reason=reason, counter_domain=False)
        packet = dict(faithful=True, reason=reason, steps=[step])
        self.assertEqual(packet, validate(packet, schema, model_output=True))
        for incomplete in ["预设条件可用。", "The assumption is available.", "待核。 / 尚待核对。"]:
            with self.subTest(reason=incomplete):
                recorded = dict(packet, steps=[dict(step, reason=incomplete)])
                self.assertEqual(recorded, validate(recorded, schema))
                with self.assertRaisesRegex(ValueError, "两种语言"):
                    validate(recorded, schema, model_output=True)

    def test_fresh_entry_and_resume(self):
        pdf,source=self.make_source_document()
        item=source["items"][0]
        step=dict(id="line",anchor="P1L7",note="等式两边各加一。 / Add one to both sides.",needs=[],refs=[],goal=item["final"],
                  tactic="intro x y h\nomega",counter="",imports=["Std"],issue="open",library_queries=[])
        entry=dict(id="fromPdf",name="Theorem",page=1,proof_pages=[1],kind="proof",deps=[])
        def draft(goal):
            return dict(anchor="P1L3",assumptions=item["assumptions"],note="比较两个整数。 / Compare the two integers.",final="",complete=False,
                        steps=[dict(step,goal=goal,source=anchored("P1L7",[basis("assumption","P1L1")])),
                               dict(step,id="bad",anchor="P1L5",source=anchored("P1L5"),goal="Nat")])
        units=[dict(anchor=key,lines=[key],kind=kind,owner=owner,uses=[],note="核对这一行。 / Check this source line.")
               for key,kind,owner in [("P1L3","context","fromPdf"),("P1L5","step","fromPdf"),("P1L7","step","fromPdf")]]
        untranslated=copy.deepcopy(units)
        untranslated[1]["note"]="核对这一行。"
        replies=[{"results":[entry]},{"items":[entry]},dict(units=untranslated),dict(units=units),
                 draft("Nat"),draft(step["goal"]),draft(step["goal"]),
                 dict(faithful=True,reason="核对了陈述。 / The statement was checked.",steps=[
                     dict(id=i,faithful=True,reason="步骤范围已核对。 / The scope of the step was checked.",
                          counter_domain=False) for i in ("line","bad")])]
        interrupted = []
        def model(payload, api_key):
            self.assertEqual("test-key", api_key)
            schema = payload["text"]["format"]["schema"]
            if schema == audit["REVIEW_SCHEMA"] and not interrupted:
                interrupted.append(True)
                raise audit["ModelCallError"]("模拟语义复核中断")
            if schema == audit["AT_SOURCE_SCHEMA"]:
                result = dict(status="available", reason="原条件可用。 / The original assumptions are available.")
            else:
                result = replies.pop(0)
            return json.dumps(responses_receipt(result, payload["model"]))
        with tempfile.TemporaryDirectory() as td, patch.dict(os.environ, OPENAI_API_KEY="test-key"), patch.dict(
                audit["main"].__globals__, request_openai=model):
            cmd=["proof-audit","verify",str(pdf),"--out",td,"--fresh"]
            with patch.object(sys,"argv",cmd),contextlib.redirect_stdout(io.StringIO()):
                with self.assertRaises(audit["ModelCallError"]):
                    audit["main"]()
                self.assertFalse((Path(td)/"generated.json").exists())
                audit["main"]()
                audit["main"]()
            self.assertFalse(replies)
            card=json.loads((Path(td)/"generated.json").read_text())
            self.assertEqual("fromPdf",card["items"][0]["id"])
            good,bad=card["items"][0]["steps"]
            self.assertEqual(("P1L7",step["goal"]),(good["anchor"],good["goal"]))
            self.assertEqual(("", "Nat"),(bad["goal"],bad["rejected_goal"]))
            self.assertTrue(bad["type_diagnostic"])
            checks=next(Path(td).rglob("results.json")).parent
            self.assertTrue(list((Path(td)/"api-responses").glob("*/scan-1-1.raw")))
            self.assertIn(checks.relative_to(td).as_posix()+"/report.md",(Path(td)/"report.md").read_text())
            report=(checks/"report.md").read_text()
            self.assertIn(step["note"],report)
            self.assertIn(units[1]["note"],(checks/"page-register.md").read_text())
            results=json.loads((checks/"results.json").read_text())
            checked_steps=results["outcomes"]["fromPdf"]["steps"]
            self.assertEqual(["pass","open"],[s["status"] for s in checked_steps])
            for record in checked_steps:
                self.assertEqual(audit["STATES"][record["status"]],record["status_label"])
                self.assertIn(record["status_label"],report)
            self.assertEqual(1,results["counts"]["page_register"]["model_reviewed_pages"])
            with patch.object(sys,"argv",cmd[:-1]),self.assertRaisesRegex(ValueError,"同一模式"):
                audit["main"]()

    def test_unnumbered_page_goes_through_translation_and_review(self):
        pages=["Theorem 1.1. True.\nProof. Trivial.","Change of variables x = t.\nHence x = t."]
        seeds=audit["page_inventory"](pages)
        entry=dict(id="A",name="Theorem 1.1",kind="proof",page=1,proof_pages=[1],deps=[])
        def unit(key,kind="step",owner=""):
            return dict(anchor=key,lines=[key],kind=kind,owner=owner,uses=["A"] if key=="P2L2" else [],note="逐行核对")
        def step(key):
            return dict(anchor=key,id="s"+key.split("L")[1],goal="",note="范围尚待核对",
                        needs=[],refs=["A"] if key=="P2L2" else [],imports=["Std"],tactic="",counter="",issue="open",
                        source=anchored(key,[basis("reference",key,"A")] if key=="P2L2" else []))
        def translation(key,keys):
            return dict(anchor=key,assumptions=[],note="",final="",complete=False,steps=[step(k) for k in keys])
        responses={
            "inventory-0":{"items":[entry]},
            "scan-1-0":{"units":[unit("P1L1","context"),unit("P1L2",owner="A")]},
            "scan-2-0":{"units":[unit("P2L1")]}, # missing equation must trigger a retry
            "scan-2-1":{"units":[unit("P2L1"),unit("P2L2")]},
            "A-proposal-0":translation("P1L1",["P1L2"]),
            "passage_p2-proposal-0":translation("P2L1",["P2L1"]),
            "passage_p2-proposal-1":translation("P2L1",["P2L1","P2L2"]),
        }
        def model(prompt,path,schema,images=()):
            if path.stem.endswith("-at-source"): return dict(status="available",reason="测试复核")
            if "-review-" in path.stem:
                ids=["s2"] if path.stem.startswith("A-") else ["s1","s2"]
                return dict(faithful=True,reason="",steps=[dict(id=i,faithful=True,reason="",counter_domain=False) for i in ids])
            return responses.pop(path.stem)
        with tempfile.TemporaryDirectory() as td, patch.dict(audit["propose"].__globals__,model_response=model,page_image=lambda *args:Path(td)/"mock.png"):
            folder=Path(td)
            card=audit["propose"](folder,pages,None,"sha",seeds)
            self.assertFalse(responses)
            audit["validate"](card,pages,"sha")
            passage=card["items"][1]
            self.assertEqual("passage",passage["kind"])
            self.assertEqual(["A"],passage["deps"])
            outcome=audit["audit_item"](passage,folder/"check",{}, {},False)
            self.assertEqual(["open","open"],[s["status"] for s in outcome["steps"]])
            counts=audit["source_register"](card,pages,seeds,{passage["id"]:outcome},folder)
            self.assertEqual((0,3,1),(counts["pending"],counts["mapped"],counts["context"]))
            passage["steps"].pop()
            passage["semantic_review"]["steps"].pop()
            with self.assertRaisesRegex(ValueError,"缺少审查步骤"): audit["validate"](card,pages,"sha")

    def test_context_can_name_its_proof_without_becoming_a_step(self):
        lines=audit["page_lines"]("X X\nThus the two sums agree.",9)
        proof=dict(id="A",name="Lemma 1",kind="proof",page=9,proof_pages=[9],deps=[])
        citation=dict(proof,id="B",kind="external")
        context=dict(anchor="P9L1",lines=["P9L1"],kind="context",owner="A",uses=[],note="上一行双重求和的排版延续")
        claim=dict(anchor="P9L2",lines=["P9L2"],kind="step",owner="A",uses=[],note="等式结论")
        validate=audit["validate_page"]
        validate([context,claim],lines,lines,{"A"},{"A","B"})
        entries,required=audit["route_units"]([proof,citation],[[context,claim]])
        self.assertEqual("A",context["owner"])
        self.assertEqual([proof,citation],entries)
        self.assertEqual({"A":[claim],"B":[]},required)
        for changes in ({"owner":"unknown"},{"owner":"B"},{"uses":["B"]},{"note":" "}):
            with self.subTest(changes=changes),self.assertRaises(ValueError):
                validate([dict(context,**changes),claim],lines,lines,{"A"},{"A","B"})

    def test_duplicate_or_wrong_page_anchors_cannot_hide_a_candidate(self):
        lines=audit["page_lines"]("x = y\nx = y",2)
        u=dict(anchor="P2L1",lines=["P2L1"],kind="step",owner="",uses=[],note="换元")
        for units in [[u,u],[dict(u,lines=["P1L1"])],[dict(u,lines=list(lines))],[dict(u,owner="unknown")],[u]]:
            with self.assertRaises(ValueError): audit["validate_page"](units,lines,lines,{"A"},{"A"})
        item=dict(id="A",steps=[dict(id="s",page=2,quote="x = y")])
        with tempfile.TemporaryDirectory() as td:
            pages=["","x = y\nx = y"]
            counts=audit["source_register"]({"sha256":"test","items":[item]},pages,audit["page_inventory"](pages),{},Path(td))
            self.assertEqual((0,2),(counts["mapped"],counts["pending"]))

    def test_fresh_page_restores_an_explicit_anchor_and_rejects_conflicting_lines(self):
        pages = ["Running header\nLeft side\nx = y\nRight side"]
        seeds = audit["page_inventory"](pages)
        lines = audit["page_lines"](pages[0], 1)
        header = dict(anchor="P1L1", lines=[], kind="context", owner="", uses=[], note="页眉 / Header")
        formula = dict(header, anchor="P1L3", lines=["P1L2", "P1L4"], kind="step", note="等式 / Equality")
        read_pages = audit["read_pages"]

        def read(units):
            def model(*args):
                return {"units": copy.deepcopy(units)}
            with patch.dict(read_pages.__globals__, model_response=model, page_image=lambda *args: Path("page.png")):
                return read_pages(Path("."), pages, None, [], seeds)

        # The recorded packet validator still requires fully specified line lists.
        with self.assertRaises(ValueError):
            audit["validate_page"]([header, formula], lines, seeds[0], set(), set())
        (entries,) = read([header, formula])
        self.assertEqual([["P1L1"], ["P1L2", "P1L3", "P1L4"]], [u["lines"] for u in entries])
        audit["validate_page"](entries, lines, seeds[0], set(), set())

        for changes in (
            {"lines": ["P1L1", "P1L2"]},  # Already assigned to the header.
            {"lines": ["P1L2", "P1L2"]},
            {"lines": ["P2L2"]},
            {"anchor": "P2L3"},
        ):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                read([header, dict(formula, **changes)])

    def make_passage_document(self):
        lines=["Change variables t = x + 1.", "The weight is supported on [1, 2].",
               "Thus u = t.", "Define v = u + 1."]
        steps=[]
        for number,quote in enumerate(lines,1):
            key=f"P1L{number}"
            steps.append(dict(id=f"s{number}",page=1,quote=quote,anchor=key,needs=[],refs=[],
                              goal="",tactic="",note="",source=anchored(key),
                              at_source=dict(status="available",reason="测试原文")))
        item=dict(id="passage",kind="passage",page=1,quote=lines[0],anchor="P1L1",
                  assumptions=[],deps=[],steps=steps,complete=False)
        return ["\n".join(lines)],dict(sha256="sample",source_version=1,items=[item])

    def test_unnumbered_change_and_subsequent_definition_are_distinct(self):
        pages,card=self.make_passage_document()
        seeds=audit["page_inventory"](pages)[0]
        self.assertIn("换元",seeds["P1L1"])
        self.assertIn("范围条件",seeds["P1L2"])
        self.assertIn("等式",seeds["P1L3"])
        self.assertIn("等式",seeds["P1L4"])
        audit["validate"](card,pages,card["sha256"])

    def test_verified_passage_has_no_numbered_theorem(self):
        item=dict(kind="passage",steps=[dict(id="s",goal="True",note="",tactic="trivial")])
        with tempfile.TemporaryDirectory() as td:
            result=audit["audit_item"](item,Path(td),{}, {},False)
            self.assertEqual("passage_checked",result["status"])
            self.assertNotIn("assembly",result)

    def test_unnumbered_document_can_start_with_empty_inventory(self):
        pages=["Taking x = y gives y = x."]
        unit=dict(anchor="P1L1",kind="step",lines=["P1L1"],owner="",uses=[],note="单独的等式")
        step=dict(id="symm",anchor="P1L1",needs=[],refs=[],note="局部等式",goal="",tactic="",counter="",issue="open",imports=[],
                  source=anchored("P1L1"))
        replies={ "inventory-0":dict(items=[]),"scan-1-0":dict(units=[unit]),
            "passage_p1-proposal-0":dict(anchor="P1L1",assumptions=[],steps=[step],final="",complete=False,note="独立段落"),
            "passage_p1-symm-at-source":dict(status="available",reason="核对原文"),
            "passage_p1-review-0":dict(faithful=True,reason="",steps=[dict(id="symm",faithful=True,counter_domain=False,reason="")])}
        with tempfile.TemporaryDirectory() as td,patch.dict(audit["propose"].__globals__,
                model_response=lambda prompt,path,*args:replies.pop(path.stem),page_image=lambda *args:Path(td)/"example.png"):
            card=audit["propose"](Path(td),pages,None,"sha",audit["page_inventory"](pages))
            audit["validate"](card,pages,"sha")
            self.assertEqual(["passage"],[x["kind"] for x in card["items"]])
    def test_axioms(self):
        examples = {
            "clean": ("theorem auditTarget : True := True.intro", True),
            "hole": ("theorem auditTarget : True := by sorry", False),
            "custom": ("axiom assumed : False\ntheorem auditTarget : False := assumed", False),
        }
        with tempfile.TemporaryDirectory() as td:
            for stem, (src, ok) in examples.items():
                with self.subTest(stem=stem):
                    res=audit["compiled"](Path(td),stem,"import Std\n"+src,"auditTarget",{})
                    self.assertEqual(ok,res["ok"])
                    if stem=="custom": self.assertIn("assumed",res["axioms"])
                    if stem=="hole": self.assertIn("sorryAx",res["axioms"])

    def test_bibliography_in_a_fresh_packet_survives_replay_without_certifying_the_claim(self):
        cite = "Doe20_Lemma_2_1"
        pages = ["Apply [Doe20, Lemma 2.1] to deduce the first claim.\n"
                 "Apply [Doe20, Lemma 2.1] to deduce the second claim."]
        units, steps = [], []
        for line, name, refs, goal, tactic, counter in (
            ("P1L1", "first", [], "True", "trivial", ""),
            ("P1L2", "second", [cite], "False", "done", "intro h\nexact h"),
        ):
            units.append(dict(anchor=line, lines=[line], kind="step", owner="", uses=[], note="引用 / Citation"))
            steps.append(dict(id=name, anchor=line, needs=[], refs=refs, note="外部引理 / External lemma",
                              goal=goal, tactic=tactic, counter=counter, issue="open", imports=["Std"],
                              library_queries=[], source=anchored(line, [basis("reference", line, cite)])))
        semantic = dict(faithful=True, reason="译文已核 / Translation reviewed", steps=[
            dict(id=s["id"], faithful=True, reason="对应原句 / Matches the source", counter_domain=True)
            for s in steps])
        replies = {
            "inventory-0": dict(items=[]),
            "scan-1-0": dict(units=units),
            "passage_p1-proposal-0": dict(anchor="P1L1", assumptions=[], steps=steps, final="",
                                          complete=False, note="独立推导 / Independent argument"),
            "passage_p1-review-0": semantic,
        }
        for s in steps:
            replies[f"passage_p1-{s['id']}-at-source"] = dict(status="available", reason="原文引用 / Cited at source")
        propose = audit["propose"]
        with tempfile.TemporaryDirectory() as directory, patch.dict(propose.__globals__,
                model_response=lambda prompt,path,*args: replies.pop(path.stem),
                page_image=lambda *args: Path(directory)/"page.png"):
            folder = Path(directory)
            card = propose(folder, pages, None, "sha", audit["page_inventory"](pages))
            self.assertFalse(replies)
            audit["save"](folder/"packet.json", card)
            card = audit["load"](folder/"packet.json")
            item, = card["items"]
            evidence = audit["validate"](card, pages, "sha")[item["id"]]
            for s in item["steps"]:
                self.assertEqual([], s["refs"])
                self.assertEqual([basis("bibliography", s["anchor"], cite)], s["source"]["basis"])
                e = evidence[s["id"]]
                self.assertEqual("source_pending", e["status"])
                cited, = [b for b in e["basis"] if b["kind"] == "bibliography"]
                self.assertIn("[Doe20, Lemma 2.1]", cited["location"]["quote"])
                self.assertEqual(s["anchor"], cited["location"]["start"])
            result = audit["audit_item"](item, folder/"checks", {}, {}, False, evidence=evidence)
            verified, negated = result["steps"]
            self.assertTrue(verified["check"]["ok"])
            self.assertEqual("source_pending", verified["status"])
            self.assertTrue(negated["counter"]["ok"])
            self.assertEqual("counter_only", negated["status"])
            self.assertFalse(negated["counter_domain"])
            self.assertNotIn(result["status"], ("pass", "passage_checked", "refuted"))

    def test_external_citation_in_note_is_bound_to_the_exact_claim_lines(self):
        prefix = "This follows from [Doe20]."
        paper = audit["PaperText"](["The first claim is true.\n" + prefix + " A later claim cites [Lee21]."])
        src = dict(start="P1L1", end="P1L2", cut=prefix, basis=[], later=[])
        step = dict(id="one", anchor="P1L1", source=src, needs=[], refs=[], note="Apply Doe20 and Lee21.")
        item = dict(id="A", steps=[step], assumptions=[])
        def recorded():
            ev = audit["source_evidence"](paper, item, step, {})
            return [b for b in ev["basis"] if b["kind"] == "bibliography"]
        citation, = recorded()
        self.assertEqual(("Doe20", "source_pending"), (citation["target"], citation["timing"]))
        self.assertEqual(dict(start="P1L2", end="P1L2", quote=prefix), citation["location"])
        src["basis"].append(basis("bibliography", "P1L2", "Doe20"))
        self.assertEqual([citation], recorded())
        src["basis"].clear()
        step["note"] = "Only Lee21 is mentioned."
        self.assertEqual([], recorded())

    def test_bibliography_keeps_internal_refs_and_rejects_untraceable_citations(self):
        paper = audit["PaperText"](["Use [Doe20, Lemma 2.1]."])
        known = dict(id="internal", name="Lemma 2", kind="proof", page=1, proof_pages=[1], deps=[])
        def step(target, refs, kind="reference"):
            return dict(id="s", anchor="P1L1", needs=[], refs=refs,
                        source=anchored("P1L1", [basis(kind, "P1L1", target)]))
        recorded = step("internal", ["internal"])
        original = copy.deepcopy(recorded)
        audit["normalize_bibliography"](recorded, paper, [known])
        self.assertEqual(original, recorded)
        audit["check_source_fields"](recorded, paper, [known])
        for target in ("Imaginary20", "Doe20_Lemma_7_9"):
            with self.subTest(target=target), self.assertRaises(ValueError):
                unmatched = step(target, [])
                audit["normalize_bibliography"](unmatched, paper, [known])
                audit["check_source_fields"](unmatched, paper, [known])
            with self.subTest(saved_target=target), self.assertRaises(ValueError):
                audit["check_source_fields"](step(target, [], "bibliography"), paper, [known])

    def test_only_isolates_reports_and_checkpoints_in_a_shared_run(self):
        with tempfile.TemporaryDirectory() as td:
            directory=Path(td).resolve()
            pdf=directory/"source.pdf"
            packet=directory/"review.json"
            out=directory/"run"
            items=[]
            lines=[]
            for ident,claim,proof,goal,tactic,deps in (
                ("A","Theorem 1. First assertion.","Proof. Left open.","","",[]),
                ("Base","Lemma 2. Truth.","Proof. Truth is immediate.","True","trivial",[]),
                ("B","Theorem 3. Truth again.","Proof. Apply Lemma 2.","True","exact Dep_Base.original",["Base"]),
            ):
                lines.extend([claim,proof])
                step=dict(id="one",page=1,quote=proof,needs=[],refs=deps,goal=goal,tactic=tactic,note="原文 / Source")
                review=dict(faithful=True,reason="已复核 / Reviewed",steps=[
                    dict(id="one",faithful=True,counter_domain=False,reason="与原文相符 / Matches the source")])
                items.append(dict(id=ident,name=claim,kind="proof",page=1,quote=claim,assumptions=[],
                                  deps=deps,steps=[step],final=goal,complete=bool(goal),semantic_review=review))
            write_test_pdf(pdf,lines)
            sha=audit["digest"](pdf.read_bytes())
            for item in items: item["reviewed_claims_sha256"]=audit["review_digest"](item,sha)
            audit["save"](packet,dict(sha256=sha,origin="测试 / Test",items=items))

            def verify(only,expected):
                args=[sys.executable,str(ROOT/"proof-audit"),"verify",str(pdf),"--review",str(packet),"--out",str(out)]
                if only is not None: args.extend(["--only",only])
                result=subprocess.run(args,capture_output=True,text=True,check=True)
                report=Path(result.stdout.splitlines()[0])
                self.assertIn(report.relative_to(out).as_posix(),(out/"report.md").read_text())
                scope=next(line for line in report.read_text().splitlines() if "本次核查范围 / Scope of this run" in line)
                self.assertIn(f"`{only}` and its prerequisites" if only else "All items in the review packet",scope)
                data=audit["load"](report.parent/"results.json")
                self.assertEqual(expected,{k:v["status"] for k,v in data["outcomes"].items()})
                self.assertEqual(data["outcomes"],audit["load"](report.parent/"checkpoint.json"))
                self.assertEqual(len(expected),data["counts"]["attempted"])
                self.assertEqual(len(items)-len(expected),data["counts"]["unprocessed"])
                self.assertEqual(sum(s=="pass" for s in expected.values()),data["counts"]["full"])
                return report

            report_a=verify("A",{"A":"open"})
            report_b=verify("B",{"Base":"pass","B":"pass"})
            self.assertNotIn("First step that did not pass",report_b.read_text())
            self.assertEqual(report_a,verify("A",{"A":"open"}))
            report_full=verify(None,{"A":"open","Base":"pass","B":"pass"})
            self.assertEqual(3,len({report_a,report_b,report_full}))
            self.assertTrue(all(p.is_file() for p in (report_a,report_b,report_full)))

    def test_source_lock(self):
        pdf,card=self.make_source_document()
        sha=card["sha256"]
        pages=audit["checked"](["pdftotext","-layout",str(pdf),"-"]).split("\f")
        audit["validate"](card,pages,sha)
        other=copy.deepcopy(card)
        other["items"][0]["steps"][0]["tactic"]="done"
        self.assertEqual(audit["lockdata"](card),audit["lockdata"](other))
        other["items"][0]["steps"][0]["goal"]="True"
        self.assertNotEqual(audit["lockdata"](card),audit["lockdata"](other))
        other["items"][0]["steps"][0]["refs"]=["unlisted"]
        with self.assertRaises(ValueError): audit["validate"](other,pages,sha)
        with self.assertRaises(ValueError): audit["validate"](card,["unrelated"],sha)

    def test_altered_translation_cannot_pass_as_registered(self):
        pdf,registered=self.make_source_document()
        card=copy.deepcopy(registered)
        item=card["items"][0]
        for s in item["steps"]: s.update(goal="True",tactic="trivial",counter="")
        item["final"]="True"
        with tempfile.TemporaryDirectory() as t:
            packet=Path(t)/"packet.json"
            out=Path(t)/"run"
            audit["save"](Path(t)/"reviews"/(registered["sha256"]+".json"),registered)
            audit["save"](packet,card)
            args=["proof-audit","verify",str(pdf),"--review",str(packet),"--out",str(out)]
            with patch.dict(audit["main"].__globals__,ROOT=Path(t)),patch.object(sys,"argv",args),contextlib.redirect_stdout(io.StringIO()):
                audit["main"]()
            data=audit["load"](next(out.rglob("results.json")))
            result=data["outcomes"][item["id"]]
            self.assertEqual("核对差值",item["steps"][0]["note"])
            self.assertIn("核对差值",(next(out.rglob("results.json")).parent/"report.md").read_text())
            self.assertTrue(result["assembly"]["ok"])
            self.assertEqual(0,data["counts"]["full"])
            self.assertEqual(["translation_pending","blocked"],[s["status"] for s in result["steps"]])
            self.assertTrue(all(s["check"]["ok"] for s in result["steps"]))

    def test_review_is_bound_to_goal_and_source_but_not_tactic(self):
        pages,card=self.make_passage_document()
        item=card["items"][0]
        sha=card["sha256"]
        key=audit["review_digest"](item,sha)
        item["reviewed_claims_sha256"]=key
        evidence=audit["validate"](card,pages,sha)
        self.assertEqual("matches",evidence[item["id"]]["s1"]["review_binding"])
        self.assertNotEqual(key,audit["review_digest"](item,"other-pdf"))
        item["steps"][0]["tactic"]="done"
        self.assertEqual(key,audit["review_digest"](item,sha))
        for prop,value in (("goal","True"),("anchor","P1L2")):
            altered=copy.deepcopy(item)
            altered["steps"][0][prop]=value
            self.assertNotEqual(key,audit["review_digest"](altered,sha))

    def test_claim_cannot_include_the_later_definition(self):
        pages,card=self.make_passage_document()
        audit["validate"](card,pages,card["sha256"])
        item=card["items"][0]
        claim=item["steps"][2]
        claim["source"]["end"]="P1L4"
        with self.assertRaisesRegex(ValueError,"P1L3.*P1L4"):
            audit["validate"](card,pages,card["sha256"])
        with patch.dict(audit["review_at_source"].__globals__,model_response=lambda *a:self.fail("不应送出后文")):
            with self.assertRaisesRegex(ValueError,"P1L3.*P1L4"):
                audit["review_at_source"](audit["PaperText"](pages),item,claim,ROOT)

    def test_separate_sentence_does_not_authorize_forward_lemma(self):
        paper=audit["PaperText"](["By Lemma 2 we get A.\nWe also have B.\nLemma 2."])
        claim=paper.span("P1L2","P1L2")
        self.assertEqual([],audit["local_citations"](paper,claim,(1,2),dict(name="Lemma 2")))

    def test_ambiguous_hypothesis_keeps_only_the_translated_counterexample(self):
        s=dict(id="s",anchor="P1L3",page=1,quote="Claim.",goal="False",tactic="done",counter="intro h\nexact h",note="")
        item=dict(id="T",kind="proof",page=1,quote="Claim.",assumptions=["Restriction."],deps=[],steps=[s],
                  semantic_review=dict(faithful=True,reason="核对原文",steps=[
                      dict(id="s",faithful=True,reason="核对定义域",counter_domain=True)]))
        item["reviewed_claims_sha256"]=audit["review_digest"](item,"x")
        ev=audit["validate"](dict(sha256="x",items=[item]),["Restriction.\nRestriction.\nClaim."],"x")["T"]
        with tempfile.TemporaryDirectory() as td:
            r=audit["audit_item"](item,Path(td),{}, {},False,evidence=ev)["steps"][0]
            self.assertTrue(r["counter"]["ok"])
            self.assertEqual("counter_only",r["status"])

    def test_changed_log_triggers_recompile(self):
        with tempfile.TemporaryDirectory() as td:
            folder=Path(td)
            args=(folder,"s","import Std\ntheorem auditTarget : True := True.intro","auditTarget",{})
            original=audit["compiled"](*args)
            self.assertTrue(original["ok"])
            (folder/original["log"]).write_text("interrupted")
            failed_log="Lean process unavailable"
            with patch.dict(audit["compiled"].__globals__,run_lean=lambda *a:(1,failed_log)):
                result=audit["compiled"](*args)
            self.assertFalse(result["ok"])
            self.assertEqual(failed_log,(folder/result["log"]).read_text())

    def test_offline_declaration_lookup_can_repair_an_empty_draft(self):
        pages=["Taking n = n gives n = n."]
        unit=dict(anchor="P1L1",kind="step",lines=["P1L1"],owner="",uses=[],note="单独的等式")
        step=dict(id="eq",anchor="P1L1",goal="",tactic="",counter="",note="核对自反性",issue="open",
                  imports=["Std"],source=anchored("P1L1"),needs=[],refs=[],library_queries=["demoReflection"])
        draft=dict(anchor="P1L1",assumptions=[],steps=[step],final="",complete=False,note="")
        refined=copy.deepcopy(draft)
        refined["steps"][0].update(goal="∀ n : Nat, n = n",tactic="intro n\nrfl",library_queries=[])
        replies={"inventory-0":dict(items=[]),"scan-1-0":dict(units=[unit]),
                 "passage_p1-proposal-0":draft,"passage_p1-proposal-1":refined,
                 "passage_p1-eq-at-source":dict(status="available",reason="自反性不需要额外条件"),
                 "passage_p1-review-0":dict(faithful=True,reason="完整记录等式",steps=[
                     dict(id="eq",faithful=True,reason="原句的自反性",counter_domain=False)])}
        with tempfile.TemporaryDirectory() as td:
            root=Path(td)
            mathlib=root/"mathlib"
            audit["write"](mathlib/"Mathlib/Choice.lean","theorem demoReflection (n : Nat) : n = n := rfl\n")
            audit["write"](mathlib/"Mathlib/Unavailable.lean","theorem demoReflectionGhost : False := by sorry\n")
            audit["write"](mathlib/".lake/build/lib/lean/Mathlib/Choice.olean","")
            def model(prompt,path,schema,images=()):
                if path.stem.endswith("proposal-1"):
                    self.assertIn("Mathlib.Choice",prompt)
                    self.assertIn("demoReflection (n : Nat)",prompt)
                    self.assertNotIn("demoReflectionGhost",prompt)
                reply=replies.pop(path.stem)
                audit["schema_value"](reply,schema)
                return reply
            with patch.dict(audit["propose"].__globals__,VENDOR=root,policies=lambda:"审查原推导",model_response=model,
                            page_image=lambda *args:root/"test.png"):
                card=audit["propose"](root,pages,None,"test",audit["page_inventory"](pages))
            self.assertFalse(replies)
            self.assertTrue((root/"passage_p1-library.json").is_file())
            item=card["items"][0]
            evidence=audit["validate"](card,pages,"test")[item["id"]]
            result=audit["audit_item"](item,root/"checked",{}, {},False,evidence=evidence)
            self.assertEqual("passage_checked",result["status"])

    def test_keep_going_reviews_the_original_draft_after_unsuccessful_library_refinement(self):
        pages = ["Lemma 1. First claim.\nProof. First argument.\nLemma 2. Second claim.\nProof. Second argument."]
        inventory, units = [], []
        for number, ident in enumerate(("A", "B"), 1):
            inventory.append(dict(id=ident, name=f"Lemma {number}", kind="proof", page=1, proof_pages=[1], deps=[]))
            for line, kind in ((2*number-1, "context"), (2*number, "step")):
                key = f"P1L{line}"
                units.append(dict(anchor=key, lines=[key], kind=kind, owner=ident, uses=[], note="Original text"))
        step = dict(id="one", anchor="P1L2", needs=[], refs=[], source=anchored("P1L2"), note="Original step",
                    goal="", tactic="", counter="", issue="open", imports=[], library_queries=["exampleLemma"])
        draft = dict(anchor="P1L1", assumptions=[], steps=[step], final="", complete=False, note="First usable draft")
        at_source = dict(status="available", reason="Checked the source")
        semantic = dict(faithful=True, reason="Checked the translation", steps=[
            dict(id="one", faithful=True, reason="Checked the step", counter_domain=False)])
        replies = {"inventory-0": dict(items=inventory), "scan-1-0": dict(units=units),
                   "A-proposal-0": draft, "A-one-at-source": at_source, "A-review-0": semantic}

        def model(prompt, path, *args):
            if path.stem in ("A-proposal-1", "A-proposal-2"):
                self.assertIn("exampleLemma", prompt)
                raise ValueError("Invalid refinement")
            if path.stem.startswith("B-proposal-"):
                raise ValueError("No valid draft for the second claim")
            return replies.pop(path.stem)

        propose = audit["propose"]
        seeds = audit["page_inventory"](pages)
        with tempfile.TemporaryDirectory() as td, patch.dict(propose.__globals__, model_response=model, policies=lambda: "",
                page_image=lambda *args: Path(td)/"page.png", library_search=lambda *args: ["exampleLemma"],
                rethlas_reports=lambda *args: None):
            folder = Path(td)
            card = propose(folder, pages, None, "test", seeds, keep_going=True)
            self.assertFalse(replies)
            self.assertTrue(card["partial_generation"])
            first, second = card["items"]
            self.assertEqual("First usable draft", first["note"])
            self.assertEqual(at_source, first["steps"][0]["at_source"])
            self.assertEqual(semantic, first["semantic_review"])
            selection = audit["load"](folder/"A-draft-selection.json")
            self.assertEqual((0, 2), (selection["accepted_attempt"], selection["failed_refinement"]))
            self.assertIn("generation_failure", second)
            evidence = audit["validate"](card, pages, "test")
            outcomes = {item["id"]: audit["audit_item"](item, folder/item["id"], {}, {}, False,
                        evidence=evidence[item["id"]]) for item in card["items"]}
            counts = audit["report"](card, outcomes, dict(lean="test", mathlib="test"), folder, pages, seeds)
            self.assertEqual((2, 1, 0, 1), tuple(counts[k] for k in ("proofs", "attempted", "full", "unprocessed")))
            self.assertEqual(1, counts["generation_failures"])

    def test_paper_dependency(self):
        def result(ident,goal,tactic,refs):
            step={"id":"one","page":1,"quote":"sentence","goal":goal,"tactic":tactic,"note":"","refs":refs}
            return {"id":ident,"kind":"proof","steps":[step],"final":goal,"deps":refs,"complete":True}
        with tempfile.TemporaryDirectory() as td:
            p=Path(td)
            a=result("A","∀ n : Nat, n=n","intro n\nrfl",[])
            b=result("B","∀ n : Nat, n=n","exact Dep_A.original",["A"])
            self.assertEqual(audit["audit_item"](b,p/"B",{}, {},False)["steps"][0]["status"],"blocked")
            self.assertEqual(audit["audit_item"](a,p/"A",{}, {},False)["status"],"pass")
            self.assertEqual(audit["audit_item"](b,p/"B",{}, {"A":True},False)["status"],"pass")

    def test_source_order_is_independent_of_packet_order(self):
        pages=["Theorem A.\nUse W here.\nDefine W later."]
        def step(key,anchor,quote,needs):
            return dict(id=key,anchor=anchor,quote=quote,page=1,needs=needs,refs=[],note="",goal="True",tactic="trivial")
        early=step("early","P1L2","Use W here.",["definition"])
        late=step("definition","P1L3","Define W later.",[])
        with tempfile.TemporaryDirectory() as tmp:
            for steps in ([late,early],[early,late]):
                item=dict(kind="proof",id="A",page=1,quote="Theorem A.",assumptions=[],deps=[],steps=steps,complete=True,final="True")
                evidence=audit["validate"]({"sha256":"x","items":[item]},pages,"x")["A"]
                self.assertEqual("future",evidence["early"]["status"])
                self.assertIn("P1L3",evidence["early"]["issues"][0]["reason"])
                out=audit["audit_item"](item,Path(tmp),{}, {},False,evidence=evidence)
                r=next(s for s in out["steps"] if s["id"]=="early")
                self.assertEqual(("pass","future"),(r["before_source"],r["status"]))
                self.assertTrue(r["check"]["ok"])
                self.assertEqual("future",out["status"])

    def test_source_prefix_and_later_correction(self):
        pages=["Assume x is positive.\nWe change variables.\nSECRET correction."]
        paper=audit["PaperText"](pages)
        s=dict(id="s",anchor="P1L2",page=1,quote="We change variables.",needs=[],refs=[],goal="True",
               note="SECRET correction.",source=anchored("P1L2",[basis("assumption","P1L1")],[{"start":"P1L3","end":"P1L3"}]))
        item=dict(id="T",steps=[s],assumptions=[])
        def review(prompt,path,schema):
            self.assertNotIn("SECRET",prompt)
            self.assertIn("Assume x is positive.",prompt)
            return dict(status="available",reason="有明确条件")
        with patch.dict(audit["review_at_source"].__globals__,model_response=review):
            s["at_source"]=audit["review_at_source"](paper,item,s,ROOT)
        e=audit["source_evidence"](paper,item,s,{})
        self.assertEqual("available",e["status"])
        self.assertEqual("P1L3",e["later"][0]["start"])
        s["source"]["basis"].append(basis("definition","P1L3"))
        self.assertEqual("future",audit["source_evidence"](paper,item,s,{})["status"])
        s["source"]["end"]="P1L1"
        with self.assertRaises(ValueError): audit["check_source_fields"](s,paper)

    def test_forward_reference_requires_citation_and_checked_theorem(self):
        pages=["Theorem 1.\nBy Lemma 2 the assertion follows.\nNo citation here.\nLemma 2.\nProof of lemma."]
        def result(name,key,k,goal,refs):
            s=dict(id="s",page=1,anchor=f"P1L{k}",quote=pages[0].splitlines()[k-1],
                   goal=goal,note="",refs=refs,needs=[],tactic="exact Dep_L.original" if refs else "trivial")
            return dict(id=key,kind="proof",name=name,page=1,quote=name+".",steps=[s],deps=refs,
                        assumptions=[],complete=True,final=goal)
        a=result("Theorem 1","A",2,"True",["L"])
        lemma=result("Lemma 2","L",5,"True",[])
        for item in (a,lemma):
            item["semantic_review"]=dict(faithful=True,reason="覆盖原结论",steps=[
                dict(id="s",faithful=True,reason="原文明确给出对应推导",counter_domain=False)])
            item["reviewed_claims_sha256"]=audit["review_digest"](item,"x")
        card={"sha256":"x","items":[a,lemma]}
        e=audit["validate"](card,pages,"x")["A"]
        self.assertTrue(any(b["kind"]=="forward_citation" and "By Lemma 2" in b["location"]["quote"] for b in e["s"]["basis"]))
        with tempfile.TemporaryDirectory() as td:
            root=Path(td)
            self.assertEqual("blocked",audit["audit_item"](a,root/"A",{}, {},False,evidence=e)["steps"][0]["status"])
            lev=audit["validate"](card,pages,"x")["L"]
            self.assertEqual("pass",audit["audit_item"](lemma,root/"L",{}, {},False,evidence=lev)["status"])
            self.assertEqual("pass",audit["audit_item"](a,root/"A",{}, {"L":True},False,evidence=e)["status"])
            restricted=audit["audit_item"](a,root/"A",{}, {"L":True},False,evidence=e,source_passed={"L":False})
            self.assertEqual("blocked",restricted["steps"][0]["status"])
        pages[0]=pages[0].replace("By Lemma 2 the assertion follows.","We assert this.")
        a["steps"][0]["quote"]="We assert this."
        self.assertEqual("future",audit["validate"](card,pages,"x")["A"]["s"]["status"])

    def test_legacy_ambiguous_anchor_keeps_certificate(self):
        paper=audit["PaperText"](["Theorem.\nRepeat.\nRepeat.\nwrapped\nexcerpt ends"])
        self.assertIsNone(paper.locate("Repeat.",1))
        self.assertEqual(("P1L4","P1L5"),tuple(paper.locate("wrapped excerpt",1)[k] for k in ("start","end")))
        s=dict(id="s",page=1,quote="Repeat.",goal="True",tactic="trivial",note="",needs=[],refs=[])
        item=dict(id="T",kind="proof",assumptions=[],steps=[s],complete=True,final="True")
        ev={"s":audit["source_evidence"](paper,item,s,{})}
        with tempfile.TemporaryDirectory() as td:
            out=audit["audit_item"](item,Path(td),{}, {},False,evidence=ev)
            self.assertEqual("source_pending",out["steps"][0]["status"])
            self.assertTrue(out["steps"][0]["check"]["ok"])
            self.assertNotEqual("pass",out["status"])

    def test_independent_counter_survives_future_premise(self):
        s=dict(id="s",page=1,anchor="P1L1",quote="Claim.",goal="False",tactic="done",counter="intro h\nexact h",
               needs=[],refs=[],note="",source=anchored("P1L1",[basis("definition","P1L2")]))
        s["at_source"]=dict(status="gap",reason="定义在下一行")
        item=dict(id="T",kind="proof",page=1,quote="Claim.",assumptions=[],deps=[],steps=[s],
                  semantic_review=dict(faithful=True,reason="对应原主张",steps=[
                      dict(id="s",faithful=True,reason="否定原句的无条件主张",counter_domain=True)]))
        item["reviewed_claims_sha256"]=audit["review_digest"](item,"x")
        ev=audit["validate"](dict(sha256="x",source_version=1,items=[item]),["Claim.\nCorrection."],"x")["T"]
        with tempfile.TemporaryDirectory() as td:
            r=audit["audit_item"](item,Path(td),{}, {},False,evidence=ev)["steps"][0]
            self.assertEqual(("future","refuted"),(r["source"]["status"],r["status"]))
            self.assertTrue(r["counter"]["ok"])

    def test_configured_api_key_prefers_environment_including_explicit_empty(self):
        with patch.object(sys, "platform", "darwin"), patch.object(subprocess, "run") as lookup:
            with patch.dict(os.environ, {"OPENAI_API_KEY": "fake-env"}):
                self.assertEqual("fake-env", audit["configured_api_key"]())
            with patch.dict(os.environ, {"OPENAI_API_KEY": ""}):
                with self.assertRaises(audit["APIConfigurationError"]):
                    audit["configured_api_key"]()
            lookup.assert_not_called()

    def test_configured_api_key_reads_project_keychain_item_on_macos(self):
        with patch.dict(os.environ, {}, clear=True), patch.object(sys, "platform", "darwin"), \
                patch.object(subprocess, "run") as lookup:
            lookup.return_value = subprocess.CompletedProcess([], 0, stdout=b"fake-value\n")
            self.assertEqual("fake-value", audit["configured_api_key"]())
            lookup.assert_called_once()
            self.assertEqual((["/usr/bin/security", "find-generic-password", "-s", "Proof Auditor OpenAI API",
                               "-a", str(ROOT), "-w"],), lookup.call_args.args)

    def test_configured_api_key_raises_when_no_source_is_available(self):
        with patch.dict(os.environ, {}, clear=True), patch.object(subprocess, "run") as lookup:
            lookup.return_value = subprocess.CompletedProcess([], 44, stdout=b"")
            with patch.object(sys, "platform", "linux"), self.assertRaises(audit["APIConfigurationError"]):
                audit["configured_api_key"]()
            lookup.assert_not_called()
            with patch.object(sys, "platform", "darwin"), self.assertRaises(audit["APIConfigurationError"]):
                audit["configured_api_key"]()
            lookup.assert_called_once()

    def test_responses_request_and_cache_use_the_selected_model(self):
        fixture_key = "-".join(("unit", "test", "key"))
        with tempfile.TemporaryDirectory() as td, patch("urllib.request.build_opener") as opener, patch.dict(
                os.environ, OPENAI_API_KEY=fixture_key):
            os.environ.pop("PROOF_AUDIT_MODEL", None)
            directory = Path(td)
            image = directory/"page.png"
            image.write_bytes(b"\x89PNG\r\n\x1a\nimage fixture")
            out = directory/"proposal.raw"
            expected = dict(tactic="trivial")
            schema = audit["FEEDBACK_SCHEMA"]

            def respond(request, *args, **kwargs):
                self.assertEqual("POST", request.get_method())
                self.assertEqual("https://api.openai.com/v1/responses", request.full_url)
                self.assertEqual("Bearer " + fixture_key, request.get_header("Authorization"))
                payload = json.loads(request.data)
                self.assertEqual(os.environ.get("PROOF_AUDIT_MODEL", "gpt-6.2-sol"), payload["model"])
                self.assertFalse(payload.get("tools", []))
                self.assertNotIn("previous_response_id", payload)
                self.assertIs(payload["store"], False)
                fmt = payload["text"]["format"]
                self.assertEqual("json_schema", fmt["type"])
                self.assertIs(fmt["strict"], True)
                self.assertEqual(schema, fmt["schema"])
                content = [c for message in payload["input"] for c in message["content"]]
                self.assertTrue(any(c["type"] == "input_text" and "a claim" in c["text"] for c in content))
                embedded, = [c["image_url"] for c in content if c["type"] == "input_image"]
                prefix, encoded = embedded.split(",", 1)
                self.assertEqual("data:image/png;base64", prefix)
                self.assertEqual(image.read_bytes(), base64.b64decode(encoded, validate=True))
                return io.BytesIO(json.dumps(responses_receipt(expected, payload["model"])).encode())

            http = opener.return_value.open
            http.side_effect = respond
            def call():
                return audit["model_response"]("a claim", out, schema, [image])
            self.assertEqual(expected, call())
            raw = directory/"api-responses"/"gpt-6.2-sol"/out.name
            self.assertEqual(expected, json.loads(raw.read_text()))
            self.assertEqual("resp_test", json.loads(raw.with_suffix(".log").read_text())["id"])
            with patch.dict(os.environ, OPENAI_API_KEY=""):
                self.assertEqual(expected, call())
            self.assertEqual(1, http.call_count)
            with patch.dict(os.environ, PROOF_AUDIT_MODEL="test-other-model"):
                self.assertEqual(expected, call())
            self.assertEqual(2, http.call_count)
            self.assertTrue(raw.is_file())
            self.assertTrue((raw.parents[1]/"test-other-model"/out.name).is_file())
            # Independently rehashing a changed .raw must not detach it from the API receipt.
            raw.write_text(json.dumps(dict(tactic="modified")))
            memo_path = raw.with_suffix(".memo.json")
            memo = json.loads(memo_path.read_text())
            memo["raw"] = audit["digest"](raw.read_bytes())
            audit["save"](memo_path, memo)
            with patch.dict(os.environ, OPENAI_API_KEY=""), self.assertRaises(audit["ModelCallError"]):
                call()
            self.assertEqual(2, http.call_count)

    def test_responses_rejects_missing_credentials_refusals_tools_and_incomplete_output(self):
        with tempfile.TemporaryDirectory() as td, patch("urllib.request.build_opener") as opener, patch.dict(
                os.environ, OPENAI_API_KEY="", PROOF_AUDIT_MODEL="test-model"):
            out = Path(td)/"answer.raw"
            def call():
                return audit["model_response"]("a claim", out, audit["FEEDBACK_SCHEMA"])
            with self.assertRaises(audit["APIConfigurationError"]):
                call()
            opener.assert_not_called()
            os.environ["OPENAI_API_KEY"] = "test-key"
            http = opener.return_value.open
            http.side_effect = urllib.error.HTTPError("https://api.openai.com/v1/responses", 401,
                "Unauthorized", {}, io.BytesIO(b'{"error":{"message":"invalid test-key"}}'))
            with self.assertRaises(audit["APIConfigurationError"]) as failure:
                call()
            self.assertNotIn("test-key", str(failure.exception))
            self.assertFalse(any(b"test-key" in f.read_bytes() for f in Path(td).rglob("*") if f.is_file()))
            http.side_effect = None
            completed = responses_receipt({"tactic": "trivial"}, "test-model")
            refusal = copy.deepcopy(completed)
            refusal["output"][0]["content"] = [dict(type="refusal", refusal="Declined")]
            for invalid in (dict(completed, status="incomplete", incomplete_details={"reason":"max_output_tokens"}),
                            refusal, dict(completed, output=[dict(type="web_search_call"), *completed["output"]])):
                with self.subTest(invalid=invalid), self.assertRaises(audit["ModelCallError"]):
                    http.return_value = io.BytesIO(json.dumps(invalid).encode())
                    call()
            self.assertFalse(list(Path(td).rglob("*.memo.json")))

    def test_integrity_checked_cli_cache_can_resume_offline(self):
        schema = audit["FEEDBACK_SCHEMA"]
        prompt = "check this claim"
        legacy_prompt = "本次审查只使用本消息和附图。禁止调用工具读取其他文件、历史聊天或参考答案。\n" + prompt
        key = audit["digest"]((legacy_prompt + audit["encode"](schema) + audit["encode"]([])).encode())
        value = {"tactic":"trivial"}
        events = [dict(type="thread.started", thread_id="test"), dict(type="turn.started"),
                  dict(type="item.completed", item=dict(type="agent_message", text=json.dumps(value))),
                  dict(type="turn.completed")]
        with tempfile.TemporaryDirectory() as td, patch("urllib.request.build_opener") as opener, patch.dict(
                os.environ, OPENAI_API_KEY=""):
            out = Path(td)/"legacy.raw"
            log = out.with_suffix(".log")
            out.write_text(json.dumps(value))
            audit["save"](out.with_suffix(".schema.json"), schema)
            log.write_text("\n".join(json.dumps(e) for e in events))
            memo = out.with_suffix(".memo.json")
            audit["save"](memo, dict(key=key, raw=audit["digest"](out.read_bytes()), events=audit["digest"](log.read_bytes())))
            self.assertEqual(value, audit["model_response"](prompt, out, schema))
            self.assertFalse(list((Path(td)/"api-responses").rglob("*.memo.json")))
            out.write_text('{"tactic":"changed"}')
            with self.assertRaises(OSError):
                audit["model_response"](prompt, out, schema)
            out.write_text(json.dumps(value))
            events.insert(2, dict(type="item.completed", item=dict(type="command_execution")))
            log.write_text("\n".join(json.dumps(e) for e in events))
            audit["save"](memo, dict(key=key, raw=audit["digest"](out.read_bytes()), events=audit["digest"](log.read_bytes())))
            with self.assertRaises(OSError):
                audit["model_response"](prompt, out, schema)
            opener.assert_not_called()

    def test_blind_run_rejects_tool_events(self):
        message='{"type":"item.completed","item":{"type":"agent_message"}}\n{"type":"turn.completed"}'
        audit["verify_model_events"](message)
        for events in ('', '{"type":"item.started","item":{"type":"command_execution"}}\n'+message):
            with self.assertRaises(OSError): audit["verify_model_events"](events)

    def test_cut_is_shared_by_context_evidence_and_displayed_claim(self):
        line="Hence n > 0. From now on suppose n = 7."
        p=audit["PaperText"]([line])
        key="P1L1"
        s=dict(id="s",anchor=key,page=1,quote=line,goal="",needs=[],refs=[],note="",issue="gap",
               source=dict(start=key,end=key,cut="Hence n > 0.",basis=[basis("assumption",key)],
                           later=[dict(start=key,end=key)]))
        item=dict(id="A",kind="proof",name="Claim",page=1,quote="Claim",deps=[],assumptions=[],steps=[s])
        audit["check_source_fields"](s,p)
        def review(prompt,*args):
            payload=json.loads(prompt.split("\n",1)[1])
            self.assertNotIn("suppose n = 7",prompt)
            self.assertEqual([[key,"Hence n > 0."]],payload["context"])
            self.assertEqual("Hence n > 0.",payload["basis"][0]["quote"])
            return dict(status="gap",reason="缺少正性条件。 / Positivity is unsupported.")
        with patch.dict(audit["review_at_source"].__globals__,model_response=review):
            s["at_source"]=audit["review_at_source"](p,item,s,ROOT)
        ev=audit["source_evidence"](p,item,s,{})
        self.assertEqual("gap",ev["status"])
        self.assertEqual("Hence n > 0.",ev["basis"][0]["location"]["quote"])
        self.assertEqual("source_pending",ev["basis"][0]["timing"])
        self.assertEqual("From now on suppose n = 7.",ev["later"][0]["quote"])
        with tempfile.TemporaryDirectory() as td:
            folder=Path(td)
            result=audit["audit_item"](item,folder/"A",{}, {},False,evidence={"s":ev})
            card=dict(sha256="test",origin="fixture",items=[item])
            with patch.dict(audit["report"].__globals__,rethlas_reports=lambda *args:None):
                audit["report"](card,{"A":result},dict(lean="test",mathlib="test"),folder,[line],audit["page_inventory"]([line]))
            report=(folder/"report.md").read_text()
            self.assertIn("> Hence n > 0.\n",report)
            self.assertIn("原文 / Source · “Hence n > 0.”",report)
            self.assertNotIn(line,report)

    def test_old_uncut_context_cannot_certify_assumptions_or_refutation_scope(self):
        line="The claim is false. New assumption."
        p=audit["PaperText"]([line])
        s=dict(id="s",anchor="P1L1",page=1,quote=line,needs=[],refs=[],note="",
               goal="False",counter="intro h\nexact h",tactic="done",
               source=dict(start="P1L1",end="P1L1",cut="The claim is false.",basis=[basis("assumption","P1L1")],later=[]),
               at_source=dict(status="available",reason="An earlier review saw the entire line."))
        item=dict(id="A",kind="proof",name="Claim",page=1,quote=line,deps=[],assumptions=[],steps=[s],
                  semantic_review=dict(faithful=True,reason="Checked.",steps=[
                      dict(id="s",faithful=True,reason="Checked the refutation domain.",counter_domain=True)]))
        item["reviewed_claims_sha256"]=audit["review_digest"](item,"test")
        card=dict(sha256="test",source_version=1,items=[item])
        ev=audit["validate"](card,[line],"test")["A"]
        self.assertEqual("source_pending",ev["s"]["status"])
        self.assertEqual("source_pending",ev["s"]["basis"][0]["timing"])
        with tempfile.TemporaryDirectory() as td:
            r=audit["audit_item"](item,Path(td),{}, {},False,evidence=ev)["steps"][0]
        self.assertEqual("counter_only",r["status"])
        self.assertTrue(r["counter"]["ok"])
        # A separate review may have confirmed an unconditional refutation
        # that uses none of the ambiguous evidence on the cut line.
        s["source"]["basis"]=[]
        item["reviewed_claims_sha256"]=audit["review_digest"](item,"test")
        ev=audit["validate"](card,[line],"test")["A"]
        with tempfile.TemporaryDirectory() as td:
            self.assertEqual("refuted",audit["audit_item"](item,Path(td),{}, {},False,evidence=ev)["steps"][0]["status"])
        del item["semantic_review"]
        with tempfile.TemporaryDirectory() as td:
            self.assertEqual("counter_only",audit["audit_item"](item,Path(td),{}, {},False,registered=True,evidence=ev)["steps"][0]["status"])

    def test_a_forward_reference_on_a_cut_line_must_precede_the_cut(self):
        key="P1L1"
        for prefix,suffix,expected in [
                ("By Lemma 2 the claim follows.","Lemma 2 holds.","available"),
                ("The claim follows.","Lemma 2 holds.","future")]:
            line=f"{prefix} {suffix}"
            paper=audit["PaperText"]([line])
            s=dict(id="s",anchor=key,goal="True",needs=[],refs=["L"],
                   source=dict(start=key,end=key,cut=prefix,basis=[basis("reference",key,"L")],later=[]))
            item=dict(id="A",steps=[s],assumptions=[])
            lemma=dict(id="L",name="Lemma 2",page=1,quote=suffix,steps=[])
            def review(prompt,*args):
                self.assertNotIn(suffix,prompt)
                return dict(status="available",reason="Checked without the suffix.")
            with patch.dict(audit["review_at_source"].__globals__,model_response=review):
                s["at_source"]=audit["review_at_source"](paper,item,s,ROOT)
            ev=audit["source_evidence"](paper,item,s,{"L":lemma})
            self.assertEqual(expected,ev["status"])
            self.assertEqual(prefix,ev["basis"][0]["location"]["quote"])
            self.assertEqual(expected=="available",any(b["kind"]=="forward_citation" for b in ev["basis"]))
            # The same rule applies when it is the proof, rather than the
            # declaration, that appears later on the line.
            earlier=audit["PaperText"](["Lemma 2.\n"+line])
            s["anchor"]=s["source"]["start"]=s["source"]["end"]="P1L2"
            s["source"]["basis"]=[basis("reference","P1L2","L")]
            lemma.update(quote="Lemma 2.",steps=[dict(quote=suffix,page=1)])
            self.assertEqual(expected,audit["source_evidence"](earlier,item,s,{"L":lemma})["status"])

    def test_legacy_same_line_assumptions_respect_exact_excerpts(self):
        line="Suppose A. Therefore B. Now take C."
        paper=audit["PaperText"]([line])
        s=dict(id="s",page=1,quote="Therefore B.",needs=[],refs=[])
        item=dict(steps=[s],assumptions=[])
        for quote,status in (("Suppose A.","available"),("Now take C.","future"),("Therefore B.","source_pending")):
            item["assumptions"]=[quote]
            self.assertEqual(status,audit["source_evidence"](paper,item,s,{})["status"])

    def test_claim_can_stop_inside_the_line_where_the_next_derivation_opens(self):
        # The range clause ends mid-line before the next case opens.
        p=audit["PaperText"](["Hence Proposition 3.8 gives the bound for\nsmall H. If H is large, then Lemma 2.8 gives\nthe estimate."])
        claim=dict(id="a",anchor="P1L1",source=dict(start="P1L1",end="P1L2",cut="",basis=[basis("assumption","P1L2")],later=[]),
                   at_source=dict(status="available",reason="同句范围"),needs=[],refs=[],goal="True")
        case=dict(id="b",anchor="P1L2",source=anchored("P1L2"),needs=[],refs=[])
        bounds=[(1,1),(1,2)]
        with self.assertRaisesRegex(ValueError,"P1L1.*吞入.*P1L2.*source.cut"):
            audit["check_claim_boundary"](claim,bounds)
        claim["source"]["cut"]="small H."
        audit["check_source_fields"](claim,p)
        audit["check_claim_boundary"](claim,bounds)
        self.assertEqual("Hence Proposition 3.8 gives the bound for small H.",p.location(claim)["quote"])
        seen=[]
        with patch.dict(audit["review_at_source"].__globals__,model_response=lambda prompt,*a:seen.append(prompt) or dict(status="available",reason="ok")):
            audit["review_at_source"](p,dict(id="t",steps=[claim,case]),claim,Path(tempfile.mkdtemp()))
        self.assertNotIn("Lemma 2.8",seen[0])
        ev=audit["source_evidence"](p,dict(steps=[claim,case]),claim,{})
        self.assertEqual("available",ev["status"])
        self.assertEqual("small H.",ev["basis"][0]["location"]["quote"])
        # The next claim's own line is unaffected; a cut cannot reach past the boundary line.
        audit["check_source_fields"](case,p)
        claim["source"].update(end="P1L3",cut="the")
        with self.assertRaisesRegex(ValueError,"吞入"):
            audit["check_claim_boundary"](claim,bounds)

    def test_cut_must_be_a_strict_word_prefix_of_the_end_line(self):
        p=audit["PaperText"](["Claim for\nsmall H. If H is large, then"])
        for cut in ("small H. If H is large, then","sma","large H.","  "):
            s=dict(id="a",anchor="P1L1",source=dict(start="P1L1",end="P1L2",cut=cut,basis=[],later=[]))
            with self.subTest(cut=cut), self.assertRaisesRegex(ValueError,"source.cut"):
                audit["check_source_fields"](s,p)
        s["source"]["cut"]="small  H."
        audit["check_source_fields"](s,p)

    def test_inline_condition_can_finish_on_following_line(self):
        p=audit["PaperText"](["Claim for x,\nwhere x is positive.\nNew definition."])
        s=dict(id="s",anchor="P1L1",source=dict(start="P1L1",end="P1L2",basis=[basis("assumption","P1L2")],later=[]),
               at_source=dict(status="available",reason="同一陈述末尾的条件"),needs=[],refs=[])
        item=dict(steps=[s],assumptions=[])
        self.assertEqual("available",audit["source_evidence"](p,item,s,{})["status"])
        s["source"]["basis"].append(basis("definition","P1L3"))
        self.assertEqual("future",audit["source_evidence"](p,item,s,{})["status"])

    def test_numbered_results_and_named_proof_pages(self):
        pages=["Theorem 1. A holds.", "Lemma 2. B holds.\nProof. Immediate.",
               "Proof of Theorem 1. Apply Lemma 2."]
        locations=audit["inventory_locations"](pages)
        headings,proofs=locations
        self.assertEqual({"theorem 1":["P1L1"],"lemma 2":["P2L1"]},headings)
        self.assertEqual({"theorem 1":["P3L1"],"lemma 2":["P2L2"]},proofs)
        theorem=dict(id="A",name="Theorem 1",kind="proof",page=1,proof_pages=[3])
        lemma=dict(id="B",name="Lemma 2",kind="proof",page=2,proof_pages=[2])
        entries=[theorem,lemma]
        audit["check_inventory"](entries,locations)
        with self.assertRaisesRegex(ValueError,"lemma 2.*P2L1"):
            audit["check_inventory"]([theorem],locations)
        with self.assertRaisesRegex(ValueError,"P2L2"):
            audit["check_inventory"]([theorem,dict(lemma,kind="external")],locations)
        for changes,error in (({"page":2},"声明定位"),({"anchor":"P1L2"},"声明定位"),
                              ({"kind":"external"},"P3L1"),({"proof_pages":[]},"P3L1")):
            with self.subTest(changes=changes),self.assertRaisesRegex(ValueError,error):
                audit["check_inventory"]([dict(theorem,**changes),lemma],locations)
        with self.assertRaisesRegex(ValueError,"重复收录"):
            audit["check_inventory"]([*entries,dict(theorem,id="duplicate")],locations)

    def partial_generation_fixture(self):
        lines=["Lemma 1. A.", "Proof. A.", "Theorem 2. B.", "Proof. By Lemma 1, B.",
               "Thus this separate estimate follows."]
        units=[]
        for i,owner in enumerate(("L","L","T","T",""),1):
            key=f"P1L{i}"
            units.append(dict(anchor=key,lines=[key],kind="context" if i in (1,3) else "step",
                              owner=owner,uses=["L"] if i==4 else [],note="逐行核对 / Source line"))
        base=dict(kind="proof",page=1,proof_pages=[1],assumptions=[],steps=[],complete=False,
                  final="",generation_failure="引用未通过校验 / Citation failed validation")
        lemma=dict(base,id="L",name="Lemma 1",anchor="P1L1",quote=lines[0],deps=[])
        passage=dict(base,id="passage_p1",name="第 1 页独立推导 / Independent derivation on page 1",
                     anchor="P1L5",quote=lines[4],kind="passage",deps=[])
        step=dict(id="use",anchor="P1L4",page=1,quote=lines[3],goal="False",needs=[],refs=["L"],
                  note="",tactic="done",counter="intro h\nexact h",issue="open",
                  source=anchored("P1L4",[basis("reference","P1L4","L")]),
                  at_source=dict(status="available",reason="可用 / Available"))
        theorem=dict(id="T",name="Theorem 2",kind="proof",page=1,proof_pages=[1],anchor="P1L3",
                     quote=lines[2],deps=["L"],assumptions=[],steps=[step],complete=True,final="False",
                     semantic_review=dict(faithful=True,reason="覆盖原文 / Covers source",
                         steps=[dict(id="use",faithful=True,reason="对应原文 / Matches source",counter_domain=True)]))
        theorem["reviewed_claims_sha256"]=audit["review_digest"](theorem,"test")
        return ["\n".join(lines)],dict(items=[lemma,theorem,passage],source_version=1,sha256="test",
                page_review=[units],partial_generation=True,origin="test")

    def test_partial_generation_requires_registered_locations_and_empty_unprocessed_entries(self):
        pages,card=self.partial_generation_fixture()
        audit["validate"](card,pages,"test")
        with self.assertRaises(ValueError):
            audit["validate"](dict(card,partial_generation=False),pages,"test")
        for changes in (dict(complete=True),dict(final="True"),dict(assumptions=["False"]),
                        dict(semantic_review={}),dict(steps=[dict(id="ghost")]),dict(generation_failure="English only"),
                        dict(anchor="P1L2",quote="Proof. A.")):
            with self.subTest(changes=changes),self.assertRaises(ValueError):
                altered=copy.deepcopy(card)
                altered["items"][0].update(changes)
                audit["validate"](altered,pages,"test")
        for altered_item in ("passage","success","absent"):
            with self.subTest(altered_item=altered_item),self.assertRaises(ValueError):
                altered=copy.deepcopy(card)
                if altered_item=="passage":
                    altered["items"][2].update(anchor="P1L2",quote="Proof. A.")
                elif altered_item=="success":
                    altered["items"][1]["steps"][0].update(anchor="P1L2",quote="Proof. A.",source=anchored("P1L2"))
                else:
                    altered["items"].pop()
                audit["validate"](altered,pages,"test")

    def test_partial_generation_keeps_evidence_without_counting_a_verdict(self):
        pages,card=self.partial_generation_fixture()
        evidence=audit["validate"](card,pages,"test")
        lemma,theorem,passage=card["items"]
        self.assertEqual(["L"],evidence["T"]["use"]["unprocessed_dependencies"])
        with tempfile.TemporaryDirectory() as td:
            root=Path(td)
            for x in (lemma,passage):
                result=audit["audit_item"](x,root/x["id"],{}, {},False,registered=True,evidence=evidence[x["id"]])
                self.assertEqual(("skipped",[]),(result["status"],result["steps"]))
                self.assertNotIn("assembly",result)
            result=audit["audit_item"](theorem,root/"T",{}, {"L":True},False,evidence=evidence["T"])
            r=result["steps"][0]
            self.assertEqual(("counter_only",False,True),(r["status"],r["counter_domain"],r["counter"]["ok"]))
            self.assertEqual({"L":False},r["verified_refs"])
            self.assertNotIn("assembly",result)
            self.assertIn("unprocessed",r["diagnostic"])
            self.assertIn("未处理",r["diagnostic"])
            with patch.dict(audit["report"].__globals__,rethlas_reports=lambda *args: None):
                audit["report"](card,{"L":dict(status="pass",steps=[dict(id="ghost",status="pass")]),"T":result},
                                dict(lean="test",mathlib="test"),root,pages,audit["page_inventory"](pages))
            saved=audit["load"](root/"results.json")
            self.assertEqual("skipped",saved["outcomes"]["L"]["status"])
            self.assertEqual(2,saved["counts"]["generation_failures"])
            self.assertEqual(1,saved["counts"]["unprocessed"])
            register=audit["load"](root/"page-register.json")
            self.assertEqual((2,1,2),tuple(register["counts"][k] for k in ("pending","mapped","unprocessed_registered_anchors")))
            rows={row["anchor"]:row for row in register["pages"][0]["rows"]}
            for anchor,item_id in (("P1L2","L"),("P1L5","passage_p1")):
                self.assertEqual([item_id],rows[anchor]["unprocessed_items"])
                self.assertEqual([],rows[anchor]["steps"])
            self.assertEqual("counter_only",rows["P1L4"]["steps"][0]["status"])
            report=(root/"report.md").read_text()
            self.assertIn("部分审查报告 / Partial proof audit report",report)
            self.assertIn(lemma["generation_failure"],report)
            self.assertNotIn("ghost",report)

    def test_unlocated_unprocessed_prerequisite_and_registered_source_boundary(self):
        pages,card=self.partial_generation_fixture()
        step=card["items"][1]["steps"][0]
        step.update(refs=[],source=anchored("P1L4"))
        card["page_review"][0][3]["uses"]=[]
        evidence=audit["validate"](card,pages,"test")
        self.assertEqual(["L"],evidence["T"]["use"]["unprocessed_dependencies"])
        step["source"]["end"]="P1L5"
        with self.assertRaisesRegex(ValueError,"P1L5"):
            audit["validate"](card,pages,"test")

    def test_bilingual_verdicts_keep_step_scopes_and_machine_codes(self):
        # A single page with a distinct anchor for each verdict checks both views
        # of a step without relying on a particular PDF or on a model response.
        examples = [
            ("identity", "pass", "已验证", "verified"),
            ("strict", "refuted", "原文范围内已证伪", "refuted under the original assumptions"),
            ("square", "counter_only", "译出命题已证伪，原文适用范围待核", "formalized claim refuted"),
            ("limit", "open", "本次未能判定", "undetermined"),
            ("bound", "gap", "原文依据不足", "insufficient"),
            ("consequence", "blocked", "前置步骤未通过", "prerequisite"),
            ("scope", "source_pending", "原文依据待核", "source justification"),
            ("definition", "future", "依赖后文条件", "condition introduced later"),
            ("translation", "translation_pending", "译文对应待核", "formalization"),
        ]
        steps = []
        results = []
        for row, (sid, code, _, _) in enumerate(examples, 1):
            steps.append(dict(id=sid, page=1, anchor=f"P1L{row}", goal="True", quote=f"Claim {row}.",
                              needs=[], note=""))
            result = dict(id=sid, status=code)
            if code in ("refuted", "counter_only"):
                steps[-1]["counter"] = "test"
                result["counter"] = dict(ok=True, file=f"{sid}.lean", log=f"{sid}.log")
            results.append(result)
        pages = ["\n".join(s["quote"] for s in steps)]
        item = dict(id="lemma", kind="proof", name="Lemma", page=1, steps=steps,
                    deps=[], assumptions=[], quote="Statement.")
        card = dict(sha256="test", origin="fixture", items=[item])
        outcomes = {"lemma": dict(status="refuted", steps=results)}
        with tempfile.TemporaryDirectory() as td:
            folder = Path(td)
            with patch.dict(audit["report"].__globals__, rethlas_reports=lambda *args: None):
                audit["report"](card, outcomes, dict(lean="test", mathlib="test"), folder, pages,
                                audit["page_inventory"](pages))
            report = (folder/"report.md").read_text()
            register = (folder/"page-register.md").read_text()
            saved = audit["load"](folder/"results.json")["outcomes"]["lemma"]
            self.assertEqual("refuted", saved["status"])
            self.assertEqual([r["status"] for r in results], [r["status"] for r in saved["steps"]])
            records = audit["load"](folder/"page-register.json")["pages"][0]["rows"]
            for row, (sid, code, chinese, english) in enumerate(examples):
                with self.subTest(step=sid, status=code):
                    anchor = f"step-lemma-{sid}"
                    heading = report.split(f'<a id="{anchor}"></a>', 1)[1].strip().splitlines()[0]
                    link = next(line for line in register.splitlines() if f"(report.md#{anchor})" in line)
                    for location in (heading, link):
                        self.assertIn(chinese, location)
                        self.assertIn(english, location.lower())
                        self.assertIn(audit["STATES"][code], location)
                    self.assertEqual(code, records[row]["steps"][0]["status"])
            item_heading = report.split('<a id="item-lemma"></a>', 1)[1].strip().splitlines()[0]
            self.assertIn("原论证含已证伪的步骤", item_heading)
            self.assertIn("step", item_heading.lower())
            self.assertIn("refuted", item_heading.lower())

    def test_report_explains_undecided_steps_and_counter_evidence(self):
        failed = dict(ok=False, exit=1, file="attempt.lean", log="attempt.log")
        def rejected(path):
            return dict(path=path, attempt=1, detail="unsupported tactic")

        # Each row contains the proposed goal and counter, the saved checks, and
        # the evidence that the reader should see for this specific step.
        cases = [
            ("missing", "", "", {}, ("尚无可提交的 Lean 命题", "未提供反证候选")),
            ("forward", "True", "", dict(check=failed), ("正向证明未通过验证", "未提供反证候选")),
            ("preflight", "True", "", dict(diagnostics=[rejected("check")]), ("未能提交给 Lean",)),
            ("negative", "True", "done", dict(check=failed, counter=failed),
             ("正向证明未通过验证", "反证候选未通过验证")),
            ("unused", "", "done", {}, ("尚无可提交的 Lean 命题", "反证候选尚未提交给 Lean")),
            ("invalid", "True", "unsupported", dict(check=failed, diagnostics=[rejected("counter")]),
             ("反证候选未能提交给 Lean",)),
        ]
        steps = [dict(id=sid, goal=goal, counter=counter, page=1, quote="Claim.", note="",
                      anchor="P1L1", needs=[]) for sid, goal, counter, _, _ in cases]
        item = dict(id="lemma", name="Lemma", kind="proof", page=1, quote="Claim.",
                    assumptions=[], deps=[], steps=steps)
        card = dict(sha256="test", origin="fixture", items=[item])
        outcomes = {"lemma": dict(status="open", steps=[
            dict(id=sid, status="open", **checks) for sid, _, _, checks, _ in cases])}
        with tempfile.TemporaryDirectory() as td:
            folder = Path(td)
            with patch.dict(audit["report"].__globals__, rethlas_reports=lambda *args: None):
                audit["report"](card, outcomes, dict(lean="test", mathlib="test"), folder,
                                ["Claim."], audit["page_inventory"](["Claim."]))
            report = (folder/"report.md").read_text()
            self.assertIn("counterexample", report.lower())
            self.assertIn("proof of negation", report.lower())
            self.assertIn("本次未能判定", (folder/"page-register.md").read_text())
            for sid, _, counter, checks, expected in cases:
                with self.subTest(step=sid):
                    section = report.split(f'<a id="step-lemma-{sid}"></a>', 1)[1].split('<a id=', 1)[0]
                    self.assertIn("本次未能判定", section)
                    for message in expected:
                        self.assertIn(message, section)
                    if counter:
                        self.assertNotIn("未提供反证候选", section)
                    if "counter" not in checks:
                        self.assertNotIn("反证候选未通过验证", section)

    def test_inventory_ignores_wrapped_ordinary_references(self):
        pages=["Lemma 1.2 (An estimate). Let x be positive.\nWe invoke the bound from\nTheorem 2.1.\n"
               "Theorem 3.4 with the preceding estimate suffices.\nProof of Lemma 1.2. We compute.\n"
               "Lemma 5. Assume B.\n\nExample. Here is a new claim.\nProof. This proves the example."]
        headings,proofs=audit["inventory_locations"](pages)
        self.assertEqual({"lemma 1.2":["P1L1"],"lemma 5":["P1L6"]},headings)
        self.assertEqual({"lemma 1.2":["P1L5"]},proofs)

    def test_inventory_retry_supplies_all_missing_locations(self):
        pages=["Lemma 1. A holds.\nProof. Direct.\nLemma 2. B holds."]
        row=dict(id="a",name="Lemma 1",page=1,kind="proof",proof_pages=[1],deps=[])
        rows=[row,dict(row,id="b",name="Lemma 2",kind="external",proof_pages=[])]
        prompts=[]
        class NextStage(Exception): pass
        def respond(prompt,*args):
            prompts.append(prompt)
            return dict(items=[] if len(prompts)==1 else rows)
        def reached_page_review(*args):
            raise NextStage
        with tempfile.TemporaryDirectory() as td,patch.dict(audit["propose"].__globals__,model_response=respond,
                read_pages=reached_page_review):
            with self.assertRaises(NextStage): audit["propose"](Path(td),pages,None,"test",[])
        self.assertEqual(2,len(prompts))
        self.assertIn("P1L2",prompts[0])
        self.assertRegex(prompts[1],r"全文清单缺少 lemma 1.*P1L1.*lemma 2.*P1L3")

if __name__=="__main__":
    unittest.main()
