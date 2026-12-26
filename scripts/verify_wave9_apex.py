#!/usr/bin/env python3
"""Unified Wave-9 Apex verification oracle:
1. AST audit across all Python verifiers (zero floats, zero ast.Div).
2. Runs exact Rankin multi-degree peeling & repeated-root verifier (verify_rankin_apex.py).
3. Runs exact M01 weighted-sampling A=1.635 verifier (verify_m01_apex.py).
4. Audits Lean 4 axiom output (VerifyAxioms.lean) strictly within [propext, Classical.choice, Quot.sound].
5. Executes a live Lean kernel negative control (injecting sorry into a temp file and confirming non-zero exit).
"""

import ast
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

if not __debug__:
    raise SystemExit("ERROR: Run without -O so all assertions remain enabled.")

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS = ROOT.joinpath("scripts")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def ast_audit(path: Path) -> None:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=path.name)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal in {path.name}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"float() call in {path.name}")
        if isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            raise AssertionError(f"ast.Div ('/') in {path.name}")


def run_step(cmd, cwd=ROOT, check=True):
    print(f"\n>>> Running: {' '.join(cmd)}", flush=True)
    res = subprocess.run(cmd, cwd=cwd, text=True)
    if check and res.returncode != 0:
        raise SystemExit(f"FAILED (exit {res.returncode}): {' '.join(cmd)}")
    return res


def check_axioms_file(path: Path) -> None:
    text = path.read_text(encoding="utf-8")
    assert "sorryAx" not in text, "FORBIDDEN: sorryAx found in axiom output!"
    assert "Lean.ofReduceBool" not in text, "FORBIDDEN: Lean.ofReduceBool found in axiom output!"
    assert "Lean.trustCompiler" not in text, "FORBIDDEN: Lean.trustCompiler found in axiom output!"
    seen = 0
    for line in text.splitlines():
        if "depends on axioms:" in line or "does not depend on any axioms" in line:
            seen += 1
    assert seen >= 18, f"Expected >= 18 audited declarations in {path.name}, found {seen}"
    for match in re.finditer(r"depends on axioms:\s*\[([^\]]+)\]", text):
        axs = {a.strip() for a in match.group(1).split(",") if a.strip()}
        bad = axs - ALLOWED_AXIOMS
        assert not bad, f"Disallowed axioms in {path.name}: {bad}"
    print(f"Axiom audit PASSED ({seen} audited declarations; strictly subset of {sorted(ALLOWED_AXIOMS)}).")


def find_lake() -> str:
    exe = shutil.which("lake")
    if exe:
        return exe
    for cand in ("lake", "lake.exe"):
        p = Path.home().joinpath(".elan", "bin", cand)
        if p.exists():
            return str(p)
    raise FileNotFoundError("Could not locate lake executable on PATH or under ~/.elan/bin")


def live_lean_tamper_control() -> None:
    with tempfile.TemporaryDirectory() as td:
        p = Path(td).joinpath("TamperControl.lean")
        p.write_text("theorem tampered_false_claim : 1 = 2 := by sorry\n", encoding="utf-8")
        res = subprocess.run(
            [find_lake(), "env", "lean", "-DwarningAsError=true", str(p)],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        assert res.returncode != 0, "CRITICAL: Lean accepted tampered sorry file under -DwarningAsError=true!"
        print("Live Lean kernel negative control PASSED (sorry tamper rejected with non-zero exit).")


def main():
    for name in ("verify_rankin_apex.py", "verify_m01_apex.py", "verify_wave9_apex.py"):
        ast_audit(SCRIPTS.joinpath(name))
    print("Global AST audit PASSED across all 3 verifier scripts (0 floats, 0 ast.Div).")

    run_step([sys.executable, "-I", "-B", str(SCRIPTS.joinpath("verify_rankin_apex.py"))])
    run_step([sys.executable, "-I", "-B", str(SCRIPTS.joinpath("verify_m01_apex.py"))])

    axioms_path = ROOT.joinpath("audit_artifacts", "verify_axioms_output.txt")
    assert axioms_path.exists(), f"Missing {axioms_path}"
    check_axioms_file(axioms_path)
    live_lean_tamper_control()
    print("\nALL WAVE-9 APEX VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
