#!/usr/bin/env python3
"""Verify README.md axiom audit parity against audit_artifacts/verify_axioms_output.txt."""

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
AXIOMS_FILE = ROOT.joinpath("audit_artifacts", "verify_axioms_output.txt")
README_FILE = ROOT.joinpath("README.md")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def normalize(s: str) -> str:
    return "\n".join(line.rstrip() for line in s.replace("\r\n", "\n").strip().splitlines())


def main() -> None:
    expected = normalize(AXIOMS_FILE.read_text(encoding="utf-8"))
    readme = README_FILE.read_text(encoding="utf-8").replace("\r\n", "\n")

    assert "sorryAx" not in expected, "sorryAx found in verify_axioms_output.txt"
    assert "Lean.ofReduceBool" not in expected, "Lean.ofReduceBool found in verify_axioms_output.txt"
    for m in re.finditer(r"depends on axioms:\s*\[([^\]]+)\]", expected):
        bad = {x.strip() for x in m.group(1).split(",") if x.strip()} - ALLOWED
        assert not bad, f"Unexpected axioms: {bad}"

    m = re.search(r"<!-- AXIOM_AUDIT_START -->\s*```text\n(.*?)\n```\s*<!-- AXIOM_AUDIT_END -->", readme, re.S)
    assert m is not None, "Missing <!-- AXIOM_AUDIT_START --> ... <!-- AXIOM_AUDIT_END --> block in README.md"
    actual = normalize(m.group(1))
    assert actual == expected, "README.md axiom audit block does not match audit_artifacts/verify_axioms_output.txt!"
    print("README axiom parity check PASSED (exact verbatim match, zero sorryAx, zero native_decide).")


if __name__ == "__main__":
    main()
