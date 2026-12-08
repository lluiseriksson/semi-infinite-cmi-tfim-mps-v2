"""AST Zero-Float Audit for ARR-2026-7X027P5YTZ9M88CK (v2).

Parses all Python modules in src/ and tests/ and fails if any float literal,
float()/complex() call, or floating-point library import (numpy/scipy/math/mpmath)
appears anywhere in the exact verification codebase.
"""
from __future__ import annotations

import ast
import pathlib
import sys

FORBIDDEN_IMPORTS = {"numpy", "scipy", "math", "cmath", "mpmath"}
FORBIDDEN_CALLS = {"float", "complex", "evalf", "Float", "N"}


def audit_file(path: pathlib.Path) -> list[str]:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    violations: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"{path}:{node.lineno}: forbidden numeric literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"{path}:{node.lineno}: forbidden import {alias.name!r}")
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root in FORBIDDEN_IMPORTS:
                violations.append(f"{path}:{node.lineno}: forbidden from-import {node.module!r}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"{path}:{node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                violations.append(f"{path}:{node.lineno}: forbidden method .{node.func.attr}()")
    return violations


def run_audit(root_dir: pathlib.Path | None = None) -> dict:
    root = root_dir or pathlib.Path(__file__).resolve().parent.parent
    checked: list[str] = []
    violations: list[str] = []
    for sub in ("src", "tests"):
        d = root / sub
        if not d.is_dir():
            continue
        for py_file in sorted(d.glob("*.py")):
            checked.append(str(py_file.relative_to(root)))
            violations.extend(audit_file(py_file))
    return {"checked_files": checked, "violations": violations, "passed": len(violations) == 0}


def main() -> int:
    res = run_audit()
    if not res["passed"]:
        for v in res["violations"]:
            print("AST ZERO-FLOAT VIOLATION:", v, file=sys.stderr)
        return 1
    print(f"AST ZERO-FLOAT AUDIT PASSED ({len(res['checked_files'])} files, 0 violations).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
