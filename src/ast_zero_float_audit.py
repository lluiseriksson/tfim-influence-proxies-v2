"""AST-based strict zero-float auditor for exact verification modules and tests.

Rejects any floating-point literal, scientific-notation float, float() builtin call,
or floating-point numerical library import (numpy, scipy, math, mpmath, torch, jax)
inside `src/` and `tests/`.
"""
from __future__ import annotations

import ast
import pathlib
import sys

FORBIDDEN_MODULES = frozenset({"numpy", "scipy", "math", "cmath", "mpmath", "torch", "jax"})
FORBIDDEN_CALLS = frozenset({"float", "complex"})


def audit_file(path: pathlib.Path) -> list[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"{path}:{node.lineno}: forbidden float/complex literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_MODULES:
                    violations.append(f"{path}:{node.lineno}: forbidden import '{alias.name}'")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_MODULES:
                    violations.append(f"{path}:{node.lineno}: forbidden import-from '{node.module}'")
        elif isinstance(node, ast.Call):
            func = node.func
            if isinstance(func, ast.Name) and func.id in FORBIDDEN_CALLS:
                violations.append(f"{path}:{node.lineno}: forbidden call '{func.id}()'")
            elif isinstance(func, ast.Attribute) and func.attr in {"evalf", "n"}:
                violations.append(f"{path}:{node.lineno}: forbidden numerical evaluation '.{func.attr}()'")
    return violations


def audit_tree(repo_root: pathlib.Path) -> list[str]:
    targets: list[pathlib.Path] = []
    for sub in ("src", "tests"):
        d = repo_root / sub
        if d.exists():
            targets.extend(sorted(d.rglob("*.py")))
    all_violations: list[str] = []
    for f in targets:
        all_violations.extend(audit_file(f))
    return all_violations


def main() -> int:
    repo_root = pathlib.Path(__file__).resolve().parent.parent
    violations = audit_tree(repo_root)
    if violations:
        for v in violations:
            print(f"FAIL: {v}", file=sys.stderr)
        return 1
    checked = [
        str(p.relative_to(repo_root))
        for sub in ("src", "tests")
        if (repo_root / sub).exists()
        for p in sorted((repo_root / sub).rglob("*.py"))
    ]
    print(f"AST ZERO-FLOAT AUDIT PASS ({len(checked)} files clean: {', '.join(checked)})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
