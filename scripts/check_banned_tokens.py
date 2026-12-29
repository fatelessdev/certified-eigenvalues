#!/usr/bin/env python3
"""Fail if a Lean source contains a construct that weakens kernel checking.

Comments, docstrings and string literals are removed first, so prose may mention these words. This
is a quick textual check; the axiom audit and `lake check` are the authoritative ones."""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BANNED = ("sorry", "admit", "axiom", "native_decide", "ofReduceBool", "ofReduceNat", "trustCompiler",
          "unsafe", "partial", "implemented_by", "extern", "skipKernelTC")
TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|--[^\n]*|/-|-/')


def strip_comments(src):
    """Remove line comments, nested block comments and string literals, keeping newlines."""
    out, depth, pos = [], 0, 0
    while match := TOKEN.search(src, pos):
        text, end = match.group(), match.end()
        if depth == 0:
            out.append(src[pos:match.start()])
            out.append("\n" * text.count("\n"))
            depth = int(text == "/-")
        else:
            if text == "/-":
                depth += 1
            elif text == "-/":
                depth -= 1
            else:
                end = match.start() + 1  # inside a block comment only `/-` and `-/` matter
            out.append("\n" * src.count("\n", pos, end))
        pos = end
    if depth == 0:
        out.append(src[pos:])
    return "".join(out)


def main():
    files = sorted([ROOT / "CertifiedEigenvalues.lean", ROOT / "AxiomAudit.lean",
                    *(ROOT / "upstream").rglob("*.lean"),
                    *(ROOT / "CertifiedEigenvalues").rglob("*.lean")])
    pattern = re.compile(r"(?<![\w.])(?:\w+\.)*(" + "|".join(BANNED) + r")(?!\w)")
    hits = 0
    for path in files:
        for number, line in enumerate(strip_comments(path.read_text()).splitlines(), 1):
            for match in pattern.finditer(line):
                hits += 1
                print(f"{path.relative_to(ROOT)}:{number}: {match.group(1)}")
    print(f"{len(files)} files scanned, {hits} banned tokens")
    return 1 if hits else 0


if __name__ == "__main__":
    sys.exit(main())
