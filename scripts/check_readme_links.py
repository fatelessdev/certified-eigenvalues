#!/usr/bin/env python3
"""Check that links of the form [`name`](path.lean#L12) in README.md point at that declaration.

With --fix, rewrite the line numbers."""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
README = ROOT / "README.md"
LINK = re.compile(r"\[`([\w.]+)`\]\(([\w/.]+\.lean)#L(\d+)\)")


def declaration_line(path, name):
    keyword = r"(?:theorem|lemma|def|structure|abbrev)"
    pattern = re.compile(rf"(?:noncomputable )?{keyword} {re.escape(name)}(?![\w.])")
    lines = (ROOT / path).read_text().splitlines()
    found = [n for n, line in enumerate(lines, 1) if pattern.match(line)]
    if len(found) != 1:
        raise SystemExit(f"{name}: expected one declaration in {path}, found {len(found)}")
    return found[0]


def main(fix):
    text = README.read_text()
    links = LINK.findall(text)
    stale = sum(int(line) != declaration_line(path, name) for name, path, line in links)
    if fix:
        README.write_text(LINK.sub(
            lambda m: f"[`{m[1]}`]({m[2]}#L{declaration_line(m[2], m[1])})", text))
        print(f"{len(links)} links, {stale} updated")
        return 0
    print(f"{len(links)} links, {stale} stale")
    return 1 if stale or not links else 0


if __name__ == "__main__":
    sys.exit(main("--fix" in sys.argv[1:]))
