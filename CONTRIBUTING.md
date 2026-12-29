# Contributing

Issues and pull requests are welcome, in particular shorter proofs, weaker hypotheses and new
rational certificates.

Before opening a pull request, run:

```bash
lake exe cache get
lake build
lake test
lake lint
python3 scripts/check_banned_tokens.py
python3 scripts/check_readme_links.py
python3 -m pytest computational
```

Conventions:

- Follow the Mathlib [style](https://leanprover-community.github.io/contribute/style.html) and
  [naming](https://leanprover-community.github.io/contribute/naming.html) guides.
- Every definition and main result has a docstring, and every file a module docstring.
- No `sorry`, no new axioms and no `native_decide`. CI enforces this.
- State the source of a theorem, and say where the Lean statement differs from it.
- `CertifiedEigenvalues/Mathieu.lean` and `computational/certificate.json` hold the same
  numbers. Change both; the Python tests compare them.
- If line numbers move, run `python3 scripts/check_readme_links.py --fix`.
