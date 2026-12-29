# Validation log

Output of the verification commands run locally on 2026-12-29, before the first commit. Long outputs
are trimmed; `[...]` marks removed lines, and the absolute path of the checkout is removed. All
commands except `lake check` were run in a clean export of the repository, with the Mathlib cache
already downloaded.

## Environment

```console
$ uname -srm; nproc; free -h
Linux 7.3.9-3-pond x86_64
12
[...] Mem total: 14Gi
```

```console
$ lean --version; lake --version; elan --version
Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)
Lake version 5.0.0-src+6be762c (Lean version 4.37.1)
elan 4.5.0 (36ddaff58 2026-11-30)
```

```console
$ python3 --version; octave --version | head -1
Python 3.14.10
GNU Octave (x86_64-conda-linux-gnu) version 11.3.0
```

MATLAB is not installed on this machine, so `verify_numerics.m` was run **only** under GNU Octave
(the conda-forge build). It uses no toolboxes and no Octave-specific syntax, but it has not been
tested in MATLAB.

## Lean

```console
$ lake build
[...]
✔ [6401/6419] Built CertifiedEigenvalues.Defs (2.6s)
✔ [6403/6419] Built CertifiedEigenvalues.Spectral (1.0s)
✔ [6405/6419] Built CertifiedEigenvalues.KatoTemple (1.3s)
✔ [6407/6419] Built CertifiedEigenvalues.Eigenvector (1.3s)
✔ [6409/6419] Built CertifiedEigenvalues.Enclosure (1.2s)
✔ [6411/6419] Built CertifiedEigenvalues.HilbertSpace (1.9s)
✔ [6413/6419] Built CertifiedEigenvalues.Certificate (1.7s)
✔ [6415/6419] Built CertifiedEigenvalues.Mathieu (1.2s)
✔ [6417/6419] Built CertifiedEigenvalues (730ms)
Build completed successfully (6419 jobs).
```

No errors and no warnings.

```console
$ lake test
[...]
CertifiedEigenvalues.EigenCertificate.IsValid.exists_spectrum_eq_range: [Classical.choice, Quot.sound, propext]
CertifiedEigenvalues.exists_spectrum_enclosure: [Classical.choice, Quot.sound, propext]
CertifiedEigenvalues.kato_temple: [Classical.choice, Quot.sound, propext]
CertifiedEigenvalues.kato_temple_of_isSelfAdjoint: [Classical.choice, Quot.sound, propext]
CertifiedEigenvalues.mathieuCertificate_isValid: [Classical.choice, Quot.sound, propext]
CertifiedEigenvalues.mathieuMatrix_spectrum: [Classical.choice, Quot.sound, propext]
[...]
info: AxiomAudit.lean:21:0: audited 113 declarations (45 named theorems)
```

`AxiomAudit.lean` lists all 45 named theorems; each depends on a subset of the three standard
axioms.

```console
$ lake lint
-- Linting passed for CertifiedEigenvalues.
```

```console
$ lake env lean upstream/MathlibCandidates.lean && echo ok
ok
```

### Kernel replay

```console
$ time lake check --paranoid; echo exit=$?
Resolving dependencies
Building and exporting
Uses axioms: propext, Classical.choice, Quot.sound
Running Lean paranoid kernel on solution
Lean paranoid kernel accepts the solution
Running lean4lean kernel on solution
checked 402069 declarations
lean4lean kernel accepts the solution
Running nanoda kernel on solution
Skipped exported but unpermitted axioms ["sorryAx"]
nanoda kernel accepts the solution
Running con-leche kernel on solution
con-leche: accepted 402072 declarations (--verified)
con-leche kernel accepts the solution
Running con-ron kernel on solution
con-ron: accepted 402072 declarations (--verified)
con-ron kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution

real	37m8.708s
user	1m16.706s
sys	0m12.365s
exit=0
```

Six kernels ran: Lean's paranoid kernel, `lean4lean`, `nanoda`, `con-leche`, `con-ron` and Lean's
default kernel, after an axiom check of the export. They replay the library together with the part of
Mathlib it uses. `sorryAx` is declared in Lean's core library, so it occurs in the export, but the
`Uses axioms` line shows that nothing depends on it. The machine was running other jobs at the same
time, so the time is an upper estimate.

Per-declaration timing lines of `lean4lean` and statistics lines of `con-leche` are removed.

### Axiom audit with the tool used by `lean-action`

[axiom-audit](https://github.com/leanprover-community/axiom-audit) v0.1.2, built with the pinned toolchain:

```console
$ lake env axiom-audit --allow propext,Classical.choice,Quot.sound
axiom-audit: audited 113 declaration(s) under 'CertifiedEigenvalues'; all within the allowlist [propext, Classical.choice, Quot.sound].
```

### Negative tests

To confirm that the checks are effective, two bad theorems, `bad₁` proved by `sorry` and `bad₂` by
`native_decide`, were added to a scratch copy. `lake test`, `axiom-audit` and
`scripts/check_banned_tokens.py` each failed and named both.

## Source checks

```console
$ python3 scripts/check_banned_tokens.py
11 files scanned, 0 banned tokens
```

```console
$ python3 scripts/check_readme_links.py
19 links, 0 stale
```

```console
$ actionlint && echo ok
ok
```

actionlint 1.7.12. The workflows have not yet run on GitHub.

## Numerics

```console
$ python3 computational/verify_numerics.py
[PASS] certificate_valid: 8/8 conditions hold
[PASS] lean_and_json_agree: Mathieu.lean and certificate.json contain the same rationals
[PASS] perturbed_certificates_rejected: 4/4 perturbed certificates rejected
[PASS] characteristic_polynomial: 4 sign changes, degree 4
[PASS] high_precision_eigenvalues: 4 eigenvalues inside, widest interval 7.0e-11
[PASS] mathieu_characteristic_value: scipy b_2(1) = 3.917024772998, upper bound - b_2(1) = 4.2e-11
[PASS] random_bounds: 500 matrices, largest error/bound: eigenvalue 1.000, eigenvector 1.000
[PASS] temple_sharp: 9/9 exact equalities
[PASS] quadratic_convergence: observed order 1.998
[PASS] multiple_eigenvalue_needs_eigenspace: residual 0, sin(x, u) = 1, sin(x, eigenspace) = 0
10 passed, 0 failed
```

```console
$ python3 -m pytest computational
[...]
11 passed in 0.70s
```

```console
$ octave --no-gui computational/verify_numerics.m
[PASS] residual_le: largest relative residual 2.93e-05
[PASS] gap_le: smallest gap 12.1
[PASS] kato_temple_intervals: largest certified error 3.07e-11
[PASS] eig_in_enclosure: widest enclosure 7.0e-11
[PASS] kato_temple_test_matrices: 200 matrices
[PASS] quadratic_convergence: observed order 1.998
6 passed, 0 failed
```

In a scratch copy, the first entry of `radius` in `certificate.json` was reduced from `139/10^7` to
`13/10^7`, which makes the certificate false.
Both scripts then exit with status 1 and print, among other lines,

```
[FAIL] certificate_valid: 7/8 conditions hold
[FAIL] residual_le: largest relative residual 2.93e-05
```

## API documentation

`lake build doc-gen4` succeeds in `docbuild/`, and the generator was run on the modules of this
library, producing their pages and the bibliography. The complete `lake build
CertifiedEigenvalues:docs`, which also documents the imported part of Mathlib, was **not** run
locally.
