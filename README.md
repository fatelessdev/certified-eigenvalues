# Certified eigenvalue enclosures in Lean 4

[![CI](../../actions/workflows/ci.yml/badge.svg)](../../actions/workflows/ci.yml)

A Lean 4 / Mathlib library that turns *approximate* eigenvectors into *proved* bounds on the exact
eigenvalues of a symmetric operator or matrix.

A numerical eigenvalue solver returns numbers without a guarantee. Here its output is treated as an
untrusted hint: the approximate eigenvectors are rounded to rationals, Lean checks finitely many
rational inequalities, and a theorem converts these into intervals that provably contain the whole
spectrum. The intervals have width quadratic in the residual, so vectors accurate to about 5 digits
certify eigenvalues to about 10 digits.

## Main results

Throughout, $T$ is a symmetric operator on a finite-dimensional real or complex inner product space,
$\rho(x) = \langle Tx, x\rangle / \lVert x\rVert^2$ is the Rayleigh quotient, and
$r(x) = Tx - \rho(x) x$ is the residual.

**Enclosure of the whole spectrum**
([`exists_spectrum_enclosure`](CertifiedEigenvalues/Enclosure.lean#L95)).
Let $n = \dim E$ and let $x_1, \dots, x_n$ be nonzero vectors with
$\lVert r(x_i)\rVert \le \varepsilon_i \lVert x_i\rVert$. Suppose there are numbers
$\delta_i > \varepsilon_i$ with $\delta_i + \varepsilon_j \le |\rho(x_i) - \rho(x_j)|$ for all
$i \ne j$. Then $T$ has exactly $n$ distinct eigenvalues $\lambda_1, \dots, \lambda_n$, all simple,
and

```math
|\rho(x_i) - \lambda_i| \le \frac{\varepsilon_i^2}{\delta_i},
\qquad
\lVert x_i - P_i x_i\rVert \le \frac{\varepsilon_i}{\delta_i}\,\lVert x_i\rVert ,
```

where $P_i$ is the orthogonal projection onto the $\lambda_i$-eigenspace. The hypotheses mention
only the data $T, x_i, \varepsilon_i, \delta_i$, not the unknown spectrum. Saad
([p. 64](#references)) describes this way of bounding the gaps informally, with the caveat that
no eigenvalue may have been missed; the counting argument in the proof removes the caveat.

**Kato–Temple theorem** ([`kato_temple`](CertifiedEigenvalues/KatoTemple.lean#L95)).
If $\rho = \rho(x) \in (a, b)$ and $\lambda \in (a, b)$ is the only eigenvalue in $(a, b)$, then

```math
-\frac{1}{\rho - a}\,\frac{\lVert r\rVert^2}{\lVert x\rVert^2}
\;\le\; \rho - \lambda \;\le\;
\frac{1}{b - \rho}\,\frac{\lVert r\rVert^2}{\lVert x\rVert^2}.
```

A second version ([`kato_temple_of_isSelfAdjoint`](CertifiedEigenvalues/HilbertSpace.lean#L75)) holds
for bounded self-adjoint operators on a complex Hilbert space, with the spectrum in place of the set
of eigenvalues.

**A concrete certificate** ([`mathieuMatrix_spectrum`](CertifiedEigenvalues/Mathieu.lean#L69)).
For the leading $4\times4$ block of the matrix of Mathieu's equation with $q = 1$
([DLMF 28.4.8](https://dlmf.nist.gov/28.4)), Lean proves

```math
\sigma\begin{pmatrix}4&1&&\\1&16&1&\\&1&36&1\\&&1&64\end{pmatrix}
= \{\lambda_0,\lambda_1,\lambda_2,\lambda_3\},
\qquad
\begin{aligned}
\lambda_0 &\in [3.91702477300,\; 3.91702477304]\\
\lambda_1 &\in [16.03297009429,\; 16.03297009431]\\
\lambda_2 &\in [36.01430980405,\; 36.01430980408]\\
\lambda_3 &\in [64.03569532857,\; 64.03569532864]
\end{aligned}
```

from integer vectors of at most seven digits.

## Quickstart

Requires [elan](https://github.com/leanprover/elan); the toolchain (`v4.37.1`) and Mathlib
(`v4.37.1`) are pinned.

```bash
lake exe cache get && lake build   # build the library
lake test                          # axiom audit of every declaration
lake lint                          # Batteries environment linters
lake check --paranoid              # replay through all bundled kernels (Linux, needs bubblewrap)
```

```bash
python3 -m pip install -r computational/requirements.txt
python3 computational/verify_numerics.py
python3 -m pytest computational
octave --no-gui computational/verify_numerics.m
```

`lake check --paranoid` took 37 minutes on a 12-thread laptop with 14 GB of memory. Logs of a
complete local run are in [VALIDATION.md](VALIDATION.md).

To certify another symmetric matrix with simple, well-separated eigenvalues, call
`propose_certificate` in [`verify_numerics.py`](computational/verify_numerics.py), copy the
rationals into an `EigenCertificate`, prove `IsValid` by `decide +kernel`, and apply
`IsValid.exists_spectrum_eq_range`. [`Mathieu.lean`](CertifiedEigenvalues/Mathieu.lean) is a
template.

## Theorem index

All declarations are in the namespace `CertifiedEigenvalues`. Every theorem listed depends on exactly
`propext`, `Classical.choice` and `Quot.sound`, the three standard axioms ("std" below).

| Result | Statement | Lean declaration | File | Axioms |
|---|---|---|---|---|
| Shifted-residual identity | $\mathrm{Re}\langle (T-\alpha)x,(T-\beta)x\rangle = \lVert r\rVert^2 + (\rho-\alpha)(\rho-\beta)\lVert x\rVert^2$ | [`re_inner_residual_residual`](CertifiedEigenvalues/Defs.lean#L79) | `Defs` | std |
| Optimality of $\rho$ | $\lVert Tx-\rho x\rVert \le \lVert Tx-\mu x\rVert$ for real $\mu$ | [`norm_residual_rayleigh_le`](CertifiedEigenvalues/Defs.lean#L98) | `Defs` | std |
| Residual bound (Krylov–Weinstein) | $\exists\lambda: \lvert\lambda-\mu\rvert \lVert x\rVert \le \lVert Tx-\mu x\rVert$ | [`exists_hasEigenvalue_abs_sub_mul_norm_le`](CertifiedEigenvalues/Spectral.lean#L86) | `Spectral` | std |
| Temple's inequality | no eigenvalue in $(\alpha,\beta)$ $\Rightarrow (\beta-\rho)(\rho-\alpha)\lVert x\rVert^2\le\lVert r\rVert^2$ | [`temple_inequality`](CertifiedEigenvalues/KatoTemple.lean#L80) | `KatoTemple` | std |
| Sharpness | equality on the span of an $\alpha$- and a $\beta$-eigenvector | [`temple_inequality_sharp`](CertifiedEigenvalues/KatoTemple.lean#L131) | `KatoTemple` | std |
| Kato–Temple | two-sided bound above | [`kato_temple`](CertifiedEigenvalues/KatoTemple.lean#L95) | `KatoTemple` | std |
| Kato–Temple, gap form | $\lvert\rho-\lambda\rvert\le \lVert r\rVert^2/(\delta\lVert x\rVert^2)$ | [`abs_rayleigh_sub_le_of_gap`](CertifiedEigenvalues/KatoTemple.lean#L116) | `KatoTemple` | std |
| Kato–Temple, Hilbert space | the same with $\sigma(A)$, $A=A^*$ bounded | [`kato_temple_of_isSelfAdjoint`](CertifiedEigenvalues/HilbertSpace.lean#L75) | `HilbertSpace` | std |
| Eigenvector bound | $\delta \lVert x-Px\rVert\le\lVert Tx-\mu x\rVert$ | [`mul_norm_sub_starProjection_le`](CertifiedEigenvalues/Eigenvector.lean#L65) | `Eigenvector` | std |
| Counting step | $n$ disjoint residual intervals contain one simple eigenvalue each | [`exists_eigenvalue_enumeration`](CertifiedEigenvalues/Enclosure.lean#L45) | `Enclosure` | std |
| **Spectrum enclosure** | main theorem above | [`exists_spectrum_enclosure`](CertifiedEigenvalues/Enclosure.lean#L95) | `Enclosure` | std |
| **Certificate soundness** | valid rational certificate $\Rightarrow$ enclosure of $\sigma(A)$ | [`EigenCertificate.IsValid.exists_spectrum_eq_range`](CertifiedEigenvalues/Certificate.lean#L136) | `Certificate` | std |
| Mathieu matrix | four intervals above | [`mathieuMatrix_spectrum`](CertifiedEigenvalues/Mathieu.lean#L69) | `Mathieu` | std |

## Mathlib overlap and upstreaming notes

**Already in Mathlib v4.37.1 and used here.** The spectral theorem for symmetric operators
(`LinearMap.IsSymmetric.eigenvectorBasis`, `eigenvalues`), Parseval's identity for orthonormal bases,
orthogonal projections, the continuous functional calculus, and `ContinuousLinearMap.rayleighQuotient`
with its extremal properties. Gershgorin's theorem (`eigenvalue_mem_ball`) is there too, but its
bounds are linear in the off-diagonal entries and it does not use approximate eigenvectors.

**Not found in Mathlib v4.37.1.** A text search of the source for the names Kato, Temple, Krylov,
Weinstein, Davis, Kahan and Weyl's inequality, and for residual bounds on eigenvalues, found no
version of the theorems in the index.

**Other Lean work.** [TauCeti](https://github.com/TauCetiProject/TauCeti), a library downstream of
Mathlib, contains the shifted-residual identity, Temple's inequality and the finite-dimensional
Kato–Temple theorem
([`KatoTemple.lean`](https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Analysis/InnerProductSpace/Spectral/KatoTemple.lean),
December 2026), based on the same pages of Saad, and a general theory of $\sin\Theta$ bounds. The
proofs here were written independently, but these results are **not** claimed as first
formalisations. In the parts of TauCeti inspected in December 2026 we did not find the spectrum
enclosure theorem, the rational certificate checker, or the Hilbert-space version of Kato–Temple.

The mathematics is classical. What this repository adds is the combination: a proof that $n$
separated approximate eigenpairs determine the whole spectrum, a decidable certificate format with a
soundness theorem, and a worked instance checked by the kernel.

**Candidates for Mathlib**, restated for `ContinuousLinearMap.rayleighQuotient` or
`LinearMap.IsSymmetric`. Versions depending only on Mathlib are in
[`upstream/MathlibCandidates.lean`](upstream/MathlibCandidates.lean), which CI compiles.

1. [`norm_residual_rayleigh_le`](CertifiedEigenvalues/Defs.lean#L98): the Rayleigh quotient minimises
   $\mu \mapsto \lVert Tx-\mu x\rVert$. Purely algebraic; fits
   `Mathlib/Analysis/InnerProductSpace/Rayleigh.lean`.
2. [`exists_hasEigenvalue_abs_sub_mul_norm_le`](CertifiedEigenvalues/Spectral.lean#L86): the residual
   bound for symmetric operators; fits `Mathlib/Analysis/InnerProductSpace/Spectrum.lean`.

## What Lean checks vs. modeling choices

| Source | Lean | Difference |
|---|---|---|
| Hermitian matrix $A \in \mathbb C^{n\times n}$ | symmetric `T : E →ₗ[𝕜] E`, `𝕜 = ℝ` or `ℂ` | coordinate-free; matrices enter through `Matrix.toEuclideanLin` |
| unit vector $\tilde u$ | any `x ≠ 0` | residuals are divided by `‖x‖`; `kato_temple_of_norm_eq_one` is the textbook form |
| $\tilde\lambda = (A\tilde u,\tilde u)$ | `rayleigh T x`, with real part | the inner product is real for symmetric `T`; the value at `x = 0` is `0` by convention |
| "one and only one eigenvalue $\lambda$ in $(a,b)$" | `lam ∈ Ioo a b`, and every eigenvalue in `Ioo a b` equals `lam` | slightly weaker: that `lam` is an eigenvalue is not needed |
| $\sin\theta(\tilde u, u)$ in Saad, Thm 3.9 | `‖x - P x‖`, with `P` the projection onto the eigenspace | the angle to one chosen eigenvector is only controlled when $\lambda$ is simple |
| `σ(A)` in the certificate | `spectrum ℝ` of the rational matrix cast to `ℝ` | exact real eigenvalues, not floating-point ones |

- **Real numbers, not floating point.** The theorems concern exact real and complex arithmetic, and
  nothing is asserted about IEEE-754 computations. Certificates avoid rounding by using exact
  rationals. The Python and MATLAB-compatible scripts are not part of the proof.
- **Strict and weak inequalities.** Eigenvalue-free intervals are open, as in Saad. The enclosure
  theorem needs `ε i < δ i` strictly, which keeps the residual intervals disjoint.
- **Simple eigenvalues only.** The certificate cannot succeed for a matrix with a repeated
  eigenvalue, since the residual intervals would overlap. Clusters need block methods, which are not
  formalised here.
- **The Mathieu example** is a theorem about a $4\times4$ matrix. That $\lambda_0$ agrees with the
  Mathieu characteristic value $b_2(1)$ to about $2\cdot10^{-11}$ is a numerical observation; no
  truncation error bound is proved.
- **Kernel evaluation.** `mathieuCertificate_isValid` is proved by `decide +kernel`: the kernel
  evaluates the rational arithmetic itself. This adds no axiom, unlike `native_decide`.

## Repository layout

```
CertifiedEigenvalues/    Lean library
  Defs.lean              residual, Rayleigh quotient, algebraic identities
  Spectral.lean          expansions in an eigenbasis, residual bound
  KatoTemple.lean        Temple's inequality, Kato–Temple, sharpness
  HilbertSpace.lean      bounded self-adjoint operators
  Eigenvector.lean       eigenvector error bound
  Enclosure.lean         enclosure of the whole spectrum
  Certificate.lean       decidable rational certificates and their soundness
  Mathieu.lean           worked 4 × 4 example
AxiomAudit.lean          axiom check for every declaration (`lake test`)
computational/           Python and MATLAB-compatible checks, certificate data
upstream/                two lemmas restated for Mathlib
scripts/                 source and README checks used by CI
docbuild/                doc-gen4 project for the API documentation
```

To build the API documentation locally (slow, as it includes the imported part of Mathlib):

```bash
cd docbuild && lake build CertifiedEigenvalues:docs
```

## References

- Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd ed., SIAM, 2011.
  [doi:10.1137/1.9781611970739](https://doi.org/10.1137/1.9781611970739),
  [author's PDF](https://www-users.cse.umn.edu/~saad/eig_book_2ndEd.pdf). Section 3.2.2, pp. 61–64:
  Corollary 3.3, Lemma 3.2, Theorem 3.8, Corollary 3.4, Theorem 3.9.
- T. Kato, *On the Upper and Lower Bounds of Eigenvalues*, J. Phys. Soc. Japan 4 (1949), 334–339.
  [doi:10.1143/JPSJ.4.334](https://doi.org/10.1143/JPSJ.4.334)
- G. Temple, *The theory of Rayleigh's principle as applied to continuous systems*, Proc. R. Soc.
  Lond. A 119 (1928), 276–293.
  [doi:10.1098/rspa.1928.0098](https://doi.org/10.1098/rspa.1928.0098)
- *NIST Digital Library of Mathematical Functions*, [Section 28.4](https://dlmf.nist.gov/28.4).

The theorem numbers in Saad were checked against the author's PDF. The papers of Kato and Temple are
cited for attribution, following Saad; the proofs here follow Saad.

## License

[Apache License 2.0](LICENSE). Copyright 2026 Aditya Kumar Singh (from.fateless@gmail.com).
