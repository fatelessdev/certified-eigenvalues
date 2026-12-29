/-
Copyright (c) 2026 Aditya Kumar Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aditya Kumar Singh
-/
module

public import CertifiedEigenvalues.Certificate
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Worked example: a truncated Mathieu eigenvalue problem

Expanding a `π`-periodic odd solution of Mathieu's equation `w'' + (a - 2 q cos 2z) w = 0` in the
functions `sin 2z, sin 4z, …` turns it into an eigenvalue problem for the infinite tridiagonal
matrix with diagonal `4, 16, 36, 64, …` and off-diagonal entries `q` (DLMF, Equation 28.4.8). Here
we take `q = 1` and the leading `4 × 4` block.

The approximate eigenvectors below are floating-point eigenvectors scaled and rounded to integers
of at most seven digits. Their relative residuals are about `10⁻⁵`; the certified enclosures have
width below `10⁻¹⁰`, showing the quadratic gain of the Kato–Temple theorem.

The theorem is about the `4 × 4` matrix. That its smallest eigenvalue is close to the characteristic
value `b₂(1)` of Mathieu's equation is observed numerically in `computational/`, not proved here.

## Main results

* `mathieuCertificate_isValid`: the certificate passes the exact rational check.
* `mathieuMatrix_spectrum`: enclosures of all four eigenvalues.

## References

* [NIST Digital Library of Mathematical Functions][dlmf], Section 28.4.
-/

@[expose] public section

namespace CertifiedEigenvalues

/-- The leading `4 × 4` block of the matrix of DLMF 28.4.8 with `q = 1`. -/
def mathieuMatrix : Matrix (Fin 4) (Fin 4) ℚ :=
  !![4, 1, 0, 0;
     1, 16, 1, 0;
     0, 1, 36, 1;
     0, 0, 1, 64]

/-- Certificate for `mathieuMatrix`. The same numbers are stored in
`computational/certificate.json`; a Python test checks that the two copies agree. -/
def mathieuCertificate : EigenCertificate (Fin 4) where
  vec := ![![1000000, -82975, 2588, -43],
    ![83105, 1000000, -50135, 1045],
    ![1563, 50042, 1000000, -35733],
    ![12, 743, 35695, 1000000]]
  radius := ![139 / 10 ^ 7, 97 / 10 ^ 7, 149 / 10 ^ 7, 293 / 10 ^ 7]
  gap := ![121 / 10, 121 / 10, 199 / 10, 28]
  lower := ![391702477300 / 10 ^ 11, 1603297009429 / 10 ^ 11, 3601430980405 / 10 ^ 11,
    6403569532857 / 10 ^ 11]
  upper := ![391702477304 / 10 ^ 11, 1603297009431 / 10 ^ 11, 3601430980408 / 10 ^ 11,
    6403569532864 / 10 ^ 11]

/-- The certificate is valid. The check is exact rational arithmetic evaluated by the kernel;
`decide +kernel` adds no axiom, unlike `native_decide`. -/
theorem mathieuCertificate_isValid : mathieuCertificate.IsValid mathieuMatrix := by
  decide +kernel

/-- **Certified spectrum of the truncated Mathieu matrix.** It has exactly four eigenvalues, in the
stated intervals. -/
theorem mathieuMatrix_spectrum :
    ∃ l₀ l₁ l₂ l₃ : ℝ,
      spectrum ℝ (mathieuMatrix.map ((↑) : ℚ → ℝ)) = {l₀, l₁, l₂, l₃} ∧
      l₀ ∈ Set.Icc 3.91702477300 3.91702477304 ∧
      l₁ ∈ Set.Icc 16.03297009429 16.03297009431 ∧
      l₂ ∈ Set.Icc 36.01430980405 36.01430980408 ∧
      l₃ ∈ Set.Icc 64.03569532857 64.03569532864 := by
  obtain ⟨lam, -, hspec, hmem⟩ := mathieuCertificate_isValid.exists_spectrum_eq_range
  refine ⟨lam 0, lam 1, lam 2, lam 3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hspec]
    ext ν
    simp [Fin.exists_fin_succ, eq_comm]
  · have h := hmem 0
    norm_num [mathieuCertificate] at h ⊢
    exact h
  · have h := hmem 1
    norm_num [mathieuCertificate] at h ⊢
    exact h
  · have h := hmem 2
    norm_num [mathieuCertificate] at h ⊢
    exact h
  · have h := hmem 3
    norm_num [mathieuCertificate] at h ⊢
    exact h

end CertifiedEigenvalues
