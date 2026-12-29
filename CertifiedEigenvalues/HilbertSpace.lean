/-
Copyright (c) 2026 Aditya Kumar Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aditya Kumar Singh
-/
module

public import CertifiedEigenvalues.KatoTemple
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# The Kato–Temple theorem for bounded self-adjoint operators

The finite-dimensional proof expands `x` in an eigenbasis. For a bounded self-adjoint operator `A`
on a complex Hilbert space there may be no eigenvectors at all; here positivity of
`(A - α)(A - β)` comes from the continuous functional calculus, and eigenvalues are replaced by the
spectrum. Both versions share the algebraic core in `CertifiedEigenvalues.KatoTemple`.

## Main results

* `temple_inequality_of_isSelfAdjoint`: Temple's inequality when `(α, β)` misses the spectrum.
* `kato_temple_of_isSelfAdjoint`: the Kato–Temple bounds around an isolated spectral point.

## References

* [T. Kato, *On the Upper and Lower Bounds of Eigenvalues*, 1949][kato1949], which treats
  self-adjoint operators on a Hilbert space.
-/

@[expose] public section

open RCLike Set

namespace CertifiedEigenvalues

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →L[ℂ] H}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- If the spectrum of `A` misses `(α, β)`, then `(A - α)(A - β)` is a positive operator. -/
theorem isPositive_sub_mul_sub (hA : IsSelfAdjoint A) {α β : ℝ} (hαβ : α ≤ β)
    (hgap : ∀ ν ∈ spectrum ℝ A, ν ∉ Ioo α β) :
    ((A - algebraMap ℝ (H →L[ℂ] H) α) * (A - algebraMap ℝ (H →L[ℂ] H) β)).IsPositive := by
  have hcfc : cfc (fun t : ℝ ↦ (t - α) * (t - β)) A =
      (A - algebraMap ℝ (H →L[ℂ] H) α) * (A - algebraMap ℝ (H →L[ℂ] H) β) := by
    rw [cfc_mul (fun t : ℝ ↦ t - α) (fun t : ℝ ↦ t - β) A, cfc_sub (fun t : ℝ ↦ t) (fun _ ↦ α) A,
      cfc_sub (fun t : ℝ ↦ t) (fun _ ↦ β) A, cfc_id' ℝ A, cfc_const α A, cfc_const β A]
  rw [← ContinuousLinearMap.nonneg_iff_isPositive, ← hcfc]
  refine cfc_nonneg fun t ht ↦ ?_
  rcases le_or_gt t α with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have h' : β ≤ t := not_lt.mp fun h' ↦ hgap t ht ⟨h, h'⟩
    exact mul_nonneg (by linarith) (by linarith)

/-- **Temple's inequality** for a bounded self-adjoint operator whose spectrum misses `(α, β)`. -/
theorem temple_inequality_of_isSelfAdjoint (hA : IsSelfAdjoint A) {α β : ℝ} (hαβ : α ≤ β)
    (hgap : ∀ ν ∈ spectrum ℝ A, ν ∉ Ioo α β) (x : H) :
    (β - A.rayleighQuotient x) * (A.rayleighQuotient x - α) * ‖x‖ ^ 2 ≤
      ‖A x - (A.rayleighQuotient x : ℂ) • x‖ ^ 2 := by
  refine temple_of_re_inner_nonneg (T := (A : H →ₗ[ℂ] H)) ?_
  have hsa : IsSelfAdjoint (A - algebraMap ℝ (H →L[ℂ] H) α) :=
    hA.sub (IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all α))
  have hpos := (isPositive_sub_mul_sub hA hαβ hgap).re_inner_nonneg_right x
  have happ : ∀ γ : ℝ, (A - algebraMap ℝ (H →L[ℂ] H) γ) x = residual (A : H →ₗ[ℂ] H) γ x :=
    fun γ ↦ by simp [residual, Algebra.algebraMap_eq_smul_one]
  rwa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ← hsa.isSymmetric.apply_clm,
    happ, happ] at hpos

/-- **Kato–Temple theorem** for a bounded self-adjoint operator on a complex Hilbert space. If
`(a, b)` contains the Rayleigh quotient `ρ` of `x` and no point of the spectrum other than `lam`,
then `ρ - lam` is controlled on both sides by the squared relative residual. -/
theorem kato_temple_of_isSelfAdjoint (hA : IsSelfAdjoint A) {a b lam : ℝ} {x : H} (hx : x ≠ 0)
    (hρ : A.rayleighQuotient x ∈ Ioo a b) (hlam : lam ∈ Ioo a b)
    (huniq : ∀ ν ∈ spectrum ℝ A, ν ∈ Ioo a b → ν = lam) :
    -((‖A x - (A.rayleighQuotient x : ℂ) • x‖ / ‖x‖) ^ 2 / (A.rayleighQuotient x - a)) ≤
        A.rayleighQuotient x - lam ∧
      A.rayleighQuotient x - lam ≤
        (‖A x - (A.rayleighQuotient x : ℂ) • x‖ / ‖x‖) ^ 2 / (b - A.rayleighQuotient x) := by
  refine kato_temple_of_temple (S := spectrum ℝ A) (fun α β hαβ hgap ↦ ?_) hρ hlam huniq
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact temple_inequality_of_isSelfAdjoint hA hαβ hgap x

end CertifiedEigenvalues
