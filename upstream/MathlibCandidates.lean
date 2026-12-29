/-
Copyright (c) 2026 Aditya Kumar Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aditya Kumar Singh
-/
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Two lemmas in Mathlib form

Versions of `norm_residual_rayleigh_le` and `exists_hasEigenvalue_abs_sub_mul_norm_le` that use only
Mathlib definitions, as a starting point for pull requests. This file is not part of the library;
CI compiles it with `lake env lean upstream/MathlibCandidates.lean`.

* `ContinuousLinearMap.norm_sub_rayleighQuotient_smul_le` would belong in
  `Mathlib/Analysis/InnerProductSpace/Rayleigh.lean`.
* `LinearMap.IsSymmetric.exists_hasEigenvalue_abs_sub_mul_norm_le` would belong in
  `Mathlib/Analysis/InnerProductSpace/Spectrum.lean`.
-/

open RCLike Module.End
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The Rayleigh quotient minimises the residual `‖T x - μ • x‖` over real `μ`. -/
theorem ContinuousLinearMap.norm_sub_rayleighQuotient_smul_le (T : E →L[𝕜] E) (x : E) (μ : ℝ) :
    ‖T x - (T.rayleighQuotient x : 𝕜) • x‖ ≤ ‖T x - (μ : 𝕜) • x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hρ : re (inner 𝕜 (T x) x) = T.rayleighQuotient x * ‖x‖ ^ 2 :=
    (div_mul_cancel₀ _ (by positivity)).symm
  have key : ∀ ν : ℝ, ‖T x - (ν : 𝕜) • x‖ ^ 2 =
      ‖T x‖ ^ 2 - 2 * ν * (T.rayleighQuotient x * ‖x‖ ^ 2) + ν ^ 2 * ‖x‖ ^ 2 := fun ν ↦ by
    rw [@norm_sub_sq 𝕜, inner_smul_right, re_ofReal_mul, hρ, norm_smul, norm_ofReal, mul_pow, sq_abs]
    ring
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [key, key]
  nlinarith [mul_nonneg (sq_nonneg (T.rayleighQuotient x - μ)) (sq_nonneg ‖x‖)]

/-- Some eigenvalue lies within the relative residual of `μ`. -/
theorem LinearMap.IsSymmetric.exists_hasEigenvalue_abs_sub_mul_norm_le [FiniteDimensional 𝕜 E]
    {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (μ : ℝ) {x : E} (hx : x ≠ 0) :
    ∃ ν : ℝ, HasEigenvalue T (ν : 𝕜) ∧ |ν - μ| * ‖x‖ ≤ ‖T x - (μ : 𝕜) • x‖ := by
  set b := hT.eigenvectorBasis rfl
  have hc : ∀ i, inner 𝕜 (b i) (T x - (μ : 𝕜) • x) =
      ((hT.eigenvalues rfl i - μ : ℝ) : 𝕜) * inner 𝕜 (b i) x := fun i ↦ by
    rw [inner_sub_right, ← hT, hT.apply_eigenvectorBasis, inner_smul_left, inner_smul_right,
      conj_ofReal, ofReal_sub, sub_mul]
  have : Nontrivial E := ⟨x, 0, hx⟩
  have : Nonempty (Fin (Module.finrank 𝕜 E)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  obtain ⟨i, hi⟩ := Finite.exists_min fun i ↦ |hT.eigenvalues rfl i - μ|
  refine ⟨_, hT.hasEigenvalue_eigenvalues rfl i, le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  rw [mul_pow, ← b.sum_sq_norm_inner_right x, ← b.sum_sq_norm_inner_right (T x - _),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [hc, norm_mul, norm_ofReal, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hi j) 2) (by positivity)
