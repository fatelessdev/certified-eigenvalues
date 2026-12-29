/-
Copyright (c) 2026 Aditya Kumar Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aditya Kumar Singh
-/
module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Residuals and Rayleigh quotients

For a linear operator `T` on an inner product space, a real shift `μ` and a vector `x`, the
*residual* is `T x - μ • x`. All error bounds in this library are phrased in terms of it.

The results of this file are purely algebraic: they need neither symmetry of `T` nor finite
dimension. The key point is that the residual at the Rayleigh quotient is orthogonal to `x`.

## Main definitions

* `CertifiedEigenvalues.residual T μ x`: the vector `T x - μ • x`.
* `CertifiedEigenvalues.rayleigh T x`: the Rayleigh quotient `re ⟪T x, x⟫ / ‖x‖ ^ 2`.

## Main results

* `re_inner_residual_residual`: the shifted-residual identity
  `re ⟪(T - α) x, (T - β) x⟫ = ‖(T - ρ) x‖ ^ 2 + (ρ - α) * (ρ - β) * ‖x‖ ^ 2`, `ρ = rayleigh T x`.
* `norm_residual_rayleigh_le`: the Rayleigh quotient minimises the residual norm over all shifts.

## References

* [Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd ed., SIAM, 2011][saad2011],
  Section 3.2.2 (the identity is the first display in the proof of Lemma 3.2).
-/

@[expose] public section

open RCLike

namespace CertifiedEigenvalues

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- The residual `T x - μ • x` of the approximate eigenpair `(μ, x)`. -/
def residual (T : E →ₗ[𝕜] E) (μ : ℝ) (x : E) : E := T x - (μ : 𝕜) • x

/-- The Rayleigh quotient `re ⟪T x, x⟫ / ‖x‖ ^ 2` of a linear map. By the convention `a / 0 = 0`,
it vanishes at `x = 0`. -/
noncomputable def rayleigh (T : E →ₗ[𝕜] E) (x : E) : ℝ := re ⟪T x, x⟫ / ‖x‖ ^ 2

/-- For continuous linear maps, `rayleigh` agrees with Mathlib's
`ContinuousLinearMap.rayleighQuotient`. -/
theorem rayleigh_coe (T : E →L[𝕜] E) (x : E) :
    rayleigh (T : E →ₗ[𝕜] E) x = T.rayleighQuotient x := rfl

/-- The defining property of the Rayleigh quotient, valid also for `x = 0`. -/
theorem re_inner_apply_self (T : E →ₗ[𝕜] E) (x : E) :
    re ⟪T x, x⟫ = rayleigh T x * ‖x‖ ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [rayleigh, div_mul_cancel₀ _ (by positivity)]

/-- Changing the shift translates the residual by a multiple of `x`. -/
theorem residual_eq_add_smul (T : E →ₗ[𝕜] E) (μ ν : ℝ) (x : E) :
    residual T μ x = residual T ν x + ((ν - μ : ℝ) : 𝕜) • x := by
  simp only [residual, ofReal_sub, sub_smul]
  abel

/-- The residual at the Rayleigh quotient is orthogonal to `x` (in the real part). -/
theorem re_inner_residual_rayleigh_self (T : E →ₗ[𝕜] E) (x : E) :
    re ⟪residual T (rayleigh T x) x, x⟫ = 0 := by
  rw [residual, inner_sub_left, map_sub, re_inner_apply_self, inner_smul_left, conj_ofReal,
    re_ofReal_mul, inner_self_eq_norm_sq, sub_self]

/-- **Shifted-residual identity.** With `ρ` the Rayleigh quotient of `x`,
`re ⟪(T - α) x, (T - β) x⟫ = ‖(T - ρ) x‖ ^ 2 + (ρ - α) * (ρ - β) * ‖x‖ ^ 2`. -/
theorem re_inner_residual_residual (T : E →ₗ[𝕜] E) (α β : ℝ) (x : E) :
    re ⟪residual T α x, residual T β x⟫ =
      ‖residual T (rayleigh T x) x‖ ^ 2 +
        (rayleigh T x - α) * (rayleigh T x - β) * ‖x‖ ^ 2 := by
  have h₁ := re_inner_residual_rayleigh_self T x
  have h₂ : re ⟪x, residual T (rayleigh T x) x⟫ = 0 := by rw [inner_re_symm, h₁]
  rw [residual_eq_add_smul T α (rayleigh T x), residual_eq_add_smul T β (rayleigh T x)]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_ofReal,
    map_add, re_ofReal_mul, inner_self_eq_norm_sq, h₁, h₂]
  ring

/-- Pythagoras for residuals: moving the shift away from the Rayleigh quotient increases the
squared residual norm by exactly `(ρ - μ) ^ 2 * ‖x‖ ^ 2`. -/
theorem norm_sq_residual (T : E →ₗ[𝕜] E) (μ : ℝ) (x : E) :
    ‖residual T μ x‖ ^ 2 =
      ‖residual T (rayleigh T x) x‖ ^ 2 + (rayleigh T x - μ) ^ 2 * ‖x‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), re_inner_residual_residual, sq (rayleigh T x - μ)]

/-- The Rayleigh quotient minimises the residual norm over all real shifts. -/
theorem norm_residual_rayleigh_le (T : E →ₗ[𝕜] E) (μ : ℝ) (x : E) :
    ‖residual T (rayleigh T x) x‖ ≤ ‖residual T μ x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_residual T μ x]
  exact le_add_of_nonneg_right (by positivity)

end CertifiedEigenvalues
