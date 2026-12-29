/-
Copyright (c) 2026 Aditya Kumar Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aditya Kumar Singh
-/
module

public import CertifiedEigenvalues.Spectral
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Eigenvector error bounds

If the shift `μ` is at distance at least `δ` from every eigenvalue except `lam`, the component of
`x` orthogonal to the `lam`-eigenspace has norm at most `‖T x - μ • x‖ / δ`. For a unit vector `x`
this component has norm `sin θ`, where `θ` is the angle between `x` and the eigenspace.

Measuring the angle to the whole eigenspace, rather than to one chosen eigenvector, keeps the
statement correct when `lam` is a multiple eigenvalue.

## Main results

* `mul_norm_sub_starProjection_le`: `δ * ‖x - P x‖ ≤ ‖T x - μ • x‖`, with `P` the orthogonal
  projection onto the `lam`-eigenspace.

## References

* [Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd ed., SIAM, 2011][saad2011],
  Theorem 3.9.
-/

@[expose] public section

open RCLike Module Module.End

namespace CertifiedEigenvalues

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E}

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- On the orthogonal complement of the `lam`-eigenspace, `T - μ` is bounded below by the distance
`δ` from `μ` to the other eigenvalues. -/
theorem mul_norm_le_norm_residual_of_mem_orthogonal (hT : T.IsSymmetric) {μ δ lam : ℝ}
    (hδ : 0 ≤ δ) (hgap : ∀ ν : ℝ, HasEigenvalue T (ν : 𝕜) → ν ≠ lam → δ ≤ |μ - ν|) {y : E}
    (hy : y ∈ (eigenspace T (lam : 𝕜))ᗮ) :
    δ * ‖y‖ ≤ ‖residual T μ y‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, ← (hT.eigenvectorBasis rfl).sum_sq_norm_inner_right y, Finset.mul_sum,
    norm_sq_residual_eq_sum hT rfl]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases eq_or_ne (hT.eigenvalues rfl i) lam with h | h
  · -- The coordinate along a `lam`-eigenvector vanishes.
    have hmem : hT.eigenvectorBasis rfl i ∈ eigenspace T (lam : 𝕜) :=
      h ▸ (hT.hasEigenvector_eigenvectorBasis rfl i).1
    simp [Submodule.inner_right_of_mem_orthogonal hmem hy]
  · have hi := hgap _ (hT.hasEigenvalue_eigenvalues rfl i) h
    rw [← sq_abs (_ - μ), abs_sub_comm]
    gcongr

/-- **Eigenvector error bound** (Saad, Theorem 3.9). If every eigenvalue other than `lam` is at
distance at least `δ` from `μ`, then the distance from `x` to the `lam`-eigenspace is at most
`‖T x - μ • x‖ / δ`. -/
theorem mul_norm_sub_starProjection_le (hT : T.IsSymmetric) {μ δ lam : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ ν : ℝ, HasEigenvalue T (ν : 𝕜) → ν ≠ lam → δ ≤ |μ - ν|) (x : E) :
    δ * ‖x - (eigenspace T (lam : 𝕜)).starProjection x‖ ≤ ‖residual T μ x‖ := by
  set K := eigenspace T (lam : 𝕜)
  set p := K.starProjection x
  have hp : p ∈ K := K.starProjection_apply_mem x
  have hy : x - p ∈ Kᗮ := K.sub_starProjection_mem_orthogonal x
  refine (mul_norm_le_norm_residual_of_mem_orthogonal hT hδ hgap hy).trans ?_
  -- `(T - μ) x` splits orthogonally as `(T - μ) p + (T - μ) (x - p)`.
  have hTp : residual T μ p = ((lam - μ : ℝ) : 𝕜) • p := by
    rw [residual, mem_eigenspace_iff.mp hp, ofReal_sub, sub_smul]
  have hTy : residual T μ (x - p) ∈ Kᗮ :=
    Kᗮ.sub_mem (hT.invariant_orthogonalComplement_eigenspace _ _ hy) (Kᗮ.smul_mem _ hy)
  have hsplit : residual T μ x = residual T μ p + residual T μ (x - p) := by
    simp only [residual, map_sub, smul_sub]
    abel
  have horth : ⟪residual T μ p, residual T μ (x - p)⟫ = 0 := by
    rw [hTp, inner_smul_left, Submodule.inner_right_of_mem_orthogonal hp hTy, mul_zero]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [hsplit, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
  exact le_add_of_nonneg_left (by positivity)

end CertifiedEigenvalues
