/-
Copyright (c) 2026 Aditya Kumar Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aditya Kumar Singh
-/
module

public import CertifiedEigenvalues.Defs
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Residuals in an orthonormal eigenbasis

Let `T` be a symmetric operator on a finite-dimensional inner product space, with orthonormal
eigenbasis `b` and eigenvalues `λ`. The coordinates of the residual `(T - μ) x` in this basis are
`(λ i - μ) * ⟪b i, x⟫`, so norms and inner products of residuals become weighted sums over the
spectrum.

## Main results

* `norm_sq_residual_eq_sum`: `‖(T - μ) x‖ ^ 2 = ∑ i, (λ i - μ) ^ 2 * ‖⟪b i, x⟫‖ ^ 2`.
* `exists_hasEigenvalue_abs_sub_mul_norm_le`: the residual (Krylov–Weinstein) bound. Some
  eigenvalue lies within `‖(T - μ) x‖ / ‖x‖` of `μ`.

## References

* [Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd ed., SIAM, 2011][saad2011],
  Corollary 3.3.
-/

@[expose] public section

open RCLike Module Module.End

namespace CertifiedEigenvalues

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E} {n : ℕ}

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- Coordinates of the residual in an orthonormal eigenbasis. -/
theorem inner_eigenvectorBasis_residual (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (μ : ℝ)
    (x : E) (i : Fin n) :
    ⟪hT.eigenvectorBasis hn i, residual T μ x⟫ =
      ((hT.eigenvalues hn i - μ : ℝ) : 𝕜) * ⟪hT.eigenvectorBasis hn i, x⟫ := by
  rw [residual, inner_sub_right, ← hT, hT.apply_eigenvectorBasis, inner_smul_left,
    inner_smul_right, conj_ofReal, ofReal_sub, sub_mul]

/-- Inner products of residuals are weighted sums over the spectrum. -/
theorem re_inner_residual_residual_eq_sum (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (α β : ℝ)
    (x : E) :
    re ⟪residual T α x, residual T β x⟫ =
      ∑ i, (hT.eigenvalues hn i - α) * (hT.eigenvalues hn i - β) *
        ‖⟪hT.eigenvectorBasis hn i, x⟫‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).sum_inner_mul_inner, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← inner_conj_symm (residual T α x), inner_eigenvectorBasis_residual,
    inner_eigenvectorBasis_residual, map_mul (starRingEnd 𝕜), conj_ofReal, mul_mul_mul_comm,
    RCLike.conj_mul, ← ofReal_mul, ← ofReal_pow, ← ofReal_mul, ofReal_re]

/-- The squared residual norm is a weighted sum over the spectrum. -/
theorem norm_sq_residual_eq_sum (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (μ : ℝ) (x : E) :
    ‖residual T μ x‖ ^ 2 =
      ∑ i, (hT.eigenvalues hn i - μ) ^ 2 * ‖⟪hT.eigenvectorBasis hn i, x⟫‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), re_inner_residual_residual_eq_sum hT hn]
  simp only [sq (_ - μ)]

/-- Indexed form of the residual bound: some index `i` satisfies `|λ i - μ| * ‖x‖ ≤ ‖(T - μ) x‖`.
Keeping the index, not just the eigenvalue, is what allows multiplicities to be counted later. -/
theorem exists_eigenvalues_abs_sub_mul_norm_le (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n)
    (μ : ℝ) {x : E} (hx : x ≠ 0) :
    ∃ i, |hT.eigenvalues hn i - μ| * ‖x‖ ≤ ‖residual T μ x‖ := by
  have : Nontrivial E := ⟨x, 0, hx⟩
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (hn ▸ finrank_pos)
  -- Take the eigenvalue nearest to `μ` and bound every term of the spectral sum from below.
  obtain ⟨i, hi⟩ := Finite.exists_min fun i ↦ |hT.eigenvalues hn i - μ|
  refine ⟨i, le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  rw [mul_pow, ← (hT.eigenvectorBasis hn).sum_sq_norm_inner_right x, Finset.mul_sum,
    norm_sq_residual_eq_sum hT hn]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact sq_le_sq.mpr ((abs_abs _).trans_le (hi j))

/-- **Residual bound** (Krylov–Weinstein; Saad, Corollary 3.3). For a symmetric operator and any
nonzero `x`, some eigenvalue `lam` satisfies `|lam - μ| * ‖x‖ ≤ ‖T x - μ • x‖`. -/
theorem exists_hasEigenvalue_abs_sub_mul_norm_le (hT : T.IsSymmetric) (μ : ℝ) {x : E}
    (hx : x ≠ 0) :
    ∃ lam : ℝ, HasEigenvalue T (lam : 𝕜) ∧ |lam - μ| * ‖x‖ ≤ ‖residual T μ x‖ := by
  obtain ⟨i, hi⟩ := exists_eigenvalues_abs_sub_mul_norm_le hT rfl μ hx
  exact ⟨_, hT.hasEigenvalue_eigenvalues rfl i, hi⟩

end CertifiedEigenvalues
