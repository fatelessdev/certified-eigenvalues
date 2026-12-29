/-
Copyright (c) 2026 Aditya Kumar Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aditya Kumar Singh
-/
module

public import CertifiedEigenvalues.Spectral

/-!
# The Kato–Temple theorem

Let `ρ` be the Rayleigh quotient of `x` and `r = T x - ρ • x`. The residual bound locates an
eigenvalue within `‖r‖ / ‖x‖` of `ρ`. If in addition an interval around `ρ` is known to contain a
single eigenvalue, the error is *quadratic* in the residual.

## Main results

* `temple_inequality`: if `(α, β)` contains no eigenvalue, then
  `(β - ρ) * (ρ - α) * ‖x‖ ^ 2 ≤ ‖r‖ ^ 2`.
* `kato_temple`: if `lam` is the only possible eigenvalue in `(a, b) ∋ ρ`, then
  `-(‖r‖ / ‖x‖) ^ 2 / (ρ - a) ≤ ρ - lam ≤ (‖r‖ / ‖x‖) ^ 2 / (b - ρ)`.
* `abs_rayleigh_sub_le_of_gap`: the symmetric form `|ρ - lam| ≤ (‖r‖ / ‖x‖) ^ 2 / δ`.
* `temple_inequality_sharp`: equality holds in `temple_inequality` for every vector in the span of
  an `α`-eigenvector and a `β`-eigenvector, so the constant cannot be improved.

## References

* [T. Kato, *On the Upper and Lower Bounds of Eigenvalues*, 1949][kato1949]
* [G. Temple, *The theory of Rayleigh's principle as applied to continuous systems*,
  1928][temple1928]
* [Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd ed., SIAM, 2011][saad2011],
  Lemma 3.2, Theorem 3.8 and Corollary 3.4.
-/

@[expose] public section

open RCLike Module Module.End Set

namespace CertifiedEigenvalues

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {T : E →ₗ[𝕜] E}

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

section Core

/-- `(T - α)(T - β) ≥ 0` at `x` is all that is needed for Temple's inequality. -/
theorem temple_of_re_inner_nonneg {α β : ℝ} {x : E}
    (h : 0 ≤ re ⟪residual T α x, residual T β x⟫) :
    (β - rayleigh T x) * (rayleigh T x - α) * ‖x‖ ^ 2 ≤ ‖residual T (rayleigh T x) x‖ ^ 2 := by
  rw [re_inner_residual_residual] at h
  linarith

/-- The passage from Temple's inequality to the Kato–Temple bounds, for an abstract set `S` playing
the role of the spectrum. It is used for eigenvalues in finite dimension and for the spectrum of a
bounded self-adjoint operator. -/
theorem kato_temple_of_temple {S : Set ℝ} {ρ q a b lam : ℝ}
    (hS : ∀ α β, α ≤ β → (∀ ν ∈ S, ν ∉ Ioo α β) → (β - ρ) * (ρ - α) ≤ q)
    (hρ : ρ ∈ Ioo a b) (hlam : lam ∈ Ioo a b) (huniq : ∀ ν ∈ S, ν ∈ Ioo a b → ν = lam) :
    -(q / (ρ - a)) ≤ ρ - lam ∧ ρ - lam ≤ q / (b - ρ) := by
  have ha : 0 < ρ - a := sub_pos.mpr hρ.1
  have hb : 0 < b - ρ := sub_pos.mpr hρ.2
  constructor
  · rw [neg_le, neg_sub, le_div_iff₀ ha]
    refine hS a lam hlam.1.le fun ν hν hmem ↦ ?_
    exact hmem.2.ne (huniq ν hν ⟨hmem.1, hmem.2.trans hlam.2⟩)
  · rw [le_div_iff₀ hb, mul_comm]
    refine hS lam b hlam.2.le fun ν hν hmem ↦ ?_
    exact hmem.1.ne' (huniq ν hν ⟨hlam.1.trans hmem.1, hmem.2⟩)

end Core

variable [FiniteDimensional 𝕜 E]

/-- **Temple's inequality** (Saad, Lemma 3.2). If the open interval `(α, β)` contains no eigenvalue
of the symmetric operator `T`, then `(β - ρ) * (ρ - α) * ‖x‖ ^ 2 ≤ ‖T x - ρ • x‖ ^ 2`, where `ρ` is
the Rayleigh quotient of `x`. -/
theorem temple_inequality (hT : T.IsSymmetric) {α β : ℝ} (hαβ : α ≤ β)
    (hgap : ∀ ν : ℝ, HasEigenvalue T (ν : 𝕜) → ν ∉ Ioo α β) (x : E) :
    (β - rayleigh T x) * (rayleigh T x - α) * ‖x‖ ^ 2 ≤ ‖residual T (rayleigh T x) x‖ ^ 2 := by
  refine temple_of_re_inner_nonneg ?_
  rw [re_inner_residual_residual_eq_sum hT rfl]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (by positivity)
  have hi := hgap _ (hT.hasEigenvalue_eigenvalues rfl i)
  rcases le_or_gt (hT.eigenvalues rfl i) α with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have h' : β ≤ hT.eigenvalues rfl i := not_lt.mp fun h' ↦ hi ⟨h, h'⟩
    exact mul_nonneg (by linarith) (by linarith)

/-- **Kato–Temple theorem** (Saad, Theorem 3.8), for a nonzero vector `x` that need not be
normalised. If the interval `(a, b)` contains the Rayleigh quotient `ρ` and no eigenvalue other
than `lam`, then `ρ - lam` is bounded on both sides by the *squared* relative residual. -/
theorem kato_temple (hT : T.IsSymmetric) {a b lam : ℝ} {x : E} (hx : x ≠ 0)
    (hρ : rayleigh T x ∈ Ioo a b) (hlam : lam ∈ Ioo a b)
    (huniq : ∀ ν : ℝ, HasEigenvalue T (ν : 𝕜) → ν ∈ Ioo a b → ν = lam) :
    -((‖residual T (rayleigh T x) x‖ / ‖x‖) ^ 2 / (rayleigh T x - a)) ≤ rayleigh T x - lam ∧
      rayleigh T x - lam ≤ (‖residual T (rayleigh T x) x‖ / ‖x‖) ^ 2 / (b - rayleigh T x) := by
  refine kato_temple_of_temple (S := {ν : ℝ | HasEigenvalue T (ν : 𝕜)}) (fun α β hαβ hgap ↦ ?_)
    hρ hlam huniq
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact temple_inequality hT hαβ hgap x

/-- The Kato–Temple theorem exactly as in the textbook, for a unit vector. -/
theorem kato_temple_of_norm_eq_one (hT : T.IsSymmetric) {a b lam : ℝ} {x : E} (hx : ‖x‖ = 1)
    (hρ : rayleigh T x ∈ Ioo a b) (hlam : lam ∈ Ioo a b)
    (huniq : ∀ ν : ℝ, HasEigenvalue T (ν : 𝕜) → ν ∈ Ioo a b → ν = lam) :
    -(‖residual T (rayleigh T x) x‖ ^ 2 / (rayleigh T x - a)) ≤ rayleigh T x - lam ∧
      rayleigh T x - lam ≤ ‖residual T (rayleigh T x) x‖ ^ 2 / (b - rayleigh T x) := by
  simpa [hx] using kato_temple hT (norm_ne_zero_iff.mp (hx ▸ one_ne_zero)) hρ hlam huniq

/-- **Gap form of Kato–Temple** (Saad, Corollary 3.4). If every eigenvalue other than `lam` is at
distance at least `δ` from the Rayleigh quotient, and `lam` is closer than `δ`, then the error is
at most the squared relative residual divided by `δ`. -/
theorem abs_rayleigh_sub_le_of_gap (hT : T.IsSymmetric) {δ lam : ℝ} {x : E} (hx : x ≠ 0)
    (hlam : |rayleigh T x - lam| < δ)
    (hgap : ∀ ν : ℝ, HasEigenvalue T (ν : 𝕜) → ν ≠ lam → δ ≤ |rayleigh T x - ν|) :
    |rayleigh T x - lam| ≤ (‖residual T (rayleigh T x) x‖ / ‖x‖) ^ 2 / δ := by
  have hδ : 0 < δ := (abs_nonneg _).trans_lt hlam
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hlam
  have key := kato_temple hT (a := rayleigh T x - δ) (b := rayleigh T x + δ) (lam := lam) hx
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ fun ν hν hmem ↦ by
      by_contra hne
      refine (hgap ν hν hne).not_gt (abs_lt.mpr ⟨?_, ?_⟩) <;> linarith [hmem.1, hmem.2]
  rwa [sub_sub_cancel, add_sub_cancel_left, ← abs_le] at key

omit [FiniteDimensional 𝕜 E] in
/-- **Temple's inequality is sharp.** On the span of an `α`-eigenvector and an orthogonal
`β`-eigenvector it is an equality. -/
theorem temple_inequality_sharp {α β : ℝ} {u v : E} (hu : T u = (α : 𝕜) • u)
    (hv : T v = (β : 𝕜) • v) (huv : ⟪u, v⟫ = 0) :
    (β - rayleigh T (u + v)) * (rayleigh T (u + v) - α) * ‖u + v‖ ^ 2 =
      ‖residual T (rayleigh T (u + v)) (u + v)‖ ^ 2 := by
  have hα : residual T α (u + v) = ((β - α : ℝ) : 𝕜) • v := by
    simp only [residual, map_add, hu, hv, smul_add, ofReal_sub, sub_smul]
    abel
  have hβ : residual T β (u + v) = ((α - β : ℝ) : 𝕜) • u := by
    simp only [residual, map_add, hu, hv, smul_add, ofReal_sub, sub_smul]
    abel
  have h := re_inner_residual_residual T α β (u + v)
  rw [hα, hβ, inner_smul_left, inner_smul_right, inner_eq_zero_symm.mp huv] at h
  simp only [mul_zero, map_zero] at h
  linarith

end CertifiedEigenvalues
