/-
Copyright (c) 2026 Aditya Kumar Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aditya Kumar Singh
-/
module

public import CertifiedEigenvalues.Eigenvector
public import CertifiedEigenvalues.KatoTemple

/-!
# Enclosing the whole spectrum from approximate eigenpairs

The Kato–Temple theorem needs a lower bound `δ` for the distance from the Rayleigh quotient to the
rest of the spectrum. Saad (p. 64) remarks that `δ` can be bounded by computable quantities, using
the residual bounds of the *other* approximate eigenpairs, provided no eigenvalue has been missed.

This file makes the remark a theorem. Given as many approximate eigenpairs as the dimension, with
pairwise separated residual intervals, a counting argument shows that every interval contains
exactly one eigenvalue and that no eigenvalue lies elsewhere. The gaps are then rigorous, and the
Kato–Temple and eigenvector bounds apply to every pair at once.

## Main results

* `exists_spectrum_enclosure`: the main theorem of this library.

## References

* [Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd ed., SIAM, 2011][saad2011],
  Section 3.2.2.
-/

@[expose] public section

open RCLike Module Module.End

namespace CertifiedEigenvalues

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Fintype ι] {T : E →ₗ[𝕜] E}

/-- **Counting step.** If `finrank 𝕜 E` approximate eigenpairs `(μ i, x i)` have pairwise disjoint
residual intervals `[μ i - ε i, μ i + ε i]`, then the spectrum consists of exactly one simple
eigenvalue in each interval. -/
theorem exists_eigenvalue_enumeration (hT : T.IsSymmetric)
    (hcard : Fintype.card ι = finrank 𝕜 E) {x : ι → E} {μ ε : ι → ℝ} (hx : ∀ i, x i ≠ 0)
    (hres : ∀ i, ‖residual T (μ i) (x i)‖ ≤ ε i * ‖x i‖)
    (hsep : ∀ i j, i ≠ j → ε i + ε j < |μ i - μ j|) :
    ∃ lam : ι → ℝ, Function.Injective lam ∧
      (∀ ν : ℝ, HasEigenvalue T (ν : 𝕜) ↔ ∃ i, lam i = ν) ∧
      (∀ i, finrank 𝕜 (eigenspace T (lam i : 𝕜)) = 1) ∧
      ∀ i, |μ i - lam i| ≤ ε i := by
  classical
  have hex : ∀ i, ∃ k, |hT.eigenvalues rfl k - μ i| ≤ ε i := fun i ↦ by
    obtain ⟨k, hk⟩ := exists_eigenvalues_abs_sub_mul_norm_le hT rfl (μ i) (hx i)
    exact ⟨k, le_of_mul_le_mul_right (hk.trans (hres i)) (norm_pos_iff.mpr (hx i))⟩
  choose k hk using hex
  -- Disjoint intervals hold different eigenvalues, so `i ↦ eigenvalues (k i)` is injective.
  have hinj : Function.Injective fun i ↦ hT.eigenvalues rfl (k i) := fun i j hij ↦ by
    by_contra hne
    have h₁ := hk i
    have h₂ := hk j
    rw [← show hT.eigenvalues rfl (k i) = hT.eigenvalues rfl (k j) from hij] at h₂
    rw [abs_sub_comm] at h₁
    exact (hsep i j hne).not_ge ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂))
  -- Counting: an injection between finite types of equal cardinality is a bijection.
  have hbij : Function.Bijective k :=
    (Fintype.bijective_iff_injective_and_card k).mpr ⟨hinj.of_comp, by simpa using hcard⟩
  have hinj' : Function.Injective (hT.eigenvalues rfl) := fun p q hpq ↦ by
    obtain ⟨i, rfl⟩ := hbij.2 p
    obtain ⟨j, rfl⟩ := hbij.2 q
    rw [hinj hpq]
  refine ⟨fun i ↦ hT.eigenvalues rfl (k i), hinj, fun ν ↦ ⟨fun hν ↦ ?_, ?_⟩, fun i ↦ ?_,
    fun i ↦ abs_sub_comm (μ i) _ ▸ hk i⟩
  · obtain ⟨p, hp⟩ := hT.exists_eigenvalues_eq rfl hν
    obtain ⟨i, rfl⟩ := hbij.2 p
    exact ⟨i, ofReal_injective hp⟩
  · rintro ⟨i, rfl⟩
    exact hT.hasEigenvalue_eigenvalues rfl (k i)
  · rw [← hT.card_filter_eigenvalues_eq rfl, Finset.card_eq_one]
    refine ⟨k i, Finset.ext fun p ↦ ?_⟩
    simp [hinj'.eq_iff]

/-- **Certified enclosure of the whole spectrum.** Let `T` be a symmetric operator on a space of
dimension `card ι`, and let `x i ≠ 0` be approximate eigenvectors with Rayleigh quotients `ρ i`,
relative residual bounds `ε i` and certified gaps `δ i > ε i` such that
`δ i + ε j ≤ |ρ i - ρ j|` for `i ≠ j`. Then the spectrum of `T` is enumerated without repetition
by some `lam : ι → ℝ`, every eigenvalue is simple, and

* `|ρ i - lam i| ≤ ε i ^ 2 / δ i` (quadratic accuracy for eigenvalues), and
* `‖x i - P i (x i)‖ ≤ ε i / δ i * ‖x i‖` (linear accuracy for eigenvectors),

where `P i` is the orthogonal projection onto the `lam i`-eigenspace. All hypotheses are finitely
many inequalities in the data `T`, `x`, `ε`, `δ`. -/
theorem exists_spectrum_enclosure (hT : T.IsSymmetric) (hcard : Fintype.card ι = finrank 𝕜 E)
    {x : ι → E} {ε δ : ι → ℝ} (hx : ∀ i, x i ≠ 0)
    (hres : ∀ i, ‖residual T (rayleigh T (x i)) (x i)‖ ≤ ε i * ‖x i‖) (hεδ : ∀ i, ε i < δ i)
    (hsep : ∀ i j, i ≠ j → δ i + ε j ≤ |rayleigh T (x i) - rayleigh T (x j)|) :
    ∃ lam : ι → ℝ, Function.Injective lam ∧
      (∀ ν : ℝ, HasEigenvalue T (ν : 𝕜) ↔ ∃ i, lam i = ν) ∧
      (∀ i, finrank 𝕜 (eigenspace T (lam i : 𝕜)) = 1) ∧
      (∀ i, |rayleigh T (x i) - lam i| ≤ ε i ^ 2 / δ i) ∧
      ∀ i, ‖x i - (eigenspace T (lam i : 𝕜)).starProjection (x i)‖ ≤ ε i / δ i * ‖x i‖ := by
  obtain ⟨lam, hinj, hspec, hsimple, hclose⟩ := exists_eigenvalue_enumeration hT hcard hx hres
    fun i j hij ↦ (add_lt_add_left (hεδ i) _).trans_le (hsep i j hij)
  have hδ : ∀ i, 0 < δ i := fun i ↦ ((abs_nonneg _).trans (hclose i)).trans_lt (hεδ i)
  -- Every other eigenvalue lies in another interval, hence at distance at least `δ i`.
  have hgap : ∀ i, ∀ ν : ℝ, HasEigenvalue T (ν : 𝕜) → ν ≠ lam i →
      δ i ≤ |rayleigh T (x i) - ν| := fun i ν hν hne ↦ by
    obtain ⟨j, rfl⟩ := (hspec ν).mp hν
    have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
    have htri := abs_sub_le (rayleigh T (x i)) (lam j) (rayleigh T (x j))
    rw [abs_sub_comm (lam j)] at htri
    linarith [hsep i j hij, hclose j]
  refine ⟨lam, hinj, hspec, hsimple, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine (abs_rayleigh_sub_le_of_gap hT (hx i) ((hclose i).trans_lt (hεδ i)) (hgap i)).trans ?_
    have hrel := (div_le_iff₀ (norm_pos_iff.mpr (hx i))).mpr (hres i)
    have := hδ i
    gcongr
  · have h := (mul_norm_sub_starProjection_le hT (hδ i).le (hgap i) (x i)).trans (hres i)
    rw [div_mul_eq_mul_div, le_div_iff₀' (hδ i)]
    exact h

end CertifiedEigenvalues
