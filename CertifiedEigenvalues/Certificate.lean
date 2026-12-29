/-
Copyright (c) 2026 Aditya Kumar Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aditya Kumar Singh
-/
module

public import CertifiedEigenvalues.Enclosure
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# A decidable rational certificate for the spectrum of a symmetric matrix

Floating-point software can propose approximate eigenvectors, but its output proves nothing. This
file defines a finite certificate, consisting only of rational numbers, whose validity is a
decidable proposition over `ℚ`, and proves that a valid certificate encloses the spectrum of the
corresponding *real* matrix. No property of the program that produced the numbers is assumed.

## Main definitions

* `EigenCertificate n`: approximate eigenvectors, relative residual bounds, gaps and the claimed
  enclosing intervals, all rational.
* `EigenCertificate.IsValid A c`: the (decidable) conditions checked on the certificate `c`.

## Main results

* `EigenCertificate.IsValid.exists_spectrum_eq_range`: soundness. If `c` is valid for `A`, the real
  spectrum of `A` is `{lam i}` with the `lam i` distinct and `c.lower i ≤ lam i ≤ c.upper i`.
-/

@[expose] public section

open Module Module.End Matrix

namespace CertifiedEigenvalues

variable {n : Type*} [Fintype n]

/-- The Rayleigh quotient `(A v ⬝ v) / (v ⬝ v)`, computed exactly over `ℚ`. -/
def ratRayleigh (A : Matrix n n ℚ) (v : n → ℚ) : ℚ := (A *ᵥ v) ⬝ᵥ v / (v ⬝ᵥ v)

/-- The residual `A v - ρ v` at the Rayleigh quotient, computed exactly over `ℚ`. -/
def ratResidual (A : Matrix n n ℚ) (v : n → ℚ) : n → ℚ := A *ᵥ v - ratRayleigh A v • v

/-- Rational data certifying an enclosure of the spectrum of an `n × n` symmetric matrix. -/
structure EigenCertificate (n : Type*) where
  /-- `vec i` is the `i`-th approximate eigenvector; it need not be normalised. -/
  vec : n → n → ℚ
  /-- `radius i` bounds the relative residual `‖A v - ρ v‖ / ‖v‖` of `v = vec i`. -/
  radius : n → ℚ
  /-- `gap i` bounds from below the distance from the `i`-th Rayleigh quotient to the residual
  intervals of the other approximate eigenpairs. -/
  gap : n → ℚ
  /-- Claimed lower bound for the `i`-th eigenvalue. -/
  lower : n → ℚ
  /-- Claimed upper bound for the `i`-th eigenvalue. -/
  upper : n → ℚ

namespace EigenCertificate

/-- The finitely many rational (in)equalities that make a certificate valid. -/
structure IsValid (A : Matrix n n ℚ) (c : EigenCertificate n) : Prop where
  /-- The matrix is symmetric. -/
  isSymm : A.IsSymm
  /-- The approximate eigenvectors are nonzero. -/
  vec_pos : ∀ i, 0 < c.vec i ⬝ᵥ c.vec i
  /-- The residual bounds are nonnegative. -/
  radius_nonneg : ∀ i, 0 ≤ c.radius i
  /-- The residuals are small compared with the gaps. -/
  radius_lt_gap : ∀ i, c.radius i < c.gap i
  /-- `‖A v - ρ v‖ ^ 2 ≤ ε ^ 2 * ‖v‖ ^ 2`, squared to stay within `ℚ`. -/
  residual_le : ∀ i, ratResidual A (c.vec i) ⬝ᵥ ratResidual A (c.vec i) ≤
    c.radius i ^ 2 * (c.vec i ⬝ᵥ c.vec i)
  /-- The residual intervals are separated by the claimed gaps. -/
  gap_le : ∀ i j, i ≠ j →
    c.gap i + c.radius j ≤ |ratRayleigh A (c.vec i) - ratRayleigh A (c.vec j)|
  /-- The claimed lower bounds are implied by the Kato–Temple bound. -/
  lower_le : ∀ i, c.lower i ≤ ratRayleigh A (c.vec i) - c.radius i ^ 2 / c.gap i
  /-- The claimed upper bounds are implied by the Kato–Temple bound. -/
  le_upper : ∀ i, ratRayleigh A (c.vec i) + c.radius i ^ 2 / c.gap i ≤ c.upper i

/-- Validity of a certificate is a finite conjunction of comparisons in `ℚ`. -/
instance [DecidableEq n] (A : Matrix n n ℚ) (c : EigenCertificate n) : Decidable (c.IsValid A) :=
  decidable_of_iff
    (A.IsSymm ∧ (∀ i, 0 < c.vec i ⬝ᵥ c.vec i) ∧ (∀ i, 0 ≤ c.radius i) ∧
      (∀ i, c.radius i < c.gap i) ∧
      (∀ i, ratResidual A (c.vec i) ⬝ᵥ ratResidual A (c.vec i) ≤
        c.radius i ^ 2 * (c.vec i ⬝ᵥ c.vec i)) ∧
      (∀ i j, i ≠ j →
        c.gap i + c.radius j ≤ |ratRayleigh A (c.vec i) - ratRayleigh A (c.vec j)|) ∧
      (∀ i, c.lower i ≤ ratRayleigh A (c.vec i) - c.radius i ^ 2 / c.gap i) ∧
      ∀ i, ratRayleigh A (c.vec i) + c.radius i ^ 2 / c.gap i ≤ c.upper i)
    ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩,
      fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩⟩

end EigenCertificate

/-! ### Transfer from `ℚ` to Euclidean space -/

/-- A rational vector viewed in real Euclidean space. -/
def castVec (v : n → ℚ) : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ (v i : ℝ)

theorem inner_castVec (v w : n → ℚ) : inner ℝ (castVec v) (castVec w) = ((v ⬝ᵥ w : ℚ) : ℝ) := by
  simp [castVec, EuclideanSpace.inner_toLp_toLp, dotProduct, mul_comm]

theorem norm_sq_castVec (v : n → ℚ) : ‖castVec v‖ ^ 2 = ((v ⬝ᵥ v : ℚ) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_castVec]

variable [DecidableEq n]

/-- The operator on Euclidean space defined by a rational matrix. -/
noncomputable def ratOp (A : Matrix n n ℚ) : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n :=
  (A.map ((↑) : ℚ → ℝ)).toEuclideanLin

theorem ratOp_castVec (A : Matrix n n ℚ) (v : n → ℚ) :
    ratOp A (castVec v) = castVec (A *ᵥ v) := by
  ext i
  simp [ratOp, castVec, mulVec, dotProduct]

theorem rayleigh_castVec (A : Matrix n n ℚ) (v : n → ℚ) :
    rayleigh (ratOp A) (castVec v) = (ratRayleigh A v : ℝ) := by
  rw [rayleigh, ratOp_castVec, inner_castVec, norm_sq_castVec, ratRayleigh, Rat.cast_div]
  rfl

theorem residual_castVec (A : Matrix n n ℚ) (v : n → ℚ) :
    residual (ratOp A) (rayleigh (ratOp A) (castVec v)) (castVec v) =
      castVec (ratResidual A v) := by
  rw [residual, rayleigh_castVec, ratOp_castVec]
  ext i
  simp [castVec, ratResidual]

/-- **Soundness of rational certificates.** If the certificate `c` is valid for the rational matrix
`A`, then the spectrum of `A` as a real matrix consists of exactly `card n` distinct eigenvalues,
one in each interval `[c.lower i, c.upper i]`. -/
theorem EigenCertificate.IsValid.exists_spectrum_eq_range {A : Matrix n n ℚ}
    {c : EigenCertificate n} (h : c.IsValid A) :
    ∃ lam : n → ℝ, Function.Injective lam ∧
      spectrum ℝ (A.map ((↑) : ℚ → ℝ)) = Set.range lam ∧
      ∀ i, lam i ∈ Set.Icc (c.lower i : ℝ) (c.upper i : ℝ) := by
  have hT : (ratOp A).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (IsHermitian.ext fun i j ↦ by simp [h.isSymm.apply i j])
  have hx : ∀ i, castVec (c.vec i) ≠ 0 := fun i h0 ↦ by
    have hpos : (0 : ℝ) < ((c.vec i ⬝ᵥ c.vec i : ℚ) : ℝ) := mod_cast h.vec_pos i
    simp [← norm_sq_castVec, h0] at hpos
  have hres : ∀ i, ‖residual (ratOp A) (rayleigh (ratOp A) (castVec (c.vec i))) (castVec (c.vec i))‖
      ≤ (c.radius i : ℝ) * ‖castVec (c.vec i)‖ := fun i ↦ by
    have hε : (0 : ℝ) ≤ c.radius i := mod_cast h.radius_nonneg i
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [residual_castVec, mul_pow, norm_sq_castVec, norm_sq_castVec]
    exact_mod_cast h.residual_le i
  obtain ⟨lam, hinj, hspec, -, hclose, -⟩ := exists_spectrum_enclosure hT (by simp) hx hres
    (δ := fun i ↦ (c.gap i : ℝ)) (fun i ↦ mod_cast h.radius_lt_gap i) fun i j hij ↦ by
      rw [rayleigh_castVec, rayleigh_castVec]
      exact_mod_cast h.gap_le i j hij
  refine ⟨lam, hinj, Set.ext fun ν ↦ ?_, fun i ↦ ?_⟩
  · rw [Set.mem_range, ← hspec, hasEigenvalue_iff_mem_spectrum]
    exact (congrArg (ν ∈ ·) (spectrum_toLin _ (EuclideanSpace.basisFun n ℝ).toBasis).symm).to_iff
  · have hi := abs_le.mp (hclose i)
    rw [rayleigh_castVec] at hi
    have hlo : (c.lower i : ℝ) ≤ ratRayleigh A (c.vec i) - (c.radius i : ℝ) ^ 2 / c.gap i :=
      mod_cast h.lower_le i
    have hup : (ratRayleigh A (c.vec i) : ℝ) + (c.radius i : ℝ) ^ 2 / c.gap i ≤ c.upper i :=
      mod_cast h.le_upper i
    constructor <;> linarith [hi.1, hi.2]

end CertifiedEigenvalues
