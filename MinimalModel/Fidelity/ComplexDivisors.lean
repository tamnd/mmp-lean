/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.DedekindDomain.Basic
import MinimalModel.Fidelity.ComplexSpacePoints
import MinimalModel.Kahler.ComplexDivisor

/-!
# Fidelity checks for the divisors on reduced complex spaces

This file checks the divisors of `MinimalModel/Kahler/ComplexDivisor.lean` on the complex line (route R9, layer 2).

* F2: at each point `p` of the line, the only prime divisor through `p`, read in the local ring, is the maximal ideal, that is, the point `p` (`complexLine_isPrimeDivisorGerm_iff`).
* F2: the divisor of `z - p` (`lineDivisor p`) is effective, and its support is the point `p` (`support_lineDivisor`). Its local equation at `p` generates the maximal ideal, so the divisor is the point `p` with multiplicity one (`maximalIdeal_eq_span_lineUniformizer`).
* F3: the divisor of `z - p` is not zero, and its negative is not effective (`not_isEffective_neg_lineDivisor`). So the class of a germ in `𝓜*/𝓞*` sees its zeros, and effectivity is not a trivial condition.
-/

open TopologicalSpace CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace MinimalModel

open ReducedComplexSpace

/-- The local ring of the complex line at a point is a domain. -/
instance (p : complexLineComplexSpace.toLocallyRingedSpace) :
    IsDomain (complexLineComplexSpace.toLocallyRingedSpace.presheaf.stalk p) :=
  let q : complexLineLocalModel.A := p
  inferInstanceAs (IsDomain (lineSheaf.stalk q))

/-- The local ring of the complex line at a point is a discrete valuation ring. -/
instance (p : complexLineComplexSpace.toLocallyRingedSpace) :
    IsDiscreteValuationRing (complexLineComplexSpace.toLocallyRingedSpace.presheaf.stalk p) :=
  let q : complexLineLocalModel.A := p
  inferInstanceAs (IsDiscreteValuationRing (lineSheaf.stalk q))

/-- The function `z - p` on the complex line, as a global section of the structure sheaf of the reduced complex space. -/
def lineFunction (p : complexLineComplexSpace.toLocallyRingedSpace) :
    complexLineComplexSpace.toLocallyRingedSpace.presheaf.obj (op ⊤) :=
  lineCoordSub p

/-- The germ at `y` of the coordinate minus its value at `p` is a unit exactly when `y` is not `p`. -/
theorem isUnit_germ_lineCoordSub_iff (p y : complexLineLocalModel.A) :
    IsUnit (lineSheaf.germ ⊤ y trivial (lineCoordSub p)) ↔ y ≠ p := by
  rw [analyticRestrictionSheafCommRing.isUnit_stalk_iff]
  erw [analyticRestrictionSheafCommRing.eval_germ]
  change y.1 0 - p.1 0 ≠ 0 ↔ y ≠ p
  rw [sub_ne_zero]
  exact ⟨fun h hyp => h (hyp ▸ rfl),
    fun h hyp => h (by rw [← linePoint_val_zero y, ← linePoint_val_zero p, hyp])⟩

/-- The germ of `z - p` at `y` is a unit exactly when `y` is not `p`. -/
theorem isUnit_germ_lineFunction_iff (p y : complexLineComplexSpace.toLocallyRingedSpace) :
    IsUnit (complexLineComplexSpace.toLocallyRingedSpace.presheaf.germ ⊤ y trivial
      (lineFunction p)) ↔
      y ≠ p :=
  isUnit_germ_lineCoordSub_iff p y

/-- The germ of `z - p` at each point of the line is not zero. -/
theorem germ_lineFunction_ne_zero (p y : complexLineComplexSpace.toLocallyRingedSpace) :
    complexLineComplexSpace.toLocallyRingedSpace.presheaf.germ ⊤ y trivial (lineFunction p) ≠
      0 := by
  by_cases h : y = p
  · subst h
    exact lineUniformizer_ne_zero y
  · exact ((isUnit_germ_lineFunction_iff p y).mpr h).ne_zero

/-- The germs of `z - p` are not zero divisors. -/
theorem nonZeroDivisorGerms_lineFunction (p : complexLineComplexSpace.toLocallyRingedSpace) :
    complexLineComplexSpace.NonZeroDivisorGerms (lineFunction p) := fun y =>
  mem_nonZeroDivisors_of_ne_zero (germ_lineFunction_ne_zero p y)

/-- The divisor of `z - p` on the complex line. -/
def lineDivisor (p : complexLineComplexSpace.toLocallyRingedSpace) :
    complexLineComplexSpace.CartierDivisor :=
  divisorOf (lineFunction p) (nonZeroDivisorGerms_lineFunction p)

/-- F2: the divisor of `z - p` is effective. -/
theorem isEffective_lineDivisor (p : complexLineComplexSpace.toLocallyRingedSpace) :
    (lineDivisor p).IsEffective :=
  isEffective_divisorOf _ _

/-- F2: the support of the divisor of `z - p` is the point `p`. -/
theorem support_lineDivisor (p : complexLineComplexSpace.toLocallyRingedSpace) :
    (lineDivisor p).support = {p} := by
  ext y
  rw [lineDivisor, mem_support_divisorOf_iff, Set.mem_singleton_iff, isUnit_germ_lineFunction_iff,
    not_not]

/-- F3: the divisor of `z - p` is not zero. -/
theorem lineDivisor_ne_zero (p : complexLineComplexSpace.toLocallyRingedSpace) :
    lineDivisor p ≠ 0 := by
  intro h
  have hp : p ∈ (lineDivisor p).support := by rw [support_lineDivisor]; rfl
  exact hp (by rw [h]; rfl)

/-- F2: the germ of the divisor of `z - p` at `p` is the class of the uniformizer. -/
theorem germ_lineDivisor_self (p : complexLineComplexSpace.toLocallyRingedSpace) :
    (lineDivisor p).germ p = CartierGerm.mk ⟨_, nonZeroDivisorGerms_lineFunction p p⟩ :=
  rfl

/-- F2: the uniformizer, the local equation of the divisor of `z - p` at `p`, generates the maximal ideal of the local ring at `p`. So the divisor of `z - p` is the point `p` with multiplicity one. -/
theorem maximalIdeal_eq_span_lineUniformizer (p : complexLineComplexSpace.toLocallyRingedSpace) :
    IsLocalRing.maximalIdeal (complexLineComplexSpace.toLocallyRingedSpace.presheaf.stalk p) =
      Ideal.span {(complexLineComplexSpace.toLocallyRingedSpace.presheaf.germ ⊤ p trivial
        (lineFunction p))} :=
  let q : complexLineLocalModel.A := p
  (prime_lineUniformizer q).irreducible.maximalIdeal_eq

/-- F2: a point of the complex line is a prime divisor. At each point `p`, the only prime ideal of height one of the local ring is the maximal ideal, the ideal of the point `p`. -/
theorem complexLine_isPrimeDivisorGerm_iff (p : complexLineComplexSpace.toLocallyRingedSpace)
    (q : Ideal (complexLineComplexSpace.toLocallyRingedSpace.presheaf.stalk p)) :
    complexLineComplexSpace.IsPrimeDivisorGerm p q ↔ q = IsLocalRing.maximalIdeal _ := by
  change q.IsPrime ∧ q.height = 1 ↔ _
  constructor
  · rintro ⟨hq, hq1⟩
    refine IsLocalRing.eq_maximalIdeal (hq.isMaximal fun hbot => ?_)
    rw [hbot, Ideal.height_bot] at hq1
    exact zero_ne_one hq1
  · rintro hq
    rw [hq]
    refine ⟨inferInstance, ?_⟩
    have h := IsLocalRing.maximalIdeal_height_eq_ringKrullDim
      (R := complexLineComplexSpace.toLocallyRingedSpace.presheaf.stalk p)
    rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at h
    exact_mod_cast h

/-- F3: the negative of the divisor of `z - p` is not effective, because the uniformizer at `p` is not a unit. -/
theorem not_isEffective_neg_lineDivisor (p : complexLineComplexSpace.toLocallyRingedSpace) :
    ¬ (-lineDivisor p).IsEffective := by
  intro h
  obtain ⟨a, ha⟩ := h p
  rw [CartierDivisor.germ_neg, germ_lineDivisor_self] at ha
  have h1 : CartierGerm.mk (⟨_, nonZeroDivisorGerms_lineFunction p p⟩ * a) = 1 := by
    rw [map_mul, ← ha]
    exact mul_inv_cancel (G := complexLineComplexSpace.CartierGerm p) _
  rw [CartierGerm.mk_eq_one_iff] at h1
  exact (isUnit_germ_lineFunction_iff p p).mp (isUnit_of_mul_isUnit_left h1) rfl

end MinimalModel
