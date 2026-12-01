/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.HeightOneDVR
import MinimalModel.Kahler.ComplexSpaceNoetherian
import MinimalModel.Kahler.ComplexSpacePoints
import MinimalModel.Kahler.ComplexWeilDivisor

/-!
# The local Weil divisor of a Cartier divisor at a normal point

This file is the third part of layer 2 (divisors) of the vocabulary of route R9 (the Kähler setting). It gives the map from Cartier divisors to Weil divisors near a normal point of a reduced complex space, read in the local ring. It does not state S59 `KahlerThreefoldMMP` (Höring-Peternell).

Let `x` be a normal point of a reduced complex space `X`. The local ring `𝓞_x` is a noetherian (`ReducedComplexSpace.isNoetherianRing_stalk`) integrally closed domain. So its localization at a prime ideal of height one is a discrete valuation ring, and the order `CartierDivisor.orderAt` of `MinimalModel/Kahler/ComplexWeilDivisor.lean` is defined along each such ideal. A Cartier divisor has a local equation `a / b` at `x`, and its order is zero along the ideals that contain neither `a` nor `b`. There are only finitely many ideals of height one that contain `a` or `b`. So the orders form a finite sum of prime ideals of height one, the local Weil divisor of `D` at `x` (Hartshorne, Algebraic geometry, II.6.11, for schemes).

* `ReducedComplexSpace.PrimeDivisorGerm X x`: the prime ideals of height one of `𝓞_x`. Each irreducible component of the germ at `x` of a prime divisor through `x` gives one of them.
* `ReducedComplexSpace.IsNormalAt.isDiscreteValuationRing`: at a normal point, the localization at such an ideal is a discrete valuation ring.
* `ReducedComplexSpace.CartierDivisor.normalOrderAt`: the order of a Cartier divisor along such an ideal at a normal point.
* `ReducedComplexSpace.CartierDivisor.finite_normalOrderAt_ne_zero`: only finitely many of these orders are not zero.
* `ReducedComplexSpace.CartierDivisor.localWeil`: the local Weil divisor at a normal point, as an additive map from Cartier divisors to the finitely supported functions on `PrimeDivisorGerm X x`. It is effective for an effective divisor (`CartierDivisor.IsEffective.localWeil_nonneg`) and zero at a point outside the support (`CartierDivisor.localWeil_eq_zero`).

The global map from Cartier divisors to the Weil divisors of `MinimalModel/Kahler/ComplexWeilDivisor.lean` needs more: a prime divisor `Z` through `x` must give the prime ideals of the irreducible components of its germ at `x`, and the order along `Z` must not depend on the point and the component. This is the local theory of the irreducible components of analytic germs, and Mathlib does not have it. So the global map is not defined here.

The checks F2 and F3 are in `MinimalModel/Fidelity/ComplexLocalWeil.lean`.
-/

open TopologicalSpace CategoryTheory Opposite AlgebraicGeometry IsDedekindDomain

noncomputable section

namespace MinimalModel

namespace ReducedComplexSpace

variable {X : ReducedComplexSpace} {x : X.toLocallyRingedSpace}

section Valuation

variable [IsDomain (X.toLocallyRingedSpace.presheaf.stalk x)]
  (p : Ideal (X.toLocallyRingedSpace.presheaf.stalk x)) [p.IsPrime]
  [IsDiscreteValuationRing (Localization.AtPrime p)]

/-- The valuation given by `p` of a germ is one exactly when the germ is not in `p`. -/
theorem primeValuation_eq_one_iff (a : X.toLocallyRingedSpace.presheaf.stalk x) :
    primeValuation p a = 1 ↔ a ∉ p := by
  change (primeDivisorPoint p).intValuation _ = 1 ↔ _
  rw [HeightOneSpectrum.intValuation_eq_one_iff]
  exact not_congr (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p a)

/-- The order map on the class of a unit `u` of the meromorphic germs is the valuation of `u`. -/
theorem coe_orderHom_mk' (u : (X.MeromorphicGerm x)ˣ) :
    ((orderHom p (QuotientGroup.mk u) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
      meromorphicValuation p u := by
  simp only [orderHom, QuotientGroup.lift_mk, MonoidHom.coe_comp, Function.comp_apply,
    MulEquiv.coe_toMonoidHom, WithZero.coe_unitsWithZeroEquiv_eq_units_val, Units.coe_map]
  rfl

/-- The order of a Cartier divisor along `p` is zero when the local equation is `a / b` with `a` and `b` not in `p`. -/
theorem CartierDivisor.orderAt_eq_zero_of_not_mem (D : X.CartierDivisor)
    (u : (X.MeromorphicGerm x)ˣ) (hu : QuotientGroup.mk u = D.germ x)
    (a : X.toLocallyRingedSpace.presheaf.stalk x) (b : nonZeroDivisors _)
    (hab : IsLocalization.mk' (X.MeromorphicGerm x) a b = u) (ha : a ∉ p)
    (hb : (b : X.toLocallyRingedSpace.presheaf.stalk x) ∉ p) :
    D.orderAt p = 0 := by
  have h1 : meromorphicValuation p u = 1 := by
    have h := congrArg (meromorphicValuation p) (IsLocalization.mk'_spec (X.MeromorphicGerm x) a b)
    rw [hab, map_mul, meromorphicValuation_algebraMap, meromorphicValuation_algebraMap,
      (primeValuation_eq_one_iff p _).2 ha, (primeValuation_eq_one_iff p _).2 hb, mul_one] at h
    exact h
  have h2 : orderHom p (D.germ x) = 1 := by
    rw [← hu]
    exact WithZero.coe_inj.1 ((coe_orderHom_mk' p u).trans h1)
  simp [CartierDivisor.orderAt, h2]

end Valuation

variable (X x) in
/-- The prime ideals of height one of the local ring at `x`: the prime divisors through `x`, read in the local ring. -/
abbrev PrimeDivisorGerm : Type :=
  {p : Ideal (X.toLocallyRingedSpace.presheaf.stalk x) // X.IsPrimeDivisorGerm x p}

/-- At a normal point, the localization of the local ring at a prime ideal of height one is a discrete valuation ring. -/
theorem IsNormalAt.isDiscreteValuationRing [IsDomain (X.toLocallyRingedSpace.presheaf.stalk x)]
    (hx : X.IsNormalAt x) (p : X.PrimeDivisorGerm x) [p.1.IsPrime] :
    IsDiscreteValuationRing (Localization.AtPrime p.1) := by
  have := hx.2
  exact isDiscreteValuationRing_localization_of_height_eq_one p.1 p.2.2

/-- The order of a Cartier divisor along a prime ideal of height one of the local ring at a normal point. -/
def CartierDivisor.normalOrderAt (hx : X.IsNormalAt x) (D : X.CartierDivisor)
    (p : X.PrimeDivisorGerm x) : ℤ :=
  haveI := hx.1
  haveI := p.2.1
  haveI := hx.isDiscreteValuationRing p
  D.orderAt p.1

/-- The order at a normal point is additive. -/
theorem CartierDivisor.normalOrderAt_add (hx : X.IsNormalAt x) (D E : X.CartierDivisor)
    (p : X.PrimeDivisorGerm x) :
    (D + E).normalOrderAt hx p = D.normalOrderAt hx p + E.normalOrderAt hx p :=
  have := hx.1
  have := p.2.1
  have := hx.isDiscreteValuationRing p
  CartierDivisor.orderAt_add p.1 D E

/-- At a normal point, a Cartier divisor has a nonzero order along only finitely many prime ideals of height one. -/
theorem CartierDivisor.finite_normalOrderAt_ne_zero (hx : X.IsNormalAt x) (D : X.CartierDivisor) :
    {p : X.PrimeDivisorGerm x | D.normalOrderAt hx p ≠ 0}.Finite := by
  have := hx.1
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (D.germ x)
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective
    (nonZeroDivisors (X.toLocallyRingedSpace.presheaf.stalk x)) (u : X.MeromorphicGerm x)
  have ha : a ≠ 0 := by
    rintro rfl
    dsimp only at hab
    rw [IsLocalization.mk'_zero] at hab
    exact u.ne_zero hab.symm
  have hfin := (Ideal.finite_setOf_height_eq_one_of_mem (mem_nonZeroDivisors_of_ne_zero ha)).union
    (Ideal.finite_setOf_height_eq_one_of_mem b.2)
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  intro p hp
  by_contra hp'
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, not_or, not_and] at hp'
  have := p.2.1
  have := hx.isDiscreteValuationRing p
  exact hp (CartierDivisor.orderAt_eq_zero_of_not_mem p.1 D u hu a b hab
    (hp'.1 p.2.1 p.2.2) (hp'.2 p.2.1 p.2.2))

/-- The local Weil divisor of a Cartier divisor at a normal point: the finite sum of the prime ideals of height one of the local ring, with the orders of the divisor as coefficients. -/
def CartierDivisor.localWeil (hx : X.IsNormalAt x) :
    X.CartierDivisor →+ (X.PrimeDivisorGerm x →₀ ℤ) where
  toFun D := Finsupp.ofSupportFinite (D.normalOrderAt hx) (D.finite_normalOrderAt_ne_zero hx)
  map_zero' := by
    ext p
    have := hx.1
    have := p.2.1
    have := hx.isDiscreteValuationRing p
    exact CartierDivisor.orderAt_zero p.1
  map_add' D E := by
    ext p
    exact CartierDivisor.normalOrderAt_add hx D E p

/-- The coefficient of the local Weil divisor along `p` is the order along `p`. -/
theorem CartierDivisor.localWeil_apply (hx : X.IsNormalAt x) (D : X.CartierDivisor)
    (p : X.PrimeDivisorGerm x) : D.localWeil hx p = D.normalOrderAt hx p :=
  rfl

/-- The local Weil divisor of an effective Cartier divisor is effective. -/
theorem CartierDivisor.IsEffective.localWeil_nonneg (hx : X.IsNormalAt x) {D : X.CartierDivisor}
    (hD : D.IsEffective) (p : X.PrimeDivisorGerm x) : 0 ≤ D.localWeil hx p :=
  have := hx.1
  have := p.2.1
  have := hx.isDiscreteValuationRing p
  hD.orderAt_nonneg p.1

/-- The local Weil divisor at a point outside the support is zero. -/
theorem CartierDivisor.localWeil_eq_zero (hx : X.IsNormalAt x) {D : X.CartierDivisor}
    (hD : D.germ x = 1) : D.localWeil hx = 0 := by
  ext p
  have := hx.1
  have := p.2.1
  have := hx.isDiscreteValuationRing p
  exact CartierDivisor.orderAt_eq_zero p.1 hD

end ReducedComplexSpace

end MinimalModel
