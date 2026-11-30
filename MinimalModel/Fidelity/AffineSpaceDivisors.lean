/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectiveSpace
import MinimalModel.Fidelity.AffinePlaneDivisors

/-!
# Prime divisors of the affine space

This file studies the prime divisors of the affine space `𝔸ⁿ = Spec k[T₀, ..., Tₙ₋₁]` over a field `k`. The method is the method of `MinimalModel/Fidelity/AffinePlaneDivisors.lean` for `𝔸²`. The ring `k[T₀, ..., Tₙ₋₁]` is a unique factorization domain, so the prime ideals of height one are the principal ideals of the prime polynomials.

* Each prime divisor `Q` of `𝔸ⁿ` is the divisor of a polynomial `AffSpace.gen Q` that generates its prime ideal (`MinimalModel.AffSpace.isDivOn_algebraMap`).
* Each prime polynomial `p` gives a prime divisor of `𝔸ⁿ` with the prime ideal `(p)` (`MinimalModel.AffSpace.primeDivisorOf`).
* Let `y` be a point of `𝔸ⁿ`, and let `f` be a rational function with no pole along the prime divisors through `y`. Then `f` is regular at `y` (`MinimalModel.AffSpace.mem_stalkSubring_of_forall`). Write `f = a / b` with `a` and `b` coprime. A prime factor of `b` in the prime ideal of `y` gives a prime divisor through `y` along which `f` has a pole.
-/

universe u

open AlgebraicGeometry CategoryTheory Order MvPolynomial

noncomputable section

namespace MinimalModel

namespace AffSpace

variable (k : Type u) [Field k] (n : ℕ)

/-- The map from `k[T₀, ..., Tₙ₋₁]` to the global sections of the affine space. -/
def toΓ : SpaceRing k n →+* Γ((affineSpace k n).toScheme, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (SpaceRing k n))).inv.hom

variable {k n} in
/-- A point of the affine space, seen as a prime ideal of `k[T₀, ..., Tₙ₋₁]`. -/
def toPrime (Q : (affineSpace k n).toScheme) : PrimeSpectrum (SpaceRing k n) := Q

instance : Algebra (SpaceRing k n) (FF (affineSpace k n)) :=
  (((affineSpace k n).toScheme.presheaf.germ ⊤ (genericPoint (affineSpace k n).toScheme)
    trivial).hom.comp (toΓ k n)).toAlgebra

instance : IsFractionRing (SpaceRing k n) (FF (affineSpace k n)) := by
  have : IsDomain (CommRingCat.of (SpaceRing k n)) := inferInstanceAs (IsDomain (SpaceRing k n))
  exact functionField_isFractionRing_of_affine (CommRingCat.of (SpaceRing k n))

instance : IsScalarTower k (SpaceRing k n) (FF (affineSpace k n)) := by
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  have h : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (affineSpace k n).str.appTop =
      CommRingCat.ofHom (algebraMap k (SpaceRing k n)) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (SpaceRing k n))).inv :=
    (Scheme.ΓSpecIso_inv_naturality _).symm
  exact congrArg (fun f => ((affineSpace k n).toScheme.presheaf.germ ⊤
    (genericPoint (affineSpace k n).toScheme) trivial).hom (f.hom c)) h

instance (Q : (affineSpace k n).toScheme) :
    Algebra (SpaceRing k n) ((affineSpace k n).toScheme.presheaf.stalk Q) :=
  (((affineSpace k n).toScheme.presheaf.germ ⊤ Q trivial).hom.comp (toΓ k n)).toAlgebra

instance (Q : (affineSpace k n).toScheme) :
    IsLocalization.AtPrime ((affineSpace k n).toScheme.presheaf.stalk Q) (toPrime Q).asIdeal :=
  StructureSheaf.IsLocalization.to_stalk (SpaceRing k n) (toPrime Q)

instance (Q : (affineSpace k n).toScheme) :
    IsScalarTower (SpaceRing k n) ((affineSpace k n).toScheme.presheaf.stalk Q)
      (FF (affineSpace k n)) := by
  refine IsScalarTower.of_algebraMap_eq fun r => ?_
  exact (congrArg (fun f => f.hom (toΓ k n r))
    ((affineSpace k n).toScheme.presheaf.germ_stalkSpecializes (U := ⊤) (y := Q) trivial
      (show genericPoint (affineSpace k n).toScheme ⤳ Q from
        (genericPoint_spec (affineSpace k n).toScheme).specializes trivial))).symm

variable {k n}

/-- A nonzero polynomial is a nonzero rational function on the affine space. -/
theorem algebraMap_ne_zero {a : SpaceRing k n} (ha : a ≠ 0) :
    algebraMap (SpaceRing k n) (FF (affineSpace k n)) a ≠ 0 := by
  rwa [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (SpaceRing k n) _)]

/-- A polynomial is regular at each point of the affine space. -/
theorem algebraMap_mem_stalkSubring (Q : (affineSpace k n).toScheme) (a : SpaceRing k n) :
    algebraMap (SpaceRing k n) (FF (affineSpace k n)) a ∈ stalkSubring Q :=
  ⟨algebraMap (SpaceRing k n) ((affineSpace k n).toScheme.presheaf.stalk Q) a,
    (IsScalarTower.algebraMap_apply (SpaceRing k n)
      ((affineSpace k n).toScheme.presheaf.stalk Q) (FF (affineSpace k n)) a).symm⟩

/-- The order of a nonzero polynomial along a prime divisor is not negative. -/
theorem ordAt_algebraMap_nonneg (Q : PrimeDivisor (affineSpace k n)) {a : SpaceRing k n}
    (ha : a ≠ 0) : 0 ≤ ordAt (algebraMap (SpaceRing k n) (FF (affineSpace k n)) a) Q :=
  (mem_stalkSubring_iff Q (algebraMap_ne_zero ha)).mp (algebraMap_mem_stalkSubring Q.1 a)

/-- The order of a polynomial along a prime divisor `Q` is zero when the polynomial is not in the prime ideal of `Q`. -/
theorem ordAt_algebraMap_of_notMem {Q : PrimeDivisor (affineSpace k n)} {a : SpaceRing k n}
    (ha : a ∉ (toPrime Q.1).asIdeal) :
    ordAt (algebraMap (SpaceRing k n) (FF (affineSpace k n)) a) Q = 0 := by
  have := isDiscreteValuationRing_stalk Q
  have ha0 : a ≠ 0 := fun h => ha (h ▸ Ideal.zero_mem _)
  have hu : IsUnit (algebraMap (SpaceRing k n) ((affineSpace k n).toScheme.presheaf.stalk Q.1) a) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff
      (S := (affineSpace k n).toScheme.presheaf.stalk Q.1) (toPrime Q.1).asIdeal a).mpr ha
  unfold ordAt
  rw [Scheme.ord_eq_iff Q.2 (algebraMap_ne_zero ha0)]
  change Ring.ordFrac ((affineSpace k n).toScheme.presheaf.stalk Q.1)
    (algebraMap (SpaceRing k n) (FF (affineSpace k n)) a) = _
  rw [IsScalarTower.algebraMap_apply (SpaceRing k n)
    ((affineSpace k n).toScheme.presheaf.stalk Q.1), Ring.ordFrac_of_isUnit hu]
  rfl

/-- The prime ideal of a prime divisor of the affine space has height one. -/
theorem height_toPrime (Q : PrimeDivisor (affineSpace k n)) :
    (toPrime Q.1).asIdeal.height = 1 :=
  (idealHeight_eq_coheight (CommRingCat.of (SpaceRing k n)) Q.1).trans Q.2

/-- A generator of the prime ideal of a prime divisor is not zero. -/
theorem ne_zero_of_span_eq {Q : PrimeDivisor (affineSpace k n)} {p : SpaceRing k n}
    (h : Ideal.span {p} = (toPrime Q.1).asIdeal) : p ≠ 0 := by
  rintro rfl
  have h1 := height_toPrime Q
  rw [← h, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.height_bot] at h1
  exact zero_ne_one h1

/-- The order of a generator of the prime ideal of a prime divisor `Q` along `Q` is one. -/
theorem ordAt_algebraMap_of_span_eq {Q : PrimeDivisor (affineSpace k n)} {p : SpaceRing k n}
    (h : Ideal.span {p} = (toPrime Q.1).asIdeal) :
    ordAt (algebraMap (SpaceRing k n) (FF (affineSpace k n)) p) Q = 1 := by
  have := isDiscreteValuationRing_stalk Q
  have hp0 := ne_zero_of_span_eq h
  have hirr : Irreducible
      (algebraMap (SpaceRing k n) ((affineSpace k n).toScheme.presheaf.stalk Q.1) p) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal (toPrime Q.1).asIdeal
        ((affineSpace k n).toScheme.presheaf.stalk Q.1),
      ← h, Ideal.map_span, Set.image_singleton]
  unfold ordAt
  rw [Scheme.ord_eq_iff Q.2 (algebraMap_ne_zero hp0)]
  change Ring.ordFrac ((affineSpace k n).toScheme.presheaf.stalk Q.1)
    (algebraMap (SpaceRing k n) (FF (affineSpace k n)) p) = _
  rw [IsScalarTower.algebraMap_apply (SpaceRing k n)
    ((affineSpace k n).toScheme.presheaf.stalk Q.1), Ring.ordFrac_irreducible hirr]
  rfl

/-- A generator of the prime ideal of a prime divisor `Q` is not in the prime ideal of another prime divisor. -/
theorem notMem_of_span_eq {Q Q' : PrimeDivisor (affineSpace k n)} {p : SpaceRing k n}
    (h : Ideal.span {p} = (toPrime Q.1).asIdeal) (hQ : Q' ≠ Q) :
    p ∉ (toPrime Q'.1).asIdeal := by
  intro hp
  have hle : (toPrime Q.1).asIdeal ≤ (toPrime Q'.1).asIdeal := by
    rw [← h, Ideal.span_singleton_le_iff_mem]
    exact hp
  exact hQ (PrimeDivisor.eq_of_specializes
    ((PrimeSpectrum.le_iff_specializes (toPrime Q.1) (toPrime Q'.1)).mp hle)).symm

/-- A generator `p` of the prime ideal of a prime divisor `Q` has the divisor `Q` on the affine space. -/
theorem isDivOn_algebraMap {Q : PrimeDivisor (affineSpace k n)} {p : SpaceRing k n}
    (h : Ideal.span {p} = (toPrime Q.1).asIdeal) :
    IsDivOn (Finsupp.single Q 1) (algebraMap (SpaceRing k n) (FF (affineSpace k n)) p)
      Set.univ := by
  classical
  refine ⟨algebraMap_ne_zero (ne_zero_of_span_eq h), fun Q' _ => ?_⟩
  rw [Finsupp.single_apply]
  split_ifs with hQ
  · rw [← hQ, ordAt_algebraMap_of_span_eq h]
  · rw [ordAt_algebraMap_of_notMem (notMem_of_span_eq h (Ne.symm hQ))]

/-- The prime ideal of a prime divisor of the affine space is principal, because `k[T₀, ..., Tₙ₋₁]` is a unique factorization domain. -/
theorem isPrincipal_toPrime (Q : PrimeDivisor (affineSpace k n)) :
    (toPrime Q.1).asIdeal.IsPrincipal :=
  have := (toPrime Q.1).isPrime
  UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (height_toPrime Q)

/-- A generator of the prime ideal of a prime divisor `Q` of the affine space. -/
def gen (Q : PrimeDivisor (affineSpace k n)) : SpaceRing k n :=
  have := isPrincipal_toPrime Q
  Submodule.IsPrincipal.generator (toPrime Q.1).asIdeal

/-- The polynomial `gen Q` generates the prime ideal of `Q`. -/
theorem span_gen (Q : PrimeDivisor (affineSpace k n)) :
    Ideal.span {gen Q} = (toPrime Q.1).asIdeal :=
  have := isPrincipal_toPrime Q
  Ideal.span_singleton_generator _

/-- The point of the affine space with the prime ideal `(p)` of a prime polynomial `p`. -/
def spanPoint {p : SpaceRing k n} (hp : Prime p) : (affineSpace k n).toScheme :=
  (⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).mpr hp⟩ :
    PrimeSpectrum (SpaceRing k n))

/-- The point `spanPoint hp` has coheight one, because the ideal `(p)` has height one. -/
theorem coheight_spanPoint {p : SpaceRing k n} (hp : Prime p) : coheight (spanPoint hp) = 1 := by
  have h := idealHeight_eq_coheight (CommRingCat.of (SpaceRing k n)) (spanPoint hp)
  have h1 : (Ideal.span {p} : Ideal (SpaceRing k n)).height = 1 :=
    Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hp.ne_zero) hp.not_isUnit
  exact h.symm.trans h1

/-- The prime divisor of the affine space with the prime ideal `(p)` of a prime polynomial `p`. -/
def primeDivisorOf {p : SpaceRing k n} (hp : Prime p) : PrimeDivisor (affineSpace k n) :=
  ⟨spanPoint hp, coheight_spanPoint hp⟩

/-- The prime ideal of `primeDivisorOf hp` is `(p)`. -/
theorem toPrime_primeDivisorOf {p : SpaceRing k n} (hp : Prime p) :
    (toPrime (primeDivisorOf hp).1).asIdeal = Ideal.span {p} :=
  rfl

variable (k n) in
/-- The prime divisor `Tₗ = 0` of the affine space. -/
def coordDivisor (l : Fin n) : PrimeDivisor (affineSpace k n) :=
  primeDivisorOf (X_prime (R := k) (i := l))

/-! ## Rational functions with no pole near a point -/

/-- A nonzero polynomial in a prime ideal `p` has a prime factor in `p`. -/
theorem exists_prime_dvd_mem {p : Ideal (SpaceRing k n)} [p.IsPrime] {b : SpaceRing k n}
    (hb : b ≠ 0) (hbp : b ∈ p) : ∃ q, Prime q ∧ q ∣ b ∧ q ∈ p := by
  classical
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hb
  have hprod : (UniqueFactorizationMonoid.factors b).prod ∈ p := by
    have : (UniqueFactorizationMonoid.factors b).prod = b * ↑u⁻¹ := by
      calc (UniqueFactorizationMonoid.factors b).prod
          = (UniqueFactorizationMonoid.factors b).prod * ↑u * ↑u⁻¹ := by
            rw [mul_assoc, Units.mul_inv, mul_one]
        _ = b * ↑u⁻¹ := by rw [hu]
    rw [this]
    exact p.mul_mem_right _ hbp
  obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem ‹p.IsPrime› _).mp hprod
  exact ⟨q, UniqueFactorizationMonoid.prime_of_factor q hq,
    UniqueFactorizationMonoid.dvd_of_mem_factors hq, hqp⟩

/-- Let `y` be a point of the affine space, and let `f` be a rational function with no pole along the prime divisors through `y`. Then `f` is regular at `y`. Write `f = a / b` with `a` and `b` coprime. When `b` is in the prime ideal of `y`, a prime factor `q` of `b` in this ideal gives the prime divisor `(q)` through `y`, and `f` has a pole along it. -/
theorem mem_stalkSubring_of_forall (y : (affineSpace k n).toScheme) {f : FF (affineSpace k n)}
    (h : ∀ Q : PrimeDivisor (affineSpace k n), Q.1 ⤳ y → f ≠ 0 → 0 ≤ ordAt f Q) :
    f ∈ stalkSubring y := by
  by_cases hf : f = 0
  · rw [hf]
    exact Subring.zero_mem _
  let a := IsFractionRing.num (SpaceRing k n) f
  let b := IsFractionRing.den (SpaceRing k n) f
  have hb0 : (b : SpaceRing k n) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hfab : f = algebraMap _ (FF (affineSpace k n)) a / algebraMap _ _ (b : SpaceRing k n) :=
    (IsFractionRing.mk'_num_den' (SpaceRing k n) f).symm
  have ha0 : a ≠ 0 := by
    intro ha
    apply hf
    rw [hfab, ha, map_zero, zero_div]
  by_cases hby : (b : SpaceRing k n) ∈ (toPrime y).asIdeal
  · exfalso
    have := (toPrime y).isPrime
    obtain ⟨q, hq, hqb, hqy⟩ := exists_prime_dvd_mem hb0 hby
    let Q := primeDivisorOf hq
    have hQy : Q.1 ⤳ y := by
      refine (PrimeSpectrum.le_iff_specializes (toPrime Q.1) (toPrime y)).mp ?_
      change Ideal.span {q} ≤ (toPrime y).asIdeal
      rw [Ideal.span_singleton_le_iff_mem]
      exact hqy
    have hspan : Ideal.span {q} = (toPrime Q.1).asIdeal := rfl
    have hqa : a ∉ (toPrime Q.1).asIdeal := by
      rw [← hspan, Ideal.mem_span_singleton]
      intro hqa
      exact hq.not_isUnit (IsFractionRing.num_den_reduced (SpaceRing k n) f hqa hqb)
    obtain ⟨c, hc⟩ := hqb
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hc
      exact hb0 hc
    have hord := h Q hQy hf
    rw [hfab, div_eq_mul_inv, ordAt_mul (algebraMap_ne_zero ha0)
      (inv_ne_zero (algebraMap_ne_zero hb0)), ← zpow_neg_one, ordAt_zpow (algebraMap_ne_zero hb0),
      ordAt_algebraMap_of_notMem hqa, hc, map_mul,
      ordAt_mul (algebraMap_ne_zero hq.ne_zero) (algebraMap_ne_zero hc0),
      ordAt_algebraMap_of_span_eq hspan] at hord
    have := ordAt_algebraMap_nonneg Q hc0
    omega
  · let s : (affineSpace k n).toScheme.presheaf.stalk y :=
      IsLocalization.mk' _ a (⟨b, hby⟩ : (toPrime y).asIdeal.primeCompl)
    refine ⟨s, ?_⟩
    rw [hfab, eq_div_iff (algebraMap_ne_zero hb0)]
    have hs := IsLocalization.mk'_spec ((affineSpace k n).toScheme.presheaf.stalk y) a
      (⟨b, hby⟩ : (toPrime y).asIdeal.primeCompl)
    have := congrArg (algebraMap _ (FF (affineSpace k n))) hs
    rwa [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this

end AffSpace

end MinimalModel
