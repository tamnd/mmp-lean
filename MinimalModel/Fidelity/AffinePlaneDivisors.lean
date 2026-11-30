/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectivePlane
import MinimalModel.Fidelity.Places
import MinimalModel.ForMathlib.MvPolynomialHomogeneous

/-!
# Prime divisors of the affine plane

This file studies the prime divisors of the affine plane `𝔸² = Spec k[T₀, T₁]` over a field `k`. The ring `k[T₀, T₁]` is a unique factorization domain, so the prime ideals of height one are the principal ideals of the prime polynomials.

* Two prime divisors of a normal variety are equal when the point of the first specializes to the point of the second (`MinimalModel.PrimeDivisor.eq_of_specializes`).
* Each prime divisor `Q` of `𝔸²` is the divisor of a polynomial `planeGen Q` that generates its prime ideal (`MinimalModel.isDivOn_algebraMap_plane`).
* Each prime polynomial `p` gives a prime divisor of `𝔸²` with the prime ideal `(p)` (`MinimalModel.primeDivisorOf`).
* Let `f` be a nonzero polynomial of total degree `d`. Then the order of `f (T₁ / T₀, 1 / T₀)` along the line `T₀ = 0` is `-d` (`MinimalModel.ordAt_aeval_inv_coordDivisor`). This is the order of `f` along the line at infinity of `ℙ²`.
-/

universe u

open AlgebraicGeometry CategoryTheory Order MvPolynomial

noncomputable section

namespace MinimalModel

section General

variable {k : Type u} [Field k] {X : NormalVariety k}

/-- Two prime divisors are equal when the point of the first specializes to the point of the second. Both points have coheight one, so neither point is strictly below the other. -/
theorem PrimeDivisor.eq_of_specializes {P P' : PrimeDivisor X} (h : P.1 ⤳ P'.1) : P = P' := by
  have hle : P'.1 ≤ P.1 := h
  by_cases hge : P.1 ≤ P'.1
  · exact Subtype.ext (h.antisymm hge).eq
  · have h1 := coheight_strictAnti (lt_of_le_not_ge hle hge) (by rw [P.2]; exact ENat.natCast_lt_top 1)
    rw [P.2, P'.2] at h1
    exact absurd h1 (lt_irrefl 1)

end General

section AffinePlane

variable (k : Type u) [Field k]

/-- The map from `k[T₀, T₁]` to the global sections of the affine plane. -/
def toPlaneΓ : PlaneRing k →+* Γ((affinePlane k).toScheme, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (PlaneRing k))).inv.hom

variable {k} in
/-- A point of the affine plane, seen as a prime ideal of `k[T₀, T₁]`. -/
def toPlanePrime (Q : (affinePlane k).toScheme) : PrimeSpectrum (PlaneRing k) := Q

instance : Algebra (PlaneRing k) (FF (affinePlane k)) :=
  (((affinePlane k).toScheme.presheaf.germ ⊤ (genericPoint (affinePlane k).toScheme) trivial).hom.comp
    (toPlaneΓ k)).toAlgebra

instance : IsFractionRing (PlaneRing k) (FF (affinePlane k)) := by
  have : IsDomain (CommRingCat.of (PlaneRing k)) := inferInstanceAs (IsDomain (PlaneRing k))
  exact functionField_isFractionRing_of_affine (CommRingCat.of (PlaneRing k))

instance : IsScalarTower k (PlaneRing k) (FF (affinePlane k)) := by
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  have h : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (affinePlane k).str.appTop =
      CommRingCat.ofHom (algebraMap k (PlaneRing k)) ≫ (Scheme.ΓSpecIso (CommRingCat.of (PlaneRing k))).inv :=
    (Scheme.ΓSpecIso_inv_naturality _).symm
  exact congrArg (fun f => ((affinePlane k).toScheme.presheaf.germ ⊤
    (genericPoint (affinePlane k).toScheme) trivial).hom (f.hom c)) h

instance (Q : (affinePlane k).toScheme) :
    Algebra (PlaneRing k) ((affinePlane k).toScheme.presheaf.stalk Q) :=
  (((affinePlane k).toScheme.presheaf.germ ⊤ Q trivial).hom.comp (toPlaneΓ k)).toAlgebra

instance (Q : (affinePlane k).toScheme) :
    IsLocalization.AtPrime ((affinePlane k).toScheme.presheaf.stalk Q) (toPlanePrime Q).asIdeal :=
  StructureSheaf.IsLocalization.to_stalk (PlaneRing k) (toPlanePrime Q)

instance (Q : (affinePlane k).toScheme) :
    IsScalarTower (PlaneRing k) ((affinePlane k).toScheme.presheaf.stalk Q) (FF (affinePlane k)) := by
  refine IsScalarTower.of_algebraMap_eq fun r => ?_
  exact (congrArg (fun f => f.hom (toPlaneΓ k r))
    ((affinePlane k).toScheme.presheaf.germ_stalkSpecializes (U := ⊤) (y := Q) trivial
      (show genericPoint (affinePlane k).toScheme ⤳ Q from
        (genericPoint_spec (affinePlane k).toScheme).specializes trivial))).symm

variable {k}

/-- A nonzero polynomial is a nonzero rational function on the affine plane. -/
theorem algebraMap_plane_ne_zero {a : PlaneRing k} (ha : a ≠ 0) :
    algebraMap (PlaneRing k) (FF (affinePlane k)) a ≠ 0 := by
  rwa [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (PlaneRing k) _)]

/-- The order of a polynomial along a prime divisor `Q` is zero when the polynomial is not in the prime ideal of `Q`. -/
theorem ordAt_algebraMap_plane_of_notMem {Q : PrimeDivisor (affinePlane k)} {a : PlaneRing k}
    (ha : a ∉ (toPlanePrime Q.1).asIdeal) :
    ordAt (algebraMap (PlaneRing k) (FF (affinePlane k)) a) Q = 0 := by
  have := isDiscreteValuationRing_stalk Q
  have ha0 : a ≠ 0 := fun h => ha (h ▸ Ideal.zero_mem _)
  have hu : IsUnit (algebraMap (PlaneRing k) ((affinePlane k).toScheme.presheaf.stalk Q.1) a) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (S := (affinePlane k).toScheme.presheaf.stalk Q.1)
      (toPlanePrime Q.1).asIdeal a).mpr ha
  unfold ordAt
  rw [Scheme.ord_eq_iff Q.2 (algebraMap_plane_ne_zero ha0)]
  change Ring.ordFrac ((affinePlane k).toScheme.presheaf.stalk Q.1)
    (algebraMap (PlaneRing k) (FF (affinePlane k)) a) = _
  rw [IsScalarTower.algebraMap_apply (PlaneRing k) ((affinePlane k).toScheme.presheaf.stalk Q.1),
    Ring.ordFrac_of_isUnit hu]
  rfl

/-- The prime ideal of a prime divisor of the affine plane has height one. -/
theorem height_toPlanePrime (Q : PrimeDivisor (affinePlane k)) :
    (toPlanePrime Q.1).asIdeal.height = 1 :=
  (idealHeight_eq_coheight (CommRingCat.of (PlaneRing k)) Q.1).trans Q.2

/-- A generator of the prime ideal of a prime divisor is not zero. -/
theorem ne_zero_of_span_eq {Q : PrimeDivisor (affinePlane k)} {p : PlaneRing k}
    (h : Ideal.span {p} = (toPlanePrime Q.1).asIdeal) : p ≠ 0 := by
  rintro rfl
  have h1 := height_toPlanePrime Q
  rw [← h, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.height_bot] at h1
  exact zero_ne_one h1

/-- The order of a generator of the prime ideal of a prime divisor `Q` along `Q` is one. -/
theorem ordAt_algebraMap_plane_of_span_eq {Q : PrimeDivisor (affinePlane k)} {p : PlaneRing k}
    (h : Ideal.span {p} = (toPlanePrime Q.1).asIdeal) :
    ordAt (algebraMap (PlaneRing k) (FF (affinePlane k)) p) Q = 1 := by
  have := isDiscreteValuationRing_stalk Q
  have hp0 := ne_zero_of_span_eq h
  have hirr : Irreducible
      (algebraMap (PlaneRing k) ((affinePlane k).toScheme.presheaf.stalk Q.1) p) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal (toPlanePrime Q.1).asIdeal
        ((affinePlane k).toScheme.presheaf.stalk Q.1),
      ← h, Ideal.map_span, Set.image_singleton]
  unfold ordAt
  rw [Scheme.ord_eq_iff Q.2 (algebraMap_plane_ne_zero hp0)]
  change Ring.ordFrac ((affinePlane k).toScheme.presheaf.stalk Q.1)
    (algebraMap (PlaneRing k) (FF (affinePlane k)) p) = _
  rw [IsScalarTower.algebraMap_apply (PlaneRing k) ((affinePlane k).toScheme.presheaf.stalk Q.1),
    Ring.ordFrac_irreducible hirr]
  rfl

/-- A generator of the prime ideal of a prime divisor `Q` is not in the prime ideal of another prime divisor. -/
theorem notMem_of_span_eq {Q Q' : PrimeDivisor (affinePlane k)} {p : PlaneRing k}
    (h : Ideal.span {p} = (toPlanePrime Q.1).asIdeal) (hQ : Q' ≠ Q) :
    p ∉ (toPlanePrime Q'.1).asIdeal := by
  intro hp
  have hle : (toPlanePrime Q.1).asIdeal ≤ (toPlanePrime Q'.1).asIdeal := by
    rw [← h, Ideal.span_singleton_le_iff_mem]
    exact hp
  exact hQ (PrimeDivisor.eq_of_specializes
    ((PrimeSpectrum.le_iff_specializes (toPlanePrime Q.1) (toPlanePrime Q'.1)).mp hle)).symm

/-- A generator `p` of the prime ideal of a prime divisor `Q` has the divisor `Q` on the affine plane. -/
theorem isDivOn_algebraMap_plane {Q : PrimeDivisor (affinePlane k)} {p : PlaneRing k}
    (h : Ideal.span {p} = (toPlanePrime Q.1).asIdeal) :
    IsDivOn (Finsupp.single Q 1) (algebraMap (PlaneRing k) (FF (affinePlane k)) p) Set.univ := by
  classical
  refine ⟨algebraMap_plane_ne_zero (ne_zero_of_span_eq h), fun Q' _ => ?_⟩
  rw [Finsupp.single_apply]
  split_ifs with hQ
  · rw [← hQ, ordAt_algebraMap_plane_of_span_eq h]
  · rw [ordAt_algebraMap_plane_of_notMem (notMem_of_span_eq h (Ne.symm hQ))]

/-- The prime ideal of a prime divisor of the affine plane is principal, because `k[T₀, T₁]` is a unique factorization domain. -/
theorem isPrincipal_toPlanePrime (Q : PrimeDivisor (affinePlane k)) :
    (toPlanePrime Q.1).asIdeal.IsPrincipal :=
  have := (toPlanePrime Q.1).isPrime
  UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (height_toPlanePrime Q)

/-- A generator of the prime ideal of a prime divisor `Q` of the affine plane. -/
def planeGen (Q : PrimeDivisor (affinePlane k)) : PlaneRing k :=
  have := isPrincipal_toPlanePrime Q
  Submodule.IsPrincipal.generator (toPlanePrime Q.1).asIdeal

/-- The polynomial `planeGen Q` generates the prime ideal of `Q`. -/
theorem span_planeGen (Q : PrimeDivisor (affinePlane k)) :
    Ideal.span {planeGen Q} = (toPlanePrime Q.1).asIdeal :=
  have := isPrincipal_toPlanePrime Q
  Ideal.span_singleton_generator _

/-- Two generators of the prime ideal of a prime divisor have the same total degree. -/
theorem totalDegree_planeGen {Q : PrimeDivisor (affinePlane k)} {p : PlaneRing k}
    (h : Ideal.span {p} = (toPlanePrime Q.1).asIdeal) : (planeGen Q).totalDegree = p.totalDegree :=
  totalDegree_eq_of_associated (Ideal.span_singleton_eq_span_singleton.mp ((span_planeGen Q).trans h.symm))

/-- The point of the affine plane with the prime ideal `(p)` of a prime polynomial `p`. -/
def spanPoint {p : PlaneRing k} (hp : Prime p) : (affinePlane k).toScheme :=
  (⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).mpr hp⟩ : PrimeSpectrum (PlaneRing k))

/-- The prime ideal of `spanPoint hp` is `(p)`. -/
theorem toPlanePrime_spanPoint {p : PlaneRing k} (hp : Prime p) :
    (toPlanePrime (spanPoint hp)).asIdeal = Ideal.span {p} :=
  rfl

/-- The point `spanPoint hp` has coheight one, because the ideal `(p)` has height one. -/
theorem coheight_spanPoint {p : PlaneRing k} (hp : Prime p) : coheight (spanPoint hp) = 1 := by
  have h := idealHeight_eq_coheight (CommRingCat.of (PlaneRing k)) (spanPoint hp)
  have h1 : (Ideal.span {p} : Ideal (PlaneRing k)).height = 1 :=
    Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hp.ne_zero) hp.not_isUnit
  exact h.symm.trans h1

/-- The prime divisor of the affine plane with the prime ideal `(p)` of a prime polynomial `p`. -/
def primeDivisorOf {p : PlaneRing k} (hp : Prime p) : PrimeDivisor (affinePlane k) :=
  ⟨spanPoint hp, coheight_spanPoint hp⟩

/-- The prime ideal of `primeDivisorOf hp` is `(p)`. -/
theorem toPlanePrime_primeDivisorOf {p : PlaneRing k} (hp : Prime p) :
    (toPlanePrime (primeDivisorOf hp).1).asIdeal = Ideal.span {p} :=
  rfl

variable (k) in
/-- The prime divisor `Tₗ = 0` of the affine plane. -/
def coordDivisor (l : Fin 2) : PrimeDivisor (affinePlane k) :=
  primeDivisorOf (X_prime (R := k) (i := l))

/-! ## The order along the line `T₀ = 0` -/

/-- Let `f` have total degree `d` and homogeneous components `fₙ`. This is the polynomial `∑ₙ T₀ ^ (d - n) fₙ (T₁, 1)`. It is `T₀ ^ d f (T₁ / T₀, 1 / T₀)`. -/
def flipPoly (f : PlaneRing k) : PlaneRing k :=
  ∑ n ∈ Finset.range (f.totalDegree + 1),
    X 0 ^ (f.totalDegree - n) * aeval ![X 1, 1] (homogeneousComponent n f)

/-- The polynomial `flipPoly f` of a nonzero polynomial `f` is not divisible by `T₀`. Put `T₀ = 0`: what remains is the leading form of `f` at `(T₁, 1)`, and this is not zero. -/
theorem flipPoly_notMem {f : PlaneRing k} (hf : f ≠ 0) :
    flipPoly f ∉ (toPlanePrime (coordDivisor k 0).1).asIdeal := by
  intro hm
  change flipPoly f ∈ Ideal.span {X 0} at hm
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hm
  let ρ : PlaneRing k →ₐ[k] Polynomial k := aeval ![0, Polynomial.X]
  have hρ : ∀ h : PlaneRing k, ρ (aeval ![X 1, 1] h) = aeval ![Polynomial.X, 1] h := by
    intro h
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext i
    fin_cases i <;> simp [ρ]
  have h0 : ρ (flipPoly f) = 0 := by
    rw [hr, map_mul]
    simp [ρ]
  rw [flipPoly, map_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, map_mul, map_pow,
    Nat.sub_self, pow_zero, one_mul, hρ] at h0
  · exact homogeneousComponent_totalDegree_ne_zero hf
      ((homogeneousComponent_isHomogeneous _ _).eq_zero_of_aeval_X_one h0)
  · intro n hn
    rw [map_mul, map_pow]
    have hn' : f.totalDegree - n ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hn)
    simp [ρ, zero_pow hn']

/-- Let `u = T₀` and `w = T₁`. Then `u ^ d f (w / u, 1 / u) = flipPoly f`, where `d` is the total degree of `f`. -/
theorem pow_mul_aeval_inv (f : PlaneRing k) :
    algebraMap (PlaneRing k) (FF (affinePlane k)) (X 0) ^ f.totalDegree *
      aeval ![algebraMap (PlaneRing k) (FF (affinePlane k)) (X 1) *
          (algebraMap (PlaneRing k) (FF (affinePlane k)) (X 0))⁻¹,
        (algebraMap (PlaneRing k) (FF (affinePlane k)) (X 0))⁻¹] f =
      algebraMap (PlaneRing k) (FF (affinePlane k)) (flipPoly f) := by
  set u := algebraMap (PlaneRing k) (FF (affinePlane k)) (X 0)
  set w := algebraMap (PlaneRing k) (FF (affinePlane k)) (X 1)
  have hu : u ≠ 0 := algebraMap_plane_ne_zero (X_ne_zero 0)
  have hv : ![w * u⁻¹, u⁻¹] = fun i => ![w, 1] i * u⁻¹ := by
    funext i
    fin_cases i <;> simp
  have hA : ∀ h : PlaneRing k, algebraMap (PlaneRing k) (FF (affinePlane k)) (aeval ![X 1, 1] h) =
      aeval ![w, 1] h := by
    intro h
    rw [← IsScalarTower.coe_toAlgHom' k (PlaneRing k) (FF (affinePlane k)), ← AlgHom.comp_apply,
      comp_aeval]
    congr 2
    funext i
    fin_cases i <;> simp [w]
  have hsum := congrArg (aeval ![w * u⁻¹, u⁻¹]) (sum_homogeneousComponent f)
  rw [← hsum, map_sum, Finset.mul_sum, flipPoly, map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnd : n ≤ f.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [hv, (homogeneousComponent_isHomogeneous n f).aeval_mul_const, map_mul, map_pow, hA,
    ← mul_assoc]
  congr 1
  rw [show u ^ f.totalDegree = u ^ (f.totalDegree - n) * u ^ n by
    rw [← pow_add, Nat.sub_add_cancel hnd], mul_assoc, ← mul_pow, mul_inv_cancel₀ hu, one_pow,
    mul_one]

/-- Let `f` be a nonzero polynomial of total degree `d`. Then `f (T₁ / T₀, 1 / T₀)` has order `-d` along the line `T₀ = 0`. -/
theorem ordAt_aeval_inv_coordDivisor {f : PlaneRing k} (hf : f ≠ 0) :
    ordAt (aeval ![algebraMap (PlaneRing k) (FF (affinePlane k)) (X 1) *
          (algebraMap (PlaneRing k) (FF (affinePlane k)) (X 0))⁻¹,
        (algebraMap (PlaneRing k) (FF (affinePlane k)) (X 0))⁻¹] f) (coordDivisor k 0) =
      -(f.totalDegree : ℤ) := by
  have hu : algebraMap (PlaneRing k) (FF (affinePlane k)) (X 0) ≠ 0 :=
    algebraMap_plane_ne_zero (X_ne_zero 0)
  have hg := flipPoly_notMem hf
  have hg0 : flipPoly f ≠ 0 := fun h => hg (h ▸ Ideal.zero_mem _)
  have hne : aeval ![algebraMap (PlaneRing k) (FF (affinePlane k)) (X 1) *
          (algebraMap (PlaneRing k) (FF (affinePlane k)) (X 0))⁻¹,
        (algebraMap (PlaneRing k) (FF (affinePlane k)) (X 0))⁻¹] f ≠ 0 := by
    intro h
    have h1 := pow_mul_aeval_inv f
    rw [h, mul_zero] at h1
    exact algebraMap_plane_ne_zero hg0 h1.symm
  have h1 := ordAt_mul (pow_ne_zero f.totalDegree hu) hne (coordDivisor k 0)
  rw [pow_mul_aeval_inv, ordAt_algebraMap_plane_of_notMem hg, ← zpow_natCast,
    ordAt_zpow hu, ordAt_algebraMap_plane_of_span_eq rfl] at h1
  omega

end AffinePlane

end MinimalModel
