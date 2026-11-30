/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectiveLineDegree

/-!
# The degree of a principal divisor of the projective line

This file shows that over an algebraically closed field `k`, a principal divisor of `ℙ¹` has degree zero. Thus the degree is constant on the classes of `ℝ`-linear equivalence, and a pseudo-effective divisor of `ℙ¹` has a degree at least zero.

* The point `r` of the affine line is the prime ideal `(X - r)` (`pointDivisor`), and the divisor of `X - r` on the affine line is `[r]` (`isDivOn_X_sub_C`).
* On `ℙ¹`, write `t = X₁ / X₀`. The divisor of `t - r` is `[r] - [∞]` (`isDivOn_P1lin`), so it has degree zero.
* Each nonzero polynomial in `t` is a constant times a product of the `t - r`. Each rational function is a quotient of two polynomials. Thus each principal divisor has degree zero (`sum_eq_zero_of_isPrincipal`).
* The degree is constant on the classes of `ℝ`-linear equivalence (`RLinEquiv.curveDegree_eq`). An ample divisor is a positive combination of divisors `D` with `E - m D` principal for an effective `E`, so its degree is at least zero. Thus a big divisor and a pseudo-effective divisor have a degree at least zero (`IsPseudoEffective.curveDegree_nonneg_projectiveLine`).
-/

universe u

open AlgebraicGeometry CategoryTheory Polynomial Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The points of the affine line -/

section AffineLine

/-- The point `r` of the affine line: the prime ideal `(X - r)`. -/
def pointAt (r : k) : (affineLine k).toScheme :=
  (⟨Ideal.span {X - C r}, (Ideal.span_singleton_prime (X_sub_C_ne_zero r)).mpr (prime_X_sub_C r)⟩ :
    PrimeSpectrum k[X])

theorem toPrime_pointAt (r : k) : (toPrime (pointAt r)).asIdeal = Ideal.span {X - C r} := rfl

/-- The point `r` has coheight one, because the ideal `(X - r)` has height one. -/
theorem coheight_pointAt (r : k) : coheight (pointAt r) = 1 :=
  (idealHeight_eq_coheight (CommRingCat.of k[X]) (pointAt r)).symm.trans
    (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (X_sub_C_ne_zero r)) (not_isUnit_X_sub_C r))

/-- The prime divisor `[r]` of the affine line. -/
def pointDivisor (r : k) : PrimeDivisor (affineLine k) := ⟨pointAt r, coheight_pointAt r⟩

/-- A prime divisor of the affine line other than `[r]` does not contain `X - r`. -/
theorem X_sub_C_notMem_of_ne {r : k} {Q : PrimeDivisor (affineLine k)} (hQ : Q ≠ pointDivisor r) :
    X - C r ∉ (toPrime Q.1).asIdeal := by
  intro hX
  have hmax : (Ideal.span {X - C r} : Ideal k[X]).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C r)
  have heq := hmax.eq_of_le (toPrime Q.1).isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hX)
  have h' : toPrime Q.1 = toPrime (pointAt r) := PrimeSpectrum.ext heq.symm
  exact hQ (Subtype.ext h')

/-- The order of `X - r` along `[r]` is one. -/
theorem ordAt_X_sub_C_self (r : k) :
    ordAt (algebraMap k[X] (FF (affineLine k)) (X - C r)) (pointDivisor r) = 1 := by
  have h0 : algebraMap k[X] (FF (affineLine k)) (X - C r) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective k[X] _)).mpr (X_sub_C_ne_zero r)
  have : IsDiscreteValuationRing ((affineLine k).toScheme.presheaf.stalk (pointAt r)) :=
    isDiscreteValuationRing_stalk (pointDivisor r)
  have hirr : Irreducible
      (algebraMap k[X] ((affineLine k).toScheme.presheaf.stalk (pointAt r)) (X - C r)) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal (toPrime (pointAt r)).asIdeal
        ((affineLine k).toScheme.presheaf.stalk (pointAt r)),
      toPrime_pointAt, Ideal.map_span, Set.image_singleton]
  unfold ordAt
  rw [Scheme.ord_eq_iff (pointDivisor r).2 h0]
  change Ring.ordFrac ((affineLine k).toScheme.presheaf.stalk (pointAt r))
    (algebraMap k[X] (FF (affineLine k)) (X - C r)) = _
  rw [IsScalarTower.algebraMap_apply k[X] ((affineLine k).toScheme.presheaf.stalk (pointAt r)),
    Ring.ordFrac_irreducible hirr]
  rfl

/-- The divisor of `X - r` on the affine line is `[r]`. -/
theorem isDivOn_X_sub_C (r : k) :
    IsDivOn (Finsupp.single (pointDivisor r) 1) (algebraMap k[X] (FF (affineLine k)) (X - C r))
      Set.univ := by
  classical
  refine ⟨(map_ne_zero_iff _ (IsFractionRing.injective k[X] _)).mpr (X_sub_C_ne_zero r),
    fun Q _ => ?_⟩
  by_cases hQ : Q = pointDivisor r
  · subst hQ
    rw [Finsupp.single_eq_same, ordAt_X_sub_C_self]
  · rw [Finsupp.single_eq_of_ne' (Ne.symm hQ), ordAt_algebraMap_of_notMem Q (X_sub_C_notMem_of_ne hQ)]

end AffineLine

/-! ## The divisor of `t - r` on the projective line -/

section ProjectiveLine

/-- The isomorphism `functionFieldEquiv` sends a polynomial in `X₁ / X₀` to the same polynomial in the coordinate of `𝔸¹`. -/
theorem functionFieldEquiv_algebraMap_polynomial (p : k[X]) :
    functionFieldEquiv k (algebraMap k[X] (FF (projectiveLine k)) p) =
      algebraMap k[X] (FF (affineLine k)) p := by
  change functionFieldEquiv k ((functionFieldEquiv k).symm _) = _
  rw [RingEquiv.apply_symm_apply]

/-- A constant polynomial is the constant function of `ℙ¹`. -/
theorem algebraMap_C_projectiveLine (c : k) :
    algebraMap k[X] (FF (projectiveLine k)) (C c) = algebraMap k (FF (projectiveLine k)) c := by
  apply (functionFieldEquiv k).injective
  rw [functionFieldEquiv_algebraMap_polynomial, functionFieldEquiv_algebraMap,
    IsScalarTower.algebraMap_apply k k[X] (FF (affineLine k)), Polynomial.algebraMap_eq]

instance : IsScalarTower k k[X] (FF (projectiveLine k)) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [Polynomial.algebraMap_apply, algebraMap_C_projectiveLine]
    simp

variable (k) in
/-- The rational function `t - r` on `ℙ¹`, where `t = X₁ / X₀`. -/
def P1lin (r : k) : FF (projectiveLine k) := algebraMap k[X] (FF (projectiveLine k)) (X - C r)

/-- On the chart `0`, the order of `t - r` is the order of `X - r`. -/
theorem ordAt_P1lin_chartDivisor_zero (r : k) (Q : PrimeDivisor (affineLine k)) :
    ordAt (P1lin k r) (chartDivisor 0 Q) = ordAt (algebraMap k[X] (FF (affineLine k)) (X - C r)) Q := by
  rw [ordAt_chartDivisor, chartEquiv_zero, P1lin, functionFieldEquiv_algebraMap_polynomial]

/-- With `u = 1 / t` the coordinate of the chart `1`, `t - r = t (1 - r u)`. -/
theorem P1lin_eq (r : k) :
    P1lin k r = P1coord k * (1 - algebraMap k (FF (projectiveLine k)) r * chartCoord k 1) := by
  rw [mul_sub, mul_one, mul_left_comm, P1coord_mul_chartCoord_one, mul_one, P1lin, map_sub,
    algebraMap_C_projectiveLine]
  rfl

/-- On the chart `1`, the function `1 - r u` is the polynomial `1 - r X`. -/
theorem chartEquiv_one_sub (r : k) :
    chartEquiv k 1 (1 - algebraMap k (FF (projectiveLine k)) r * chartCoord k 1) =
      algebraMap k[X] (FF (affineLine k)) (1 - C r * X) := by
  rw [map_sub, map_one, map_mul, chartEquiv_algebraMap, chartCoord, RingEquiv.apply_symm_apply,
    map_sub, map_one, map_mul, IsScalarTower.algebraMap_apply k k[X] (FF (affineLine k)),
    Polynomial.algebraMap_eq]
  rfl

theorem one_sub_C_mul_X_notMem (r : k) : 1 - C r * X ∉ (toPrime (zeroPoint k)).asIdeal := by
  rw [toPrime_zeroPoint, Ideal.mem_span_singleton, X_dvd_iff]
  simp

/-- The order of `t - r` at `∞` is `-1`. -/
theorem ordAt_P1lin_infinity (r : k) : ordAt (P1lin k r) (infinity k) = -1 := by
  have h1 : 1 - algebraMap k (FF (projectiveLine k)) r * chartCoord k 1 ≠ 0 := fun h => by
    have h2 := chartEquiv_one_sub (k := k) r
    rw [h, map_zero, eq_comm, map_eq_zero_iff _ (IsFractionRing.injective k[X] _)] at h2
    exact one_sub_C_mul_X_notMem r (by rw [h2]; exact Ideal.zero_mem _)
  have ht : P1coord k ≠ 0 := left_ne_zero_of_mul_eq_one P1coord_mul_chartCoord_one
  rw [P1lin_eq, ordAt_mul ht h1, ordAt_P1coord_infinity, infinity, ordAt_chartDivisor,
    chartEquiv_one_sub, ordAt_algebraMap_of_notMem (zeroDivisor k) (one_sub_C_mul_X_notMem r),
    add_zero]

/-- The divisor of `t - r` on `ℙ¹` is `[r] - [∞]`. -/
theorem isDivOn_P1lin (r : k) :
    IsDivOn (Finsupp.single (chartDivisor 0 (pointDivisor r)) 1 - Finsupp.single (infinity k) 1)
      (P1lin k r) Set.univ := by
  classical
  have hdiv := isDivOn_X_sub_C r
  refine ⟨fun h => hdiv.1 ?_, fun P _ => ?_⟩
  · rw [← functionFieldEquiv_algebraMap_polynomial, ← P1lin, h, map_zero]
  rcases eq_infinity_or_mem_range_chart_zero P with rfl | ⟨Q, rfl⟩
  · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne' (infinity_ne_chartDivisor_zero _).symm,
      Finsupp.single_eq_same, ordAt_P1lin_infinity]
    norm_num
  · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne' (infinity_ne_chartDivisor_zero Q),
      ordAt_P1lin_chartDivisor_zero, sub_zero, ← hdiv.2 Q trivial]
    by_cases hQ : Q = pointDivisor r
    · subst hQ
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne' fun h => hQ (chartDivisor_injective 0 h).symm,
        Finsupp.single_eq_of_ne' (Ne.symm hQ)]

end ProjectiveLine

/-! ## Principal divisors have degree zero -/

section Degree

/-- The degree of a difference of divisors of `ℙ¹`. -/
theorem curveDegree_sub_projectiveLine (D D' : Divisor ℤ (projectiveLine k)) :
    curveDegree (hη := height_genericPoint_projectiveLine) (D - D') =
      curveDegree (hη := height_genericPoint_projectiveLine) D -
        curveDegree (hη := height_genericPoint_projectiveLine) D' := by
  rw [eq_sub_iff_add_eq, ← curveDegree_add, sub_add_cancel]

/-- Two divisors of the same function on all of `X` are equal. -/
theorem IsDivOn.eq_of_univ {X : NormalVariety k} {D D' : Divisor ℤ X} {φ : FF X}
    (h : IsDivOn D φ Set.univ) (h' : IsDivOn D' φ Set.univ) : D = D' :=
  Finsupp.ext fun P => (h.2 P trivial).trans (h'.2 P trivial).symm

variable [IsAlgClosed k]

/-- The divisor of `t - r` has degree zero. -/
theorem curveDegree_P1lin (r : k) :
    curveDegree (hη := height_genericPoint_projectiveLine)
      (Finsupp.single (chartDivisor 0 (pointDivisor r)) (1 : ℤ) - Finsupp.single (infinity k) 1) = 0 := by
  rw [curveDegree_sub_projectiveLine, curveDegree_single_projectiveLine,
    curveDegree_single_projectiveLine, sub_self]

/-- A nonzero polynomial in `t = X₁ / X₀` has a divisor of degree zero on `ℙ¹`. -/
theorem exists_isDivOn_algebraMap_polynomial {p : k[X]} (hp : p ≠ 0) :
    ∃ D : Divisor ℤ (projectiveLine k), IsDivOn D (algebraMap k[X] (FF (projectiveLine k)) p) Set.univ ∧
      curveDegree (hη := height_genericPoint_projectiveLine) D = 0 := by
  have hprod : ∀ s : Multiset k, ∃ D : Divisor ℤ (projectiveLine k),
      IsDivOn D (algebraMap k[X] (FF (projectiveLine k)) (s.map fun a => X - C a).prod) Set.univ ∧
        curveDegree (hη := height_genericPoint_projectiveLine) D = 0 := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      refine ⟨0, ⟨?_, fun P _ => ?_⟩, ?_⟩
      · simp
      · simp [ordAt_one]
      · simp [curveDegree]
    | cons a s ih =>
      obtain ⟨D, hD, hD0⟩ := ih
      refine ⟨Finsupp.single (chartDivisor 0 (pointDivisor a)) 1 - Finsupp.single (infinity k) 1 + D,
        ?_, ?_⟩
      · rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
        exact (isDivOn_P1lin a).mul hD
      · rw [curveDegree_add, curveDegree_P1lin, hD0, add_zero]
  obtain ⟨D, hD, hD0⟩ := hprod p.roots
  have hc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hC : IsDivOn 0 (algebraMap k[X] (FF (projectiveLine k)) (C p.leadingCoeff)) Set.univ := by
    refine ⟨?_, fun P _ => ?_⟩
    · rw [algebraMap_C_projectiveLine, ne_eq, map_eq_zero_iff _ (algebraMap k _).injective]
      exact hc
    · rw [algebraMap_C_projectiveLine, ordAt_algebraMap, Finsupp.zero_apply]
  refine ⟨0 + D, ?_, by rw [curveDegree_add, hD0, add_zero]; simp [curveDegree]⟩
  rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := p)),
    map_mul]
  exact hC.mul hD

/-- Over an algebraically closed field, each principal divisor of `ℙ¹` has degree zero. -/
theorem curveDegree_eq_zero_of_isPrincipal {D : Divisor ℤ (projectiveLine k)} (hD : IsPrincipal D) :
    curveDegree (hη := height_genericPoint_projectiveLine) D = 0 := by
  obtain ⟨φ, hφ⟩ := hD
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) φ
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hφ.1 (by rw [map_zero, zero_div])
  obtain ⟨Dp, hDp, hDp0⟩ := exists_isDivOn_algebraMap_polynomial hp0
  obtain ⟨Dq, hDq, hDq0⟩ := exists_isDivOn_algebraMap_polynomial hq0
  have h := hDp.mul (hDq.zpow (-1))
  rw [zpow_neg_one, ← div_eq_mul_inv] at h
  rw [hφ.eq_of_univ h, curveDegree_add, curveDegree_smul, hDp0, hDq0]
  simp

/-- Over an algebraically closed field, each `ℝ`-linear combination of principal divisors of `ℙ¹` has degree zero. -/
theorem curveDegree_eq_zero_of_mem_span {D : Divisor ℝ (projectiveLine k)}
    (hD : D ∈ Submodule.span ℝ (Divisor.toReal '' {E : Divisor ℤ (projectiveLine k) | IsPrincipal E})) :
    curveDegree (hη := height_genericPoint_projectiveLine) D = 0 := by
  induction hD using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨E, hE, rfl⟩ := hx
    rw [curveDegree_toReal, curveDegree_eq_zero_of_isPrincipal hE, Int.cast_zero]
  | zero => simp [curveDegree]
  | add x y _ _ hx hy => rw [curveDegree_add, hx, hy, add_zero]
  | smul a x _ hx => rw [curveDegree_smul, hx, mul_zero]

/-- Over an algebraically closed field, `ℝ`-linearly equivalent divisors of `ℙ¹` have the same degree. -/
theorem RLinEquiv.curveDegree_eq {D D' : Divisor ℝ (projectiveLine k)} (h : RLinEquiv D D') :
    curveDegree (hη := height_genericPoint_projectiveLine) D =
      curveDegree (hη := height_genericPoint_projectiveLine) D' := by
  have h0 := curveDegree_eq_zero_of_mem_span h
  have h1 := curveDegree_add (hη := height_genericPoint_projectiveLine) (D - D') D'
  rw [sub_add_cancel, h0, zero_add] at h1
  exact h1

end Degree

/-! ## Ample, big and pseudo-effective divisors -/

section Positivity

variable (k) in
/-- The degree of the `ℝ`-divisors of `ℙ¹`, as a linear map. -/
def degreeP1 : Divisor ℝ (projectiveLine k) →ₗ[ℝ] ℝ where
  toFun D := curveDegree (hη := height_genericPoint_projectiveLine) D
  map_add' := curveDegree_add
  map_smul' := curveDegree_smul

theorem degreeP1_apply (D : Divisor ℝ (projectiveLine k)) :
    degreeP1 k D = curveDegree (hη := height_genericPoint_projectiveLine) D :=
  rfl

variable [IsAlgClosed k]

/-- An effective divisor of `ℙ¹` has a degree at least zero. -/
theorem curveDegree_nonneg_of_nonneg {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {E : Divisor R (projectiveLine k)} (hE : ∀ P, 0 ≤ E P) :
    0 ≤ curveDegree (hη := height_genericPoint_projectiveLine) E := by
  rw [curveDegree_projectiveLine]
  exact Finset.sum_nonneg fun P _ => hE P

/-- A relatively ample divisor of `ℙ¹` over `Spec k` has a degree at least zero: a section of a multiple `m D` gives an effective divisor `E` with `E - m D` principal. -/
theorem curveDegree_nonneg_of_isRelAmple {D : Divisor ℤ (projectiveLine k)}
    (h : IsRelAmple D (projectiveLine k).str) :
    0 ≤ curveDegree (hη := height_genericPoint_projectiveLine) D := by
  obtain ⟨m, hm, φ, E, hdiv, hE, -⟩ :=
    (h.2 ⊤ (isAffineOpen_top _)).2 (infinityPoint k) trivial
  have h0 := curveDegree_eq_zero_of_isPrincipal ⟨φ, hdiv.mono fun _ _ => trivial⟩
  rw [curveDegree_sub_projectiveLine, curveDegree_smul, sub_eq_zero] at h0
  have h1 : 0 ≤ curveDegree (hη := height_genericPoint_projectiveLine) E :=
    curveDegree_nonneg_of_nonneg fun P => hE P trivial
  rw [h0] at h1
  exact nonneg_of_mul_nonneg_right h1 (by exact_mod_cast hm)

/-- An ample divisor of `ℙ¹` has a degree at least zero. -/
theorem IsAmple.curveDegree_nonneg_projectiveLine {D : Divisor ℝ (projectiveLine k)}
    (h : IsAmple D) : 0 ≤ curveDegree (hη := height_genericPoint_projectiveLine) D := by
  obtain ⟨N, r, A, -, hr, hA, hlin⟩ := h
  rw [hlin.curveDegree_eq, ← degreeP1_apply, map_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [map_smul, degreeP1_apply, curveDegree_toReal, smul_eq_mul]
  exact mul_nonneg (hr i).le (by exact_mod_cast curveDegree_nonneg_of_isRelAmple (hA i))

/-- A big divisor of `ℙ¹` has a degree at least zero. -/
theorem IsBig.curveDegree_nonneg_projectiveLine {D : Divisor ℝ (projectiveLine k)}
    (h : IsBig D) : 0 ≤ curveDegree (hη := height_genericPoint_projectiveLine) D := by
  obtain ⟨A, E, hA, hE, hlin⟩ := h
  rw [hlin.curveDegree_eq, curveDegree_add]
  exact add_nonneg hA.curveDegree_nonneg_projectiveLine (curveDegree_nonneg_of_nonneg fun P => hE P)

/-- Over an algebraically closed field, a pseudo-effective divisor of `ℙ¹` has a degree at least zero. -/
theorem IsPseudoEffective.curveDegree_nonneg_projectiveLine {D : Divisor ℝ (projectiveLine k)}
    (h : IsPseudoEffective D) : 0 ≤ curveDegree (hη := height_genericPoint_projectiveLine) D := by
  obtain ⟨A, hA, hbig⟩ := h
  have ha := hA.curveDegree_nonneg_projectiveLine
  set a := curveDegree (hη := height_genericPoint_projectiveLine) A
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hε : 0 < δ / (a + 1) := div_pos hδ (by linarith)
  have h1 := (hbig _ hε).curveDegree_nonneg_projectiveLine
  rw [curveDegree_add, curveDegree_smul] at h1
  have h2 : δ / (a + 1) * a ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- Over an algebraically closed field, a divisor of `ℙ¹` of negative degree is not pseudo-effective. -/
theorem not_isPseudoEffective_of_curveDegree_neg {D : Divisor ℝ (projectiveLine k)}
    (h : curveDegree (hη := height_genericPoint_projectiveLine) D < 0) : ¬ IsPseudoEffective D :=
  fun hD => absurd hD.curveDegree_nonneg_projectiveLine (not_le.mpr h)

end Positivity

end MinimalModel
