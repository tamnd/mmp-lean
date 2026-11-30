/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectiveLineCanonical

/-!
# The degree of the places of the projective line

This file shows that over an algebraically closed field `k`, each place of the generic curve of `ℙ¹` has degree one. Thus the intersection number of a divisor of `ℙ¹` with the only curve of `ℙ¹` is the sum of its coefficients, and `K · C = -2` for the canonical divisor `K = -2 [∞]`.

* A place has degree one when each element of its valuation ring is a constant modulo the maximal ideal (`Place.degree_eq_one`).
* On the affine line over an algebraically closed field, each function that is regular at a prime divisor `Q` is a constant modulo the maximal ideal at `Q` (`exists_sub_algebraMap_affineLine`). The generator of the prime ideal of `Q` is `X - a` up to a unit.
* Each place of the generic curve of `ℙ¹` has degree one (`placeAt_degree_projectiveLine`), so the degree of a divisor of `ℙ¹` is the sum of its coefficients (`curveDegree_projectiveLine`).
-/

universe u

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## Places of degree one -/

section Degree

variable {X : NormalVariety k}

/-- A place `w` has degree one when each element of its valuation ring is a constant modulo the maximal ideal: for each `a` with `w a ≤ 1` there is `c : k` with `w (a - c) < 1`. -/
theorem Place.degree_eq_one {C : Curve X} (w : Place C)
    (h : ∀ a, w.1 a ≤ 1 → ∃ c : k, w.1 (a - X.toResidueField C.1 c) < 1) : w.degree = 1 := by
  classical
  have hc : ∀ c : k, w.1 (X.toResidueField C.1 c) ≤ 1 := fun c => by
    by_cases h0 : c = 0
    · rw [h0, map_zero, map_zero]
      exact zero_le
    · exact (w.2.1 c h0).le
  refine IsGreatest.csSup_eq ⟨⟨fun _ => 1, fun _ => (map_one w.1).le, fun c hc0 => ?_⟩, ?_⟩
  · have h0 : c 0 ≠ 0 := fun h0 => hc0 (funext fun i => by rw [Subsingleton.elim i 0, h0]; rfl)
    rw [Fin.sum_univ_one, mul_one]
    exact w.2.1 _ h0
  · rintro n ⟨a, ha, hlin⟩
    by_contra hn
    replace hn : 1 < n := by omega
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, hn⟩
    have h01 : i0 ≠ i1 := fun h => absurd (congrArg Fin.val h) zero_ne_one
    obtain ⟨l0, hl0⟩ := h (a i0) (ha i0)
    obtain ⟨l1, hl1⟩ := h (a i1) (ha i1)
    by_cases hl : l0 = 0
    · have h1 := hlin (Pi.single i0 (1 : k)) fun h => by simpa using congrFun h i0
      rw [Fintype.sum_eq_single i0 fun j hj => by rw [Pi.single_eq_of_ne hj, map_zero, zero_mul],
        Pi.single_eq_same, map_one, one_mul] at h1
      rw [hl, map_zero, sub_zero, h1] at hl0
      exact lt_irrefl _ hl0
    · have hne : (Pi.single i0 l1 - Pi.single i1 l0 : Fin n → k) ≠ 0 := fun h => hl (by
        have h2 := congrFun h i1
        rw [Pi.sub_apply, Pi.single_eq_of_ne h01.symm, Pi.single_eq_same, zero_sub,
          Pi.zero_apply, neg_eq_zero] at h2
        exact h2)
      have h1 := hlin _ hne
      have hs : ∑ i, X.toResidueField C.1 ((Pi.single i0 l1 - Pi.single i1 l0 : Fin n → k) i) * a i =
          X.toResidueField C.1 l1 * (a i0 - X.toResidueField C.1 l0) -
            X.toResidueField C.1 l0 * (a i1 - X.toResidueField C.1 l1) := by
        simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
        rw [Fintype.sum_eq_single i0 fun j hj => by rw [Pi.single_eq_of_ne hj, map_zero, zero_mul],
          Fintype.sum_eq_single i1 fun j hj => by rw [Pi.single_eq_of_ne hj, map_zero, zero_mul],
          Pi.single_eq_same, Pi.single_eq_same]
        ring
      rw [hs] at h1
      refine absurd h1 (ne_of_lt (Valuation.map_sub_lt _ ?_ ?_))
      · rw [map_mul]
        exact (mul_le_of_le_one_left' (hc l1)).trans_lt hl0
      · rw [map_mul]
        exact (mul_le_of_le_one_left' (hc l0)).trans_lt hl1

variable {hη : Order.height (genericPoint X.toScheme) = 1}

/-- The place at a prime divisor `P` has degree one when each function that is regular at `P` is a constant modulo the maximal ideal at `P`. -/
theorem placeAt_degree_eq_one (P : PrimeDivisor X)
    (h : ∀ φ : FF X, φ ∈ stalkSubring P.1 → ∃ c : k,
      φ - algebraMap k (FF X) c = 0 ∨ 1 ≤ ordAt (φ - algebraMap k (FF X) c) P) :
    (placeAt hη P).degree = 1 := by
  refine Place.degree_eq_one _ fun a ha => ?_
  obtain ⟨φ, rfl⟩ := (functionFieldEquivResidueField X.toScheme).surjective a
  have ha' : primeValuation P φ ≤ 1 := by
    change primeValuation P ((functionFieldEquivResidueField X.toScheme).symm
      (functionFieldEquivResidueField X.toScheme φ)) ≤ 1 at ha
    rwa [RingEquiv.symm_apply_apply] at ha
  have hφ : φ ∈ stalkSubring P.1 := by
    by_cases h0 : φ = 0
    · rw [h0]
      exact Subring.zero_mem _
    · rw [mem_stalkSubring_iff P h0]
      rw [primeValuation_eq P h0, WithZero.exp_le_one_iff] at ha'
      omega
  obtain ⟨c, hc⟩ := h φ hφ
  refine ⟨c, ?_⟩
  change primeValuation P ((functionFieldEquivResidueField X.toScheme).symm
    (functionFieldEquivResidueField X.toScheme φ -
      functionFieldEquivResidueField X.toScheme (algebraMap k (FF X) c))) < 1
  rw [← map_sub, RingEquiv.symm_apply_apply]
  rcases hc with hc | hc
  · rw [hc, map_zero]
    exact zero_lt_one
  · by_cases h0 : φ - algebraMap k (FF X) c = 0
    · rw [h0, map_zero]
      exact zero_lt_one
    · rw [primeValuation_eq P h0, WithZero.exp_lt_one_iff]
      omega

/-- The degree of a divisor `r [P]`. -/
theorem curveDegree_single {R : Type*} [CommSemiring R] (P : PrimeDivisor X) (r : R) :
    curveDegree (hη := hη) (Finsupp.single P r) = r * ((placeAt hη P).degree : R) :=
  Finsupp.sum_single_index (zero_mul _)

end Degree

/-! ## The affine line -/

section AffineLine

/-- A polynomial that is not in the prime ideal of `Q` has order zero along `Q`. -/
theorem ordAt_algebraMap_of_notMem (Q : PrimeDivisor (affineLine k)) {b : k[X]}
    (hb : b ∉ (toPrime Q.1).asIdeal) : ordAt (algebraMap k[X] (FF (affineLine k)) b) Q = 0 := by
  have hB : algebraMap k[X] (FF (affineLine k)) b ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective k[X] _)).mpr fun h0 => hb ?_
    rw [h0]
    exact Ideal.zero_mem _
  have h1 := (mem_stalkSubring_iff Q hB).mp (algebraMap_mem_stalkSubring Q.1 b)
  have h2 := (mem_stalkSubring_iff Q (inv_ne_zero hB)).mp (inv_algebraMap_mem_stalkSubring Q.1 hb)
  rw [← zpow_neg_one, ordAt_zpow hB] at h2
  omega

/-- A nonzero polynomial in the prime ideal of `Q` has order at least one along `Q`. -/
theorem one_le_ordAt_algebraMap_of_mem (Q : PrimeDivisor (affineLine k)) {f : k[X]}
    (hf : f ∈ (toPrime Q.1).asIdeal) (hf0 : f ≠ 0) :
    1 ≤ ordAt (algebraMap k[X] (FF (affineLine k)) f) Q := by
  rw [← span_primeGen, Ideal.mem_span_singleton] at hf
  obtain ⟨g, rfl⟩ := hf
  have hg : g ≠ 0 := right_ne_zero_of_mul hf0
  have hG : algebraMap k[X] (FF (affineLine k)) g ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective k[X] _)).mpr hg
  rw [map_mul, show algebraMap k[X] (FF (affineLine k)) (primeGen Q) = primeFun Q from rfl,
    ordAt_mul (primeFun_ne_zero Q) hG, ordAt_primeFun_self]
  have := (mem_stalkSubring_iff Q hG).mp (algebraMap_mem_stalkSubring Q.1 g)
  omega

variable [IsAlgClosed k]

/-- Over an algebraically closed field, a polynomial is in the prime ideal of a prime divisor `Q` of the affine line when it vanishes at the root of the generator of the ideal. -/
theorem exists_root_primeGen (Q : PrimeDivisor (affineLine k)) :
    ∃ r : k, ∀ f : k[X], f.eval r = 0 ↔ f ∈ (toPrime Q.1).asIdeal := by
  have hprime : Prime (primeGen Q) :=
    Submodule.IsPrincipal.prime_generator_of_isPrime _ (toPrime_ne_bot Q)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (primeGen Q)
    (by rw [IsAlgClosed.degree_eq_one_of_irreducible k hprime.irreducible]; exact one_ne_zero)
  obtain ⟨u, hu⟩ := dvd_iff_isRoot.mpr hr
  have hu' : IsUnit u :=
    (hprime.irreducible.isUnit_or_isUnit hu).resolve_left (not_isUnit_X_sub_C r)
  have hassoc : Associated (X - C r) (primeGen Q) := ⟨hu'.unit, hu.symm⟩
  refine ⟨r, fun f => ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · rw [← span_primeGen, Ideal.mem_span_singleton]
    exact hassoc.dvd_iff_dvd_left.mp (dvd_iff_isRoot.mpr hf)
  · rw [← span_primeGen, Ideal.mem_span_singleton] at hf
    exact dvd_iff_isRoot.mp (hassoc.dvd_iff_dvd_left.mpr hf)

/-- Over an algebraically closed field, each function that is regular at a prime divisor `Q` of the affine line is a constant modulo the maximal ideal at `Q`. -/
theorem exists_sub_algebraMap_affineLine (Q : PrimeDivisor (affineLine k))
    {y : FF (affineLine k)} (hy : y ∈ stalkSubring Q.1) : ∃ c : k,
      y - algebraMap k _ c = 0 ∨ 1 ≤ ordAt (y - algebraMap k (FF (affineLine k)) c) Q := by
  obtain ⟨a, b, hb, hab⟩ := exists_of_mem_stalkSubring hy
  obtain ⟨r, hr⟩ := exists_root_primeGen Q
  have hbr : b.eval r ≠ 0 := fun h0 => hb ((hr b).mp h0)
  have hB : algebraMap k[X] (FF (affineLine k)) b ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective k[X] _)).mpr fun h0 => hb ?_
    rw [h0]
    exact Ideal.zero_mem _
  refine ⟨a.eval r / b.eval r, ?_⟩
  by_cases h0 : y - algebraMap k (FF (affineLine k)) (a.eval r / b.eval r) = 0
  · exact Or.inl h0
  refine Or.inr ?_
  have key : (y - algebraMap k (FF (affineLine k)) (a.eval r / b.eval r)) *
      algebraMap k[X] _ b = algebraMap k[X] _ (a - C (a.eval r / b.eval r) * b) := by
    rw [sub_mul, hab, map_sub, map_mul,
      IsScalarTower.algebraMap_apply k k[X] (FF (affineLine k)), Polynomial.algebraMap_eq]
  have hf : a - C (a.eval r / b.eval r) * b ∈ (toPrime Q.1).asIdeal := by
    rw [← hr, eval_sub, eval_mul, eval_C, div_mul_cancel₀ _ hbr, sub_self]
  have hf0 : a - C (a.eval r / b.eval r) * b ≠ 0 := fun h1 => by
    rw [h1, map_zero] at key
    exact mul_ne_zero h0 hB key
  have h1 := ordAt_mul h0 hB Q
  rw [key, ordAt_algebraMap_of_notMem Q hb, add_zero] at h1
  rw [← h1]
  exact one_le_ordAt_algebraMap_of_mem Q hf hf0

end AffineLine

/-! ## The places of the projective line -/

section ProjectiveLine

variable [IsAlgClosed k]

/-- Over an algebraically closed field, each place of the generic curve of `ℙ¹` at a prime divisor has degree one. -/
theorem placeAt_degree_projectiveLine (P : PrimeDivisor (projectiveLine k)) :
    (placeAt height_genericPoint_projectiveLine P).degree = 1 := by
  obtain ⟨i, Q, rfl⟩ : ∃ i Q, P = chartDivisor i Q := by
    rcases eq_infinity_or_mem_range_chart_zero P with rfl | ⟨Q, rfl⟩
    · exact ⟨1, zeroDivisor k, rfl⟩
    · exact ⟨0, Q, rfl⟩
  refine placeAt_degree_eq_one _ fun φ hφ => ?_
  rw [mem_stalkSubring_chartDivisor_iff] at hφ
  obtain ⟨c, hc⟩ := exists_sub_algebraMap_affineLine Q hφ
  refine ⟨c, ?_⟩
  rw [ordAt_chartDivisor, map_sub, chartEquiv_algebraMap]
  rcases hc with hc | hc
  · left
    rwa [← chartEquiv_algebraMap i c, ← map_sub, map_eq_zero_iff _ (chartEquiv k i).injective] at hc
  · exact Or.inr hc

/-- Over an algebraically closed field, the degree of a divisor of `ℙ¹` is the sum of its coefficients. -/
theorem curveDegree_projectiveLine {R : Type*} [CommSemiring R] (D : Divisor R (projectiveLine k)) :
    curveDegree (hη := height_genericPoint_projectiveLine) D = D.sum fun _ r => r := by
  unfold curveDegree
  exact Finsupp.sum_congr fun P _ => by rw [placeAt_degree_projectiveLine, Nat.cast_one, mul_one]

/-- The degree of `r [P]` on `ℙ¹` is `r`. -/
theorem curveDegree_single_projectiveLine {R : Type*} [CommSemiring R]
    (P : PrimeDivisor (projectiveLine k)) (r : R) :
    curveDegree (hη := height_genericPoint_projectiveLine) (Finsupp.single P r) = r := by
  rw [curveDegree_single, placeAt_degree_projectiveLine, Nat.cast_one, mul_one]

/-- The intersection number of the canonical divisor `-2 [∞]` of `ℙ¹` with the only curve of `ℙ¹` is `-2`. -/
theorem dot_projectiveLineCanonical (C : Curve (projectiveLine k)) :
    (intersectionDataProjectiveLine k).dot (projectiveLineCanonical k).K.toReal C = -2 := by
  rw [intersectionDataProjectiveLine_dot, projectiveLineCanonical_K, Divisor.toReal,
    Finsupp.mapRange_single, curveDegree_single_projectiveLine]
  norm_num

end ProjectiveLine

end MinimalModel
