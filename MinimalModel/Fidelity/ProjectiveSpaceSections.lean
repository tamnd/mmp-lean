/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectiveSpaceCanonical
import MinimalModel.ForMathlib.MvPolynomialIntegral

/-!
# Functions without poles on an open set of the projective space

This file is the sixth part of the check F2 of S22 (`TerminationLc4Rational`) on `ℙ⁴`. It gives the facts about the rational functions on `ℙⁿ⁺¹` that show that `ℙⁿ⁺¹` has no birational contraction of a curve.

* A rational function on the affine space with no pole is a polynomial (`MinimalModel.AffSpace.exists_algebraMap_eq_of_ordAt_nonneg`). The proof writes the function as a reduced quotient `a / b`. A prime factor of `b` gives a pole.
* A rational function on `ℙⁿ⁺¹` with no pole is a constant (`MinimalModel.exists_eq_algebraMap_of_ordAt_nonneg`). On the chart `0` it is a polynomial `f`, and its order along the hyperplane `X₀ = 0` is `-deg f`.
* The divisor of the coordinate `X_{s l} / Xᵢ` of the chart `i` is `H_{s l} - Hᵢ`, where `s = Fin.succAbove i` and `Hⱼ` is the hyperplane `Xⱼ = 0` (`MinimalModel.isDivOn_spaceCoord`).
* Let `W` be an open set that contains a curve `C`. Suppose that each function with no pole on `W` is a constant modulo the maximal ideal of the stalk at `C`. Then each prime divisor `P` meets `W` (`MinimalModel.mem_of_forall_sub_mem_vanishAt`). If `P` does not meet `W`, let `d` be the degree of `P`. The functions with the divisors `d Hᵢ - P` and `d H_{s l} - P` have no pole on `W`. Their quotient is `(X_{s l} / Xᵢ) ^ d` up to a constant. So on the chart `i`, each `Tₗ ^ d` is a constant modulo the prime of `C`. Then the curve is a point, which is a contradiction.
* So each function with no pole on `W` is a constant (`MinimalModel.exists_eq_algebraMap_of_sub_mem_vanishAt`).

The general fact about the quotients of polynomial rings is in `MinimalModel/ForMathlib/MvPolynomialIntegral.lean`.

The proof that the global functions on `ℙ²` are constants (`MinimalModel.toΓ_surjective_projectivePlane`) uses only the open set `ℙ²` and one chart. It does not apply to an open set `W`, so this file does not generalize it.
-/

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {n : ℕ}

/-! ## Functions with no pole -/

section NoPole

namespace AffSpace

/-- A nonzero rational function on the affine space with no pole is a polynomial. Write the function as a quotient `a / b` with `a` and `b` coprime. If `b` is not a unit, then a prime factor `q` of `b` gives the prime divisor `(q)`, and the function has a pole along it. -/
theorem exists_algebraMap_eq_of_ordAt_nonneg {F : FF (affineSpace k n)} (hF : F ≠ 0)
    (h : ∀ Q : PrimeDivisor (affineSpace k n), 0 ≤ ordAt F Q) :
    ∃ f : SpaceRing k n, algebraMap (SpaceRing k n) (FF (affineSpace k n)) f = F := by
  let a := IsFractionRing.num (SpaceRing k n) F
  let b := IsFractionRing.den (SpaceRing k n) F
  have hb0 : (b : SpaceRing k n) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hfab : F = algebraMap _ (FF (affineSpace k n)) a / algebraMap _ _ (b : SpaceRing k n) :=
    (IsFractionRing.mk'_num_den' (SpaceRing k n) F).symm
  have ha0 : a ≠ 0 := by
    intro ha
    apply hF
    rw [hfab, ha, map_zero, zero_div]
  by_cases hb : IsUnit (b : SpaceRing k n)
  · refine ⟨a * ↑hb.unit⁻¹, ?_⟩
    rw [hfab, eq_div_iff (algebraMap_ne_zero hb0), ← map_mul, mul_assoc, IsUnit.val_inv_mul,
      mul_one]
  · exfalso
    obtain ⟨q, hqi, hqb⟩ := WfDvdMonoid.exists_irreducible_factor hb hb0
    have hq : Prime q := hqi.prime
    let Q := primeDivisorOf hq
    have hspan : Ideal.span {q} = (toPrime Q.1).asIdeal := rfl
    have hqa : a ∉ (toPrime Q.1).asIdeal := by
      rw [← hspan, Ideal.mem_span_singleton]
      intro hqa
      exact hq.not_isUnit (IsFractionRing.num_den_reduced (SpaceRing k n) F hqa hqb)
    obtain ⟨c, hc⟩ := hqb
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hc
      exact hb0 hc
    have hord := h Q
    rw [hfab, div_eq_mul_inv, ordAt_mul (algebraMap_ne_zero ha0)
      (inv_ne_zero (algebraMap_ne_zero hb0)), ← zpow_neg_one, ordAt_zpow (algebraMap_ne_zero hb0),
      ordAt_algebraMap_of_notMem hqa, hc, map_mul,
      ordAt_mul (algebraMap_ne_zero hq.ne_zero) (algebraMap_ne_zero hc0),
      ordAt_algebraMap_of_span_eq hspan] at hord
    have := ordAt_algebraMap_nonneg Q hc0
    omega

end AffSpace

/-- A nonzero rational function on `ℙⁿ⁺¹` with no pole is a constant. On the chart `0`, it is a polynomial `f`. Its order along the hyperplane `X₀ = 0` is `-deg f`, so `f` is a constant. -/
theorem exists_eq_algebraMap_of_ordAt_nonneg {φ : FF (projectiveSpace k (n + 1))} (hφ : φ ≠ 0)
    (h : ∀ P : PrimeDivisor (projectiveSpace k (n + 1)), 0 ≤ ordAt φ P) :
    ∃ c : k, φ = algebraMap k (FF (projectiveSpace k (n + 1))) c := by
  obtain ⟨f, hf⟩ := AffSpace.exists_algebraMap_eq_of_ordAt_nonneg
    ((map_ne_zero (spaceChartEquiv k (n + 1) 0)).mpr hφ) fun Q => by
      rw [← ordAt_spaceChartDivisor]
      exact h _
  have hφf : φ = spaceFun f := by
    rw [spaceFun, hf, RingEquiv.symm_apply_apply]
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hφ (hφf.trans (by rw [spaceFun, map_zero, map_zero]))
  have h0 := h (hyperplane k n 0)
  rw [hφf, ordAt_spaceFun_hyperplane_zero hf0] at h0
  have hfC : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  exact ⟨f.coeff 0, hφf.trans ((congrArg spaceFun hfC).trans (spaceFun_C _))⟩

/-- A constant is regular at each point of `ℙⁿ`. -/
theorem algebraMap_mem_stalkSubring_projectiveSpace (x : (projectiveSpace k n).toScheme) (c : k) :
    algebraMap k (FF (projectiveSpace k n)) c ∈ stalkSubring x := by
  by_cases hc : c = 0
  · rw [hc, map_zero]
    exact Subring.zero_mem _
  · exact isHartogsAt_projectiveSpace x _ ((map_ne_zero _).mpr hc) fun Q _ =>
      (ordAt_algebraMap c Q).symm.le

end NoPole

/-! ## The divisor of a coordinate of a chart -/

section Coord

/-- Let `D` be the divisor of `φ'`. Let `φ` have the same order as `φ'` along each prime divisor that is not the hyperplane `Xᵢ = 0`. Then `D` is also the divisor of `φ`: the divisor of `φ / φ'` is a multiple of the hyperplane, and its degree is zero. -/
theorem isDivOn_of_ne_hyperplane {i : Fin (n + 1 + 1)} {D : Divisor ℤ (projectiveSpace k (n + 1))}
    {φ φ' : FF (projectiveSpace k (n + 1))} (hφ' : IsDivOn D φ' Set.univ) (hφ : φ ≠ 0)
    (h : ∀ P, P ≠ hyperplane k n i → D P = ordAt φ P) : IsDivOn D φ Set.univ := by
  classical
  have hρ0 : φ * φ'⁻¹ ≠ 0 := mul_ne_zero hφ (inv_ne_zero hφ'.1)
  have hord : ∀ P, ordAt (φ * φ'⁻¹) P = ordAt φ P - D P := fun P => by
    rw [← zpow_neg_one, ordAt_mul hφ (zpow_ne_zero _ hφ'.1), ordAt_zpow hφ'.1,
      ← hφ'.2 P trivial]
    ring
  set m := ordAt (φ * φ'⁻¹) (hyperplane k n i) with hm
  have hρ : IsDivOn (m • Finsupp.single (hyperplane k n i) 1) (φ * φ'⁻¹) Set.univ := by
    refine ⟨hρ0, fun P _ => ?_⟩
    by_cases hP : P = hyperplane k n i
    · rw [hP, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hP, smul_zero, hord, h P hP, sub_self]
  have hdeg := spaceDegree_eq_zero_of_isDivOn hρ
  rw [map_zsmul, spaceDegree_hyperplane, smul_eq_mul, mul_one] at hdeg
  refine ⟨hφ, fun P _ => ?_⟩
  by_cases hP : P = hyperplane k n i
  · have := hord P
    rw [hP, ← hm, hdeg] at this
    rw [hP]
    omega
  · exact h P hP

/-- The divisor of the coordinate `Tₗ = X_{s l} / Xᵢ` of the chart `i` of `ℙⁿ⁺¹` is `H_{s l} - Hᵢ`, where `s = Fin.succAbove i` and `Hⱼ` is the hyperplane `Xⱼ = 0`. -/
theorem isDivOn_spaceCoord (i : Fin (n + 1 + 1)) (l : Fin (n + 1)) :
    IsDivOn (Finsupp.single (hyperplane k n (i.succAbove l)) 1 -
      Finsupp.single (hyperplane k n i) 1) (spaceCoord k (n + 1) i l) Set.univ := by
  classical
  obtain ⟨θ, hθ⟩ := exists_isDivOn_hyperplane_sub (k := k) (n := n) (i.succAbove l)
  obtain ⟨θ', hθ'⟩ := exists_isDivOn_hyperplane_sub (k := k) (n := n) i
  have h := hθ.mul (hθ'.zpow (-1))
  have he : Finsupp.single (hyperplane k n (i.succAbove l)) (1 : ℤ) -
      Finsupp.single (hyperplane k n 0) 1 + (-1 : ℤ) • (Finsupp.single (hyperplane k n i) 1 -
        Finsupp.single (hyperplane k n 0) 1) =
      Finsupp.single (hyperplane k n (i.succAbove l)) 1 - Finsupp.single (hyperplane k n i) 1 := by
    rw [neg_smul, one_smul]
    abel
  rw [he] at h
  refine isDivOn_of_ne_hyperplane (i := i) h
    ((map_ne_zero _).mpr (AffSpace.algebraMap_ne_zero (X_ne_zero l))) fun P hP => ?_
  obtain ⟨Q, rfl⟩ := exists_eq_spaceChartDivisor i (not_not.mp (mt eq_hyperplane_of_notMem hP))
  rw [ordAt_spaceChartDivisor, spaceCoord, RingEquiv.apply_symm_apply,
    ← spaceChartFun_of_succAbove (k := k) (rfl : i.succAbove l = i.succAbove l),
    ordAt_spaceChartFun, Finsupp.sub_apply, Finsupp.single_eq_of_ne hP, sub_zero]

end Coord

/-! ## The functions that vanish at a point -/

section Vanish

variable {X : NormalVariety k}

/-- The rational functions that vanish at `x`: the image of the maximal ideal of the stalk at `x` in the function field. -/
def vanishAt (x : X.toScheme) : Set (FF X) :=
  algebraMap (X.toScheme.presheaf.stalk x) (FF X) ''
    (IsLocalRing.maximalIdeal (X.toScheme.presheaf.stalk x) : Set _)

/-- The difference of two functions that vanish at `x` vanishes at `x`. -/
theorem sub_mem_vanishAt {x : X.toScheme} {a b : FF X} (ha : a ∈ vanishAt x)
    (hb : b ∈ vanishAt x) : a - b ∈ vanishAt x := by
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  exact ⟨s - t, Ideal.sub_mem _ hs ht, map_sub _ _ _⟩

/-- A function that is regular at `x` times a function that vanishes at `x` vanishes at `x`. -/
theorem mul_mem_vanishAt {x : X.toScheme} {r a : FF X} (hr : r ∈ stalkSubring x)
    (ha : a ∈ vanishAt x) : r * a ∈ vanishAt x := by
  obtain ⟨u, rfl⟩ := hr
  obtain ⟨s, hs, rfl⟩ := ha
  exact ⟨u * s, Ideal.mul_mem_left _ u hs, map_mul _ _ _⟩

/-- A unit of the stalk at `x` does not vanish at `x`. -/
theorem algebraMap_notMem_vanishAt {x : X.toScheme} {u : X.toScheme.presheaf.stalk x}
    (hu : IsUnit u) : algebraMap _ (FF X) u ∉ vanishAt x := by
  rintro ⟨s, hs, h⟩
  have hs1 : s = u := IsFractionRing.injective _ (FF X) h
  rw [hs1] at hs
  exact (IsLocalRing.mem_maximalIdeal _).mp hs hu

/-- The function `1` does not vanish at `x`. -/
theorem one_notMem_vanishAt (x : X.toScheme) : (1 : FF X) ∉ vanishAt x := by
  have h := algebraMap_notMem_vanishAt (x := x) isUnit_one
  rwa [map_one] at h

end Vanish

/-! ## Each prime divisor meets the open set -/

section Meet

/-- Let `x` be the point `y` of the chart `i` of `ℙⁿ`. If `Tₗ ^ d - a` vanishes at `x`, then `Tₗ ^ d - a` is in the prime ideal of `y`. -/
theorem pow_sub_C_mem_toPrime {m : ℕ} {i : Fin (m + 1)} {y : (affineSpace k m).toScheme}
    {x : (projectiveSpace k m).toScheme} (hx : spaceChart k m i y = x) {l : Fin m} {d : ℕ} {a : k}
    (h : spaceCoord k m i l ^ d - algebraMap k _ a ∈ vanishAt x) :
    X l ^ d - C a ∈ (AffSpace.toPrime y).asIdeal := by
  by_contra hmem
  have hxy : x ⤳ spaceChartHom i y := by
    rw [← hx]
    exact specializes_refl _
  have hC : (spaceChartEquiv k m i).symm
      (algebraMap (SpaceRing k m) (FF (affineSpace k m)) (C a)) =
        algebraMap k (FF (projectiveSpace k m)) a := by
    rw [RingEquiv.symm_apply_eq, spaceChartEquiv_algebraMap,
      IsScalarTower.algebraMap_apply k (SpaceRing k m) (FF (affineSpace k m))]
    rfl
  refine algebraMap_notMem_vanishAt (isUnit_spaceChartGerm i y hxy hmem) ?_
  rw [algebraMap_spaceChartGerm, map_sub, map_sub, hC, map_pow, map_pow]
  exact h

/-- Let `W` be an open set of `ℙⁿ⁺¹` that contains the point `y` of the chart `i`, with `1 ≤ height y`. Suppose that each function with no pole on `W` is a constant modulo the functions that vanish at `y`. Then each prime divisor `P` meets `W`.

If `P` does not meet `W`, let `d ≥ 1` be the degree of `P`. Let `g` and `g'` have the divisors `d Hᵢ - P` and `d H_{s l} - P`, with `g' = Tₗ ^ d g`. They have no pole on `W`, so `g - c` and `g' - c'` vanish at `y` for constants `c` and `c'`. The constant `c` is not zero, because `1 / g` is regular at `y`. So `Tₗ ^ d - c' / c` vanishes at `y`, for each `l`. Then the quotient of `k[T₀, ..., Tₙ]` by the prime of `y` is integral over `k`, and the height of `y` is zero. -/
theorem mem_of_forall_sub_mem_vanishAt {W : Set (projectiveSpace k (n + 1)).toScheme}
    (hW : IsOpen W) {i : Fin (n + 1 + 1)} {y : (affineSpace k (n + 1)).toScheme}
    {x : (projectiveSpace k (n + 1)).toScheme} (hx : spaceChart k (n + 1) i y = x)
    (hxW : x ∈ W) (hy : 1 ≤ height y)
    (H : ∀ φ : FF (projectiveSpace k (n + 1)), φ ≠ 0 →
      (∀ P : PrimeDivisor (projectiveSpace k (n + 1)), P.1 ∈ W → 0 ≤ ordAt φ P) →
      ∃ c : k, φ - algebraMap k _ c ∈ vanishAt x)
    (P : PrimeDivisor (projectiveSpace k (n + 1))) : P.1 ∈ W := by
  classical
  by_contra hP
  have hPQ : ∀ Q : PrimeDivisor (projectiveSpace k (n + 1)), Q.1 ∈ W →
      Finsupp.single P (1 : ℤ) Q = 0 := fun Q hQ =>
    Finsupp.single_eq_of_ne fun h => hP (h ▸ hQ)
  have hiQ : ∀ Q : PrimeDivisor (projectiveSpace k (n + 1)), Q.1 ⤳ x →
      Finsupp.single (hyperplane k n i) (1 : ℤ) Q = 0 := fun Q hQ =>
    Finsupp.single_eq_of_ne fun h => ne_hyperplane_of_specializes ⟨y, hx⟩ hQ h.symm
  have hnonneg : ∀ (j : Fin (n + 1 + 1)) (Q : PrimeDivisor (projectiveSpace k (n + 1))),
      0 ≤ Finsupp.single (hyperplane k n j) (1 : ℤ) Q := fun j Q => by
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  obtain ⟨ψ, hψ⟩ := isPrincipal_single_sub_hyperplane P
  obtain ⟨θ, hθ⟩ := exists_isDivOn_hyperplane_sub (k := k) (n := n) i
  set d := primeSpaceDegree P with hd
  -- the degree of `P` is positive
  have hd0 : d ≠ 0 := by
    intro h0
    have hψP : ∀ Q, ordAt ψ Q = Finsupp.single P (1 : ℤ) Q := fun Q => by
      rw [← hψ.2 Q trivial, Finsupp.sub_apply, h0, Nat.cast_zero, zero_smul, Finsupp.zero_apply,
        sub_zero]
    obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_ordAt_nonneg hψ.1 fun Q => by
      rw [hψP, Finsupp.single_apply]
      split_ifs <;> norm_num
    have := hψP P
    rw [hc, ordAt_algebraMap, Finsupp.single_eq_same] at this
    exact zero_ne_one this
  -- the function `g` with the divisor `d Hᵢ - P`
  let g := θ ^ (d : ℤ) * ψ ^ (-1 : ℤ)
  have hg := (hθ.zpow d).mul (hψ.zpow (-1))
  have hgQ : ∀ Q, ordAt g Q =
      d * Finsupp.single (hyperplane k n i) (1 : ℤ) Q - Finsupp.single P (1 : ℤ) Q := fun Q => by
    rw [← hg.2 Q trivial]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
    ring
  have hgW : ∀ Q : PrimeDivisor (projectiveSpace k (n + 1)), Q.1 ∈ W → 0 ≤ ordAt g Q :=
    fun Q hQ => by
      rw [hgQ, hPQ Q hQ, sub_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (hnonneg i Q)
  obtain ⟨c, hc⟩ := H g hg.1 hgW
  -- the constant `c` is not zero
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero] at hc
    have hinv : g⁻¹ ∈ stalkSubring x := by
      refine isHartogsAt_projectiveSpace x _ (inv_ne_zero hg.1) fun Q hQ => ?_
      rw [← zpow_neg_one, ordAt_zpow hg.1, hgQ, hiQ Q hQ, hPQ Q (hQ.mem_open hW hxW)]
      simp
    have := mul_mem_vanishAt hinv hc
    rw [inv_mul_cancel₀ hg.1] at this
    exact one_notMem_vanishAt x this
  -- each `Tₗ ^ d` is a constant modulo the prime of `y`
  have hX : ∀ l : Fin (n + 1), ∃ a : k, X l ^ d - C a ∈ (AffSpace.toPrime y).asIdeal := by
    intro l
    set η := spaceCoord k (n + 1) i l
    have hη := isDivOn_spaceCoord (k := k) i l
    let g' := η ^ (d : ℤ) * g
    have hg' := (hη.zpow d).mul hg
    have hg'W : ∀ Q : PrimeDivisor (projectiveSpace k (n + 1)), Q.1 ∈ W → 0 ≤ ordAt g' Q :=
      fun Q hQ => by
        rw [← hg'.2 Q trivial, Finsupp.add_apply, hg.2 Q trivial, hgQ, hPQ Q hQ,
          Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
        have := hnonneg (i.succAbove l) Q
        nlinarith
    obtain ⟨c', hc'⟩ := H g' hg'.1 hg'W
    have hηx : η ^ d ∈ stalkSubring x := hx ▸ Subring.pow_mem _ (spaceCoord_mem i l y) d
    have h1 := sub_mem_vanishAt hc' (mul_mem_vanishAt hηx hc)
    have h2 := mul_mem_vanishAt (algebraMap_mem_stalkSubring_projectiveSpace x c⁻¹) h1
    refine ⟨c' / c, pow_sub_C_mem_toPrime hx ?_⟩
    convert h2 using 1
    have hcF : algebraMap k (FF (projectiveSpace k (n + 1))) c ≠ 0 := (map_ne_zero _).mpr hc0
    simp only [g', zpow_natCast, map_div₀, map_inv₀]
    field_simp
    ring
  -- so the height of `y` is zero
  have hdim := MvPolynomial.ringKrullDim_quotient_le_zero_of_pow_sub_C_mem hd0 hX
  rw [AffSpace.ringKrullDim_quotient_toPrime] at hdim
  have h1 : ((1 : ℕ∞) : WithBot ℕ∞) ≤ (height y : WithBot ℕ∞) := WithBot.coe_le_coe.mpr hy
  have := h1.trans hdim
  exact absurd this (by decide)

/-- A curve of `ℙⁿ` is the point `y` of a chart, with `1 ≤ height y`. -/
theorem exists_spaceChart_eq_of_curve {m : ℕ} (C : Curve (projectiveSpace k m)) :
    ∃ (i : Fin (m + 1)) (y : (affineSpace k m).toScheme),
      spaceChart k m i y = C.1 ∧ 1 ≤ height y := by
  obtain ⟨c, hc⟩ := C
  have hmin : ¬ IsMin c := by
    rw [← height_eq_zero, hc]
    exact one_ne_zero
  obtain ⟨p, hpc⟩ := not_isMin_iff.mp hmin
  obtain ⟨i, y', rfl⟩ := exists_mem_range_spaceChart k m p
  obtain ⟨y, rfl⟩ : c ∈ Set.range (spaceChart k m i) :=
    (hpc.le : c ⤳ spaceChart k m i y').mem_open
      (spaceChart k m i).isOpenEmbedding.isOpen_range ⟨y', rfl⟩
  have hlt : y' < y := ⟨(spaceChart k m i).isOpenEmbedding.isInducing.specializes_iff.mp hpc.1,
    fun h => hpc.2 (h.map (spaceChart k m i).continuous)⟩
  exact ⟨i, y, rfl, le_add_self.trans (height_add_one_le hlt)⟩

/-- Let `W` be an open set of `ℙⁿ⁺¹` that contains a curve `C`. Suppose that each function with no pole on `W` is a constant modulo the functions that vanish at `C`. Then each function with no pole on `W` is a constant. By `MinimalModel.mem_of_forall_sub_mem_vanishAt`, each prime divisor meets `W`, so the function has no pole. -/
theorem exists_eq_algebraMap_of_sub_mem_vanishAt (C : Curve (projectiveSpace k (n + 1)))
    {W : Set (projectiveSpace k (n + 1)).toScheme} (hW : IsOpen W) (hCW : C.1 ∈ W)
    (H : ∀ φ : FF (projectiveSpace k (n + 1)), φ ≠ 0 →
      (∀ P : PrimeDivisor (projectiveSpace k (n + 1)), P.1 ∈ W → 0 ≤ ordAt φ P) →
      ∃ c : k, φ - algebraMap k _ c ∈ vanishAt C.1)
    {φ : FF (projectiveSpace k (n + 1))} (hφ : φ ≠ 0)
    (h : ∀ P : PrimeDivisor (projectiveSpace k (n + 1)), P.1 ∈ W → 0 ≤ ordAt φ P) :
    ∃ c : k, φ = algebraMap k _ c := by
  obtain ⟨i, y, hy, h1⟩ := exists_spaceChart_eq_of_curve C
  exact exists_eq_algebraMap_of_ordAt_nonneg hφ fun P =>
    h P (mem_of_forall_sub_mem_vanishAt hW hy hCW h1 H P)

end Meet

end MinimalModel
