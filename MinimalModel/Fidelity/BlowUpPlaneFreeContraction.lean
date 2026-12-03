/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.SurfaceHypotheses
import MinimalModel.Fidelity.BlowUpPlaneLine
import MinimalModel.Fidelity.BlowDownStep

/-!
# Fidelity: the check F2 of H4 on `F₁` with the blow-down

Check F2 of spec 06.3 asks for an instance of the hypotheses of each statement. This file gives an instance of the named hypothesis `FreeContraction` (H4) of `MinimalModel/Statements/Hypotheses.lean` on the blow-up `F₁` of `ℙ²` at a point. The divisor is the line `C₂` of `F₁`, the pullback of a line of `ℙ²` that does not pass through the blown-up point. The contraction is the blow-down `π : F₁ ⟶ ℙ²`. This is the shape of the contraction that step D3 of milestone S5 uses.

* The line `C₂` is free (`isFree_blowUpLine`). In each chart of `F₁`, a local equation of `C₂` gives a section of `C₂`. Its divisor is `C₂` minus some torus divisors that do not meet the chart, so the section does not vanish on the chart.
* The blow-down is a contraction (`isContraction_blowDown`). It is proper, the divisor `E + 2 F` is ample relative to it, and it gives isomorphisms of the sections.
* Over each point of `ℙ²`, `C₂` is principal on the inverse image of an open set (`exists_isDivOn_preimage_blowDown`). Over the charts `X₁ ≠ 0` and `X₂ ≠ 0` of `ℙ²`, the inverse image is the chart `1` or the chart `0` of `F₁`. The point `[1 : 0 : 0]` is in the chart `X₀ ≠ 0`, whose inverse image misses `D_a`, and the local equation `1 - S₀ S₁` of the chart `2` has the divisor `C₂ - D_a`.
* The intersection number of `C₂` with a curve `C` is `L(C) - F(C)`. Let `k` be algebraically closed of characteristic zero, and let `C` meet the chart `0` or the chart `1`. Then `L(C) - F(C)` is the degree of `C` against the vector `sᵢ - fᵢ`, and this degree is positive (`blowUpLDeg_sub_blowUpFDeg_pos`). The proof is the proof of `planeCurveDegree_pos` on `ℙ²`: a coordinate `t` of the chart is transcendental at `C`, and a place with a pole of `t` has its centre outside of the chart.
* The blow-down contracts a curve `C` exactly when `C₂ · C = 0` (`isContracted_blowDown_iff`). The blow-down contracts only `E`, and `C₂ · E = 0`. A curve that is not contracted meets the chart `0` or the chart `1`, so `C₂ · C > 0`.
* F2 for H4 on `F₁` with `L = C₂` and `f = π` (`freeContractionAt_blowUpPlane_line`).

The sources are Hartshorne, Algebraic Geometry, Section II.7 and Proposition V.3.2 (the blow-up of a point of `ℙ²` and the pullback of a line), and Kollár and Mori, Birational geometry of algebraic varieties, Theorem 3.7 (4) (the contraction of a free divisor).
-/

universe u

open AlgebraicGeometry CategoryTheory Order MvPolynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## Divisors of functions on an open set -/

section DivOn

variable {X : NormalVariety k} {D : Divisor ℤ X} {P₁ P₂ : PrimeDivisor X} {φ : FF X}
  {U : Set X.toScheme}

/-- Let `D - P₁` be the divisor of `φ`, and let no prime divisor with its generic point in `U` be `P₁`. Then `D` is the divisor of `φ` on `U`. -/
theorem IsDivOn.of_sub_single (h : IsDivOn (D - Finsupp.single P₁ 1) φ Set.univ)
    (h₁ : ∀ P : PrimeDivisor X, P.1 ∈ U → P ≠ P₁) : IsDivOn D φ U :=
  ⟨h.1, fun P hP => by
    rw [← h.2 P (Set.mem_univ _), Finsupp.sub_apply, Finsupp.single_eq_of_ne (h₁ P hP), sub_zero]⟩

/-- Let `D - P₁ - P₂` be the divisor of `φ`, and let no prime divisor with its generic point in `U` be `P₁` or `P₂`. Then `D` is the divisor of `φ` on `U`. -/
theorem IsDivOn.of_sub_single_sub_single
    (h : IsDivOn (D - Finsupp.single P₁ 1 - Finsupp.single P₂ 1) φ Set.univ)
    (h₁ : ∀ P : PrimeDivisor X, P.1 ∈ U → P ≠ P₁) (h₂ : ∀ P : PrimeDivisor X, P.1 ∈ U → P ≠ P₂) :
    IsDivOn D φ U :=
  ⟨h.1, fun P hP => by
    rw [← h.2 P (Set.mem_univ _), Finsupp.sub_apply, Finsupp.sub_apply,
      Finsupp.single_eq_of_ne (h₁ P hP), Finsupp.single_eq_of_ne (h₂ P hP), sub_zero, sub_zero]⟩

end DivOn

/-! ## The torus divisors in a chart -/

section Torus

/-- Let the generic point of `P` be in the chart `c`, and let the vertex of the chart `c` have a nonzero exponent at `x`. Then `P` is not the torus divisor `x = 0`. -/
theorem ne_blowUpTorusPrime {P : PrimeDivisor (blowUpPlane k)} {c x : Fin 4}
    (hP : P.1 ∈ Set.range (blowUpChart k c)) (h : blowUpGenVec c.castSucc x ≠ 0) :
    P ≠ blowUpTorusPrime k x := by
  rintro rfl
  exact h ((blowUpTorusPrime_mem_iff c x).mp hP)

/-- Let the generic point of `P` be in the chart `c`, and let the vertex of the chart `c` have a nonzero exponent at `x`. Then the coefficient of the torus divisor `x = 0` at `P` is zero. -/
theorem single_blowUpTorusPrime_of_mem_range {P : PrimeDivisor (blowUpPlane k)} {c x : Fin 4}
    (hP : P.1 ∈ Set.range (blowUpChart k c)) (h : blowUpGenVec c.castSucc x ≠ 0) :
    Finsupp.single (blowUpTorusPrime k x) (1 : ℤ) P = 0 :=
  Finsupp.single_eq_of_ne (ne_blowUpTorusPrime hP h)

end Torus

/-! ## The line `C₂` is free -/

section Free

/-- The line `C₂` of `F₁` is free. At a point of the chart `c`, the local equation of `C₂` in the chart `c` gives a section of `C₂`. Its divisor is `C₂` minus torus divisors that do not meet the chart `c`: `E + F` for the chart `0`, `E + D_b` for the chart `1` and `D_a` for the charts `2` and `3`. -/
theorem isFree_blowUpLine : IsFree (Finsupp.single (blowUpLine k) (1 : ℤ)) := by
  refine ⟨isCartier_blowUpPlane _, fun x => ?_⟩
  obtain ⟨c, hc⟩ := exists_mem_range_blowUpChart k x
  have hne : ∀ {P : PrimeDivisor (blowUpPlane k)}, P.1 ⤳ x → P.1 ∈ Set.range (blowUpChart k c) :=
    fun hP => hP.mem_open (blowUpChart k c).opensRange.isOpen hc
  fin_cases c
  · refine ⟨blowUpFun (X 0 - X 1 : PlaneRing k) ^ (-1 : ℤ),
      Finsupp.single (blowUpTorusPrime k 3) 1 + Finsupp.single (blowUpTorusPrime k 2) 1, ?_,
      add_nonneg (Finsupp.single_nonneg.mpr zero_le_one) (Finsupp.single_nonneg.mpr zero_le_one),
      Set.mem_univ x, fun P hP => ?_⟩
    · have h := isDivOn_blowUpLine (k := k)
      rw [← blowUpTorusPrime_three, ← blowUpTorusPrime_two] at h
      convert h.zpow (-1) using 1
      rw [neg_one_smul]
      abel
    · rw [Finsupp.add_apply, single_blowUpTorusPrime_of_mem_range (x := 3) (hne hP) (by decide),
        single_blowUpTorusPrime_of_mem_range (x := 2) (hne hP) (by decide), add_zero]
  · refine ⟨(blowUpPlaneChart k 1).fn (X 0 - 1) ^ (-1 : ℤ),
      Finsupp.single (blowUpTorusPrime k 3) 1 + Finsupp.single (blowUpTorusPrime k 1) 1, ?_,
      add_nonneg (Finsupp.single_nonneg.mpr zero_le_one) (Finsupp.single_nonneg.mpr zero_le_one),
      Set.mem_univ x, fun P hP => ?_⟩
    · have h := isDivOn_blowUpLine_one (k := k)
      rw [← blowUpTorusPrime_three] at h
      convert h.zpow (-1) using 1
      rw [neg_one_smul]
      abel
    · rw [Finsupp.add_apply, single_blowUpTorusPrime_of_mem_range (x := 3) (hne hP) (by decide),
        single_blowUpTorusPrime_of_mem_range (x := 1) (hne hP) (by decide), add_zero]
  · refine ⟨(blowUpPlaneChart k 2).fn (1 - X 0 * X 1) ^ (-1 : ℤ),
      Finsupp.single (blowUpTorusPrime k 0) 1, ?_, Finsupp.single_nonneg.mpr zero_le_one,
      Set.mem_univ x, fun P hP => single_blowUpTorusPrime_of_mem_range (x := 0) (hne hP) (by decide)⟩
    convert (isDivOn_blowUpLine_two (k := k)).zpow (-1) using 1
    rw [neg_one_smul]
    abel
  · refine ⟨(blowUpPlaneChart k 3).fn (1 - X 0) ^ (-1 : ℤ),
      Finsupp.single (blowUpTorusPrime k 0) 1, ?_, Finsupp.single_nonneg.mpr zero_le_one,
      Set.mem_univ x, fun P hP => single_blowUpTorusPrime_of_mem_range (x := 0) (hne hP) (by decide)⟩
    convert (isDivOn_blowUpLine_three (k := k)).zpow (-1) using 1
    rw [neg_one_smul]
    abel

end Free

/-! ## The blow-down and the line `C₂` -/

section BlowDown

/-- The blow-down `π : F₁ ⟶ ℙ²` is a contraction. It is proper, the divisor `E + 2 F` is ample relative to it, and it gives isomorphisms of the sections over each open set of `ℙ²`. -/
theorem isContraction_blowDown :
    IsContraction (X := blowUpPlane k) (Z := projectivePlane k) (blowDown k) :=
  ⟨⟨by exact (inferInstance : IsProper (blowDown k)), _,
    IsRelAmple.of_str (Z := projectivePlane k) _ isRelAmple_blowUpTorus⟩, isIso_blowDown_app⟩

/-- Each point `y` of `ℙ²` has an open neighbourhood `V` such that `C₂` is principal on the inverse image of `V`. For `y` in the chart `X₁ ≠ 0` or `X₂ ≠ 0` of `ℙ²`, the inverse image is the chart `1` or `0` of `F₁`, and the local equation of `C₂` in this chart has the divisor `C₂` minus torus divisors that do not meet the chart. The other points are in the chart `X₀ ≠ 0`. Its inverse image misses `D_a`, because `D_a` is the line `R₀ = 0` of the chart `1` and `X₀ = 0` on the image of this line. There the local equation `1 - S₀ S₁` of the chart `2` has the divisor `C₂ - D_a`. -/
theorem exists_isDivOn_preimage_blowDown (y : (projectivePlane k).toScheme) :
    ∃ V : (projectivePlane k).toScheme.Opens, y ∈ V ∧ ∃ φ : FF (blowUpPlane k),
      IsDivOn (Finsupp.single (blowUpLine k) 1) φ
        (blowDown k ⁻¹ᵁ V : Set (blowUpPlane k).toScheme) := by
  by_cases h1 : y ∈ Set.range (planeChart k (0 : Fin 2).succ)
  · have hc : ∀ P : PrimeDivisor (blowUpPlane k),
        P.1 ∈ (blowDown k ⁻¹ᵁ (planeChart k (0 : Fin 2).succ).opensRange : Set (BlP2 k)) →
          P.1 ∈ Set.range (blowUpChart k 1) := fun P hP => mem_range_blowUpChart_of_blowDown 0 hP
    refine ⟨(planeChart k (0 : Fin 2).succ).opensRange, h1, (blowUpPlaneChart k 1).fn (X 0 - 1),
      IsDivOn.of_sub_single_sub_single isDivOn_blowUpLine_one (fun P hP => ?_) (fun P hP => ?_)⟩
    · exact (ne_blowUpTorusPrime (x := 3) (hc P hP) (by decide) : P ≠ blowUpExceptional k)
    · exact ne_blowUpTorusPrime (x := 1) (hc P hP) (by decide)
  by_cases h2 : y ∈ Set.range (planeChart k (1 : Fin 2).succ)
  · have hc : ∀ P : PrimeDivisor (blowUpPlane k),
        P.1 ∈ (blowDown k ⁻¹ᵁ (planeChart k (1 : Fin 2).succ).opensRange : Set (BlP2 k)) →
          P.1 ∈ Set.range (blowUpChart k 0) := fun P hP => mem_range_blowUpChart_of_blowDown 1 hP
    refine ⟨(planeChart k (1 : Fin 2).succ).opensRange, h2, blowUpFun (X 0 - X 1 : PlaneRing k),
      IsDivOn.of_sub_single_sub_single isDivOn_blowUpLine (fun P hP => ?_) (fun P hP => ?_)⟩
    · exact (ne_blowUpTorusPrime (x := 3) (hc P hP) (by decide) : P ≠ blowUpExceptional k)
    · exact (ne_blowUpTorusPrime (x := 2) (hc P hP) (by decide) : P ≠ blowUpFibre k)
  have h : ∀ j : Fin 2, y ∉ Set.range (planeChart k j.succ) := fun j => by
    fin_cases j
    · exact h1
    · exact h2
  obtain ⟨w, hw, -⟩ := exists_of_notMem_planeChart h
  refine ⟨(planeChart k 0).opensRange, (⟨w, hw⟩ : y ∈ Set.range (planeChart k 0)),
    (blowUpPlaneChart k 2).fn (1 - X 0 * X 1),
    IsDivOn.of_sub_single isDivOn_blowUpLine_two fun P hP => ?_⟩
  rintro rfl
  have hA : blowDown k (blowUpChart k 1 (coordDivisor k 0).1) ∈ Set.range (planeChart k 0) := by
    rw [← blowUpACurve_eq]
    exact hP
  have e : blowDown k (blowUpChart k 1 (coordDivisor k 0).1) =
      planeChart k 1 (coordDivisor k 0).1 :=
    blowDown_blowUpChart_blowDownLift 0 _
  rw [e] at hA
  refine (planeChart_mem_range_iff (k := k) 1 0 _).mp hA ?_
  change (X 0 : PlaneRing k) ∈ Ideal.span {X 0}
  exact Ideal.mem_span_singleton_self _

end BlowDown

/-! ## The degree of a curve against `sᵢ - fᵢ` -/

section Degree

variable {C : Curve (blowUpPlane k)}

/-- The monomial of `n + n'` is the product of the monomials of `n` and `n'`. -/
theorem torusMono_add (c : Fin 4) (n n' : Fin 4 → ℕ) :
    torusMono k c (n + n') = torusMono k c n * torusMono k c n' := by
  simp only [torusMono, Pi.add_apply, pow_add]
  ring

/-- The germ of the monomial of `n + n'` is the product of the germs of the monomials of `n` and `n'`. -/
theorem blowUpGerm_add (x : (blowUpPlane k).toScheme) (j : Fin 4) (n n' : Fin 4 → ℕ) :
    blowUpGerm x j (n + n') = blowUpGerm x j n * blowUpGerm x j n' := by
  unfold blowUpGerm
  split_ifs
  · rw [torusMono_add, map_mul]
  · rw [mul_one]

/-- Let `n` and `n'` be at most the vertex of the first chart of `C`. Then the order of the monomial of `n + n'` at a place is the sum of the orders of the monomials of `n` and `n'`. -/
theorem blowUpOrder_add (w : Place C) {n n' : Fin 4 → ℕ}
    (hn : n ≤ blowUpGenVec (blowUpFirstChart C.1).castSucc)
    (hn' : n' ≤ blowUpGenVec (blowUpFirstChart C.1).castSucc) :
    blowUpOrder w (n + n') = blowUpOrder w n + blowUpOrder w n' := by
  rw [blowUpOrder, blowUpOrder, blowUpOrder, blowUpGerm_add, map_mul, map_mul,
    WithZero.log_mul ((Valuation.ne_zero_iff _).mpr (residue_blowUpGerm_ne_zero _ _ hn))
      ((Valuation.ne_zero_iff _).mpr (residue_blowUpGerm_ne_zero _ _ hn')), neg_add]

/-- Let `k` have characteristic zero, and let `n` and `n'` be at most the vertex of the first chart of `C`. Then the degree of `C` against `n + n'` is the sum of the degrees against `n` and `n'`. -/
theorem blowUpCurveDegree_add [CharZero k] (C : Curve (blowUpPlane k)) {n n' : Fin 4 → ℕ}
    (hn : n ≤ blowUpGenVec (blowUpFirstChart C.1).castSucc)
    (hn' : n' ≤ blowUpGenVec (blowUpFirstChart C.1).castSucc) :
    blowUpCurveDegree C (n + n') = blowUpCurveDegree C n + blowUpCurveDegree C n' := by
  have hf : ∀ {m : Fin 4 → ℕ}, m ≤ blowUpGenVec (blowUpFirstChart C.1).castSucc →
      (Function.support fun w : Place C => blowUpOrder w m * (w.degree : ℤ)).Finite := fun hm =>
    (finite_support_blowUpOrder C hm).subset (Function.support_mul_subset_left _ _)
  have h := finsum_add_distrib (hf hn) (hf hn')
  rw [blowUpCurveDegree, blowUpCurveDegree, blowUpCurveDegree, ← h]
  exact finsum_congr fun w => by rw [blowUpOrder_add w hn hn', add_mul]

/-- Let `n` be at most the vertex of the first chart of `C`. Then the order of the monomial of `n` at a place is not negative. The monomial is a polynomial of the chart of the centre of the place. -/
theorem blowUpOrder_nonneg (w : Place C) {n : Fin 4 → ℕ}
    (hn : n ≤ blowUpGenVec (blowUpFirstChart C.1).castSucc) : 0 ≤ blowUpOrder w n := by
  obtain ⟨h, hc⟩ := w.isPlaceCentre_blowUpCentre
  obtain ⟨yp, hyp⟩ := mem_range_blowUpFirstChart w.blowUpCentre
  obtain ⟨y, hy⟩ := mem_range_of_blowUpCentre w
  have hle : w.1 ((blowUpPlane k).toScheme.residue C.1
      (blowUpGerm C.1 (blowUpFirstChart w.blowUpCentre) n)) ≤ 1 := by
    rw [blowUpGerm_of_mem n hy, (blowUpPlaneChart k (blowUpFirstChart w.blowUpCentre)).germ_eq _
      (h.trans (specializes_of_eq hyp.symm))]
    exact (blowUpPlaneChart k _).le_one_germ w hc hyp _ _
  have hne : w.1 ((blowUpPlane k).toScheme.residue C.1
      (blowUpGerm C.1 (blowUpFirstChart w.blowUpCentre) n)) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (residue_blowUpGerm_ne_zero _ _ hn)
  have hlog := (WithZero.log_le_log hne one_ne_zero).mpr hle
  rw [WithZero.log_one] at hlog
  rw [blowUpOrder]
  omega

/-- The vertex `sᵢ` of the chart `i` minus the fibre vector `fᵢ`. For the chart `0` it is `c e`, and for the chart `1` it is `b e`. -/
def blowUpLineVec (i : Fin 4) : Fin 4 → ℕ :=
  blowUpGenVec i.castSucc - blowUpFibreVec i

/-- The vector `sᵢ - fᵢ` is at most the vertex `sᵢ`. -/
theorem blowUpLineVec_le (i : Fin 4) : blowUpLineVec i ≤ blowUpGenVec i.castSucc :=
  fun x => show blowUpGenVec i.castSucc x - blowUpFibreVec i x ≤ _ from Nat.sub_le _ _

/-- The vertex `sᵢ` is `fᵢ + (sᵢ - fᵢ)`. -/
theorem blowUpGenVec_eq_add (i : Fin 4) :
    blowUpGenVec i.castSucc = blowUpFibreVec i + blowUpLineVec i := by
  funext x
  have h : blowUpFibreVec i x ≤ blowUpGenVec i.castSucc x := blowUpFibreVec_le i x
  simp only [Pi.add_apply, blowUpLineVec, Pi.sub_apply]
  omega

/-- For the charts `0` and `1`, the vector `sᵢ - fᵢ` has the same variables as the vertex `sᵢ`. -/
theorem blowUpLineVec_ne_zero {i : Fin 4} (hi : i = 0 ∨ i = 1) (x : Fin 4)
    (hx : blowUpGenVec i.castSucc x ≠ 0) : blowUpLineVec i x ≠ 0 := by
  rcases hi with rfl | rfl <;> revert hx <;> fin_cases x <;> decide

/-- At a curve `C` of `F₁`, the map from `k` to the residue field is not onto. Otherwise the coordinates of a chart are constants at `C`, so `C` is a closed point of the chart. -/
theorem not_surjective_toResidueField_blowUpPlane (C : Curve (blowUpPlane k)) :
    ¬Function.Surjective ((blowUpPlane k).toResidueField C.1) := by
  intro hsurj
  have h0 : 0 < Order.height C.1 := by
    rw [C.2]
    exact zero_lt_one
  obtain ⟨z, hz⟩ := not_isMin_iff.mp (Order.height_pos.mp h0)
  obtain ⟨j, y', rfl⟩ := exists_mem_range_blowUpChart k z
  have hCz : C.1 ⤳ blowUpChart k j y' := hz.le
  obtain ⟨yC, hyC⟩ : C.1 ∈ Set.range (blowUpChart k j) :=
    hCz.mem_open (blowUpChart k j).opensRange.isOpen ⟨y', rfl⟩
  have hc : ∀ l : Fin 2, ∃ c : k,
      (X l - MvPolynomial.C c : PlaneRing k) ∈ (toPlanePrime yC).asIdeal := fun l => by
    obtain ⟨c, hc⟩ := hsurj ((blowUpPlane k).toScheme.residue C.1
      ((blowUpPlaneChart k j).germ yC (specializes_of_eq hyC.symm) (X l)))
    refine ⟨c, ((blowUpPlaneChart k j).residue_germ_eq_zero_iff yC hyC _).mp ?_⟩
    rw [map_sub, map_sub, PlaneChart.residue_germ_C, hc, sub_self]
  choose c hc using hc
  have hsp : yC ⤳ y' := (blowUpChart k j).isOpenEmbedding.isInducing.specializes_iff.mp (by
    rw [hyC]
    exact hCz)
  have hle : (toPlanePrime yC).asIdeal ≤ (toPlanePrime y').asIdeal :=
    (PrimeSpectrum.le_iff_specializes (toPlanePrime yC) (toPlanePrime y')).mpr hsp
  have heq : toPlanePrime y' = toPlanePrime yC := PrimeSpectrum.ext (le_antisymm
    (MvPolynomial.le_of_X_sub_C_mem c hc hle (toPlanePrime y').isPrime.ne_top) hle)
  have heq' : y' = yC := heq
  exact hz.ne (by
    rw [heq']
    exact hyC)

variable [IsAlgClosed k] [CharZero k]

/-- Let `k` be algebraically closed of characteristic zero, and let the first chart `i` of `C` be the chart `0` or `1`. Then some place `w` of `C` of degree one has a positive order of the monomial of `sᵢ - fᵢ`. A coordinate `t` of the chart `i` is transcendental at `C`, and a place `w` with `w t > 1` has its centre outside of the chart `i`. So the monomial of `sᵢ` is in the prime ideal of the centre, in the chart of the centre, and the monomial of `sᵢ - fᵢ` has the same variables. -/
theorem exists_blowUpOrder_lineVec_pos (C : Curve (blowUpPlane k)) {i : Fin 4}
    (hiC : blowUpFirstChart C.1 = i) (hi : i = 0 ∨ i = 1) :
    ∃ w : Place C, 0 < blowUpOrder w (blowUpLineVec i) ∧ w.degree = 1 := by
  let φ := blowUpPlaneChart k i
  let : Algebra k ((blowUpPlane k).toScheme.residueField C.1) :=
    ((blowUpPlane k).toResidueField C.1).toAlgebra
  have hC : C.1 ∈ Set.range (blowUpChart k i) := by
    rw [← hiC]
    exact mem_range_blowUpFirstChart C.1
  obtain ⟨y, hy⟩ := hC
  have hs : C.1 ⤳ φ.hom y := specializes_of_eq hy.symm
  -- a coordinate of the chart is transcendental at `C`
  have htr : ∃ l : Fin 2, Transcendental k
      ((blowUpPlane k).toScheme.residue C.1 (φ.germ y hs (X l))) := by
    by_contra hno
    have halg : ∀ l : Fin 2, IsIntegral k
        ((blowUpPlane k).toScheme.residue C.1 (φ.germ y hs (X l))) :=
      fun l => isAlgebraic_iff_isIntegral.mp (not_not.mp fun h => hno ⟨l, h⟩)
    have hint : ∀ f : PlaneRing k, IsIntegral k
        ((blowUpPlane k).toScheme.residue C.1 (φ.germ y hs f)) := fun f => by
      induction f using MvPolynomial.induction_on with
      | C a =>
        rw [PlaneChart.residue_germ_C]
        exact isIntegral_algebraMap
      | add p q hp hq =>
        rw [map_add, map_add]
        exact hp.add hq
      | mul_X p l hp =>
        rw [map_mul, map_mul]
        exact hp.mul (halg l)
    refine not_surjective_toResidueField_blowUpPlane C
      (IsAlgClosed.ringHom_bijective_of_isIntegral ((blowUpPlane k).toResidueField C.1)
        fun z => ?_).2
    obtain ⟨a, b, hb, hab⟩ := φ.exists_residue_germ y hy z
    have hz : z = (blowUpPlane k).toScheme.residue C.1 (φ.germ y hs a) *
        ((blowUpPlane k).toScheme.residue C.1 (φ.germ y hs b))⁻¹ := by
      rw [← hab, mul_inv_cancel_right₀ hb]
    rw [hz]
    exact (hint a).mul (isAlgebraic_iff_isIntegral.mp (IsAlgebraic.inv_iff.mpr (hint b).isAlgebraic))
  obtain ⟨l, ht⟩ := htr
  set t := (blowUpPlane k).toScheme.residue C.1 (φ.germ y hs (X l)) with ht_def
  have ht0 : t ≠ 0 := fun h => ht (by
    rw [h]
    exact isAlgebraic_zero)
  have ht' : Transcendental k t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
  -- a place at a pole of `t`
  obtain ⟨h1, h2⟩ := φ.essFiniteType_and_trdeg_residueField height_genericPoint_blowUpPlane C
    ⟨y, hy⟩
  obtain ⟨v, hv1, ⟨π, hπ⟩, hvt, hres⟩ := Valuation.exists_lt_one_of_transcendental h2 ht'
  let w : Place C := ⟨v, hv1, π, hπ⟩
  have hvt1 : ¬v t ≤ 1 := fun hle => by
    have h := mul_le_of_le_one_left' (a := v t⁻¹) hle
    rw [← map_mul, mul_inv_cancel₀ ht0, map_one] at h
    exact absurd hvt (not_lt.mpr h)
  -- the centre of `w` is not in the chart `i`
  obtain ⟨h, hc⟩ := w.isPlaceCentre_blowUpCentre
  have hnot : w.blowUpCentre ∉ Set.range (blowUpChart k i) := fun ⟨y'', hy''⟩ =>
    hvt1 (by
      rw [ht_def, φ.germ_eq hs (h.trans (specializes_of_eq hy''.symm))]
      exact φ.le_one_germ w hc hy'' _ _)
  -- the monomial of `sᵢ - fᵢ` is in the prime ideal of the centre
  obtain ⟨yp, hyp⟩ := mem_range_blowUpFirstChart w.blowUpCentre
  have h' : C.1 ⤳ (blowUpPlaneChart k (blowUpFirstChart w.blowUpCentre)).hom yp :=
    h.trans (specializes_of_eq hyp.symm)
  have hvert : torusMono k (blowUpFirstChart w.blowUpCentre) (blowUpGenVec i.castSucc) ∈
      (toPlanePrime yp).asIdeal := by
    by_contra hX
    have hmem := (blowUpChart_mem_range_iff (blowUpFirstChart w.blowUpCentre) i yp).mpr (by
      rwa [monomial_expMap_eq_torusMono, blowUpGen_val])
    rw [hyp] at hmem
    exact hnot hmem
  have hline : torusMono k (blowUpFirstChart w.blowUpCentre) (blowUpLineVec i) ∈
      (toPlanePrime yp).asIdeal := by
    by_contra hno
    exact torusMono_notMem_of_imp hno (fun t => blowUpLineVec_ne_zero hi _) hvert
  -- the order of the monomial of `sᵢ - fᵢ` at `w` is positive
  obtain ⟨yC, hyC⟩ := mem_range_of_blowUpCentre w
  have hlt : w.1 ((blowUpPlane k).toScheme.residue C.1
      (blowUpGerm C.1 (blowUpFirstChart w.blowUpCentre) (blowUpLineVec i))) < 1 := by
    rw [blowUpGerm_of_mem _ hyC,
      (blowUpPlaneChart k (blowUpFirstChart w.blowUpCentre)).germ_eq _ h']
    exact (blowUpPlaneChart k (blowUpFirstChart w.blowUpCentre)).lt_one_germ w hc hyp h' hline
  have hne0 : w.1 ((blowUpPlane k).toScheme.residue C.1
      (blowUpGerm C.1 (blowUpFirstChart w.blowUpCentre) (blowUpLineVec i))) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (residue_blowUpGerm_ne_zero _ _ (by
      rw [hiC]
      exact blowUpLineVec_le i))
  have hlog := (WithZero.log_lt_log hne0 one_ne_zero).mpr hlt
  rw [WithZero.log_one] at hlog
  refine ⟨w, ?_, Place.degree_eq_one w fun a ha => hres a ha⟩
  rw [blowUpOrder]
  omega

/-- Let `k` be algebraically closed of characteristic zero, and let the first chart `i` of `C` be the chart `0` or `1`. Then `L(C) - F(C) > 0`. The difference is the degree of `C` against `sᵢ - fᵢ`, a sum of orders that are not negative, and one of the orders is positive. -/
theorem blowUpLDeg_sub_blowUpFDeg_pos (C : Curve (blowUpPlane k))
    (hi : blowUpFirstChart C.1 = 0 ∨ blowUpFirstChart C.1 = 1) :
    0 < blowUpLDeg C - blowUpFDeg C := by
  obtain ⟨w, hw, hdeg⟩ := exists_blowUpOrder_lineVec_pos C rfl hi
  have hle := blowUpLineVec_le (blowUpFirstChart C.1)
  rw [blowUpLDeg, blowUpFDeg, blowUpGenVec_eq_add,
    blowUpCurveDegree_add C (blowUpFibreVec_le _) hle, add_sub_cancel_left]
  have hfin : (Function.support fun w' : Place C =>
      blowUpOrder w' (blowUpLineVec (blowUpFirstChart C.1)) * (w'.degree : ℤ)).Finite :=
    (finite_support_blowUpOrder C hle).subset (Function.support_mul_subset_left _ _)
  calc 0 < blowUpOrder w (blowUpLineVec (blowUpFirstChart C.1)) * (w.degree : ℤ) := by
        rw [hdeg, Nat.cast_one, mul_one]
        exact hw
    _ ≤ blowUpCurveDegree C (blowUpLineVec (blowUpFirstChart C.1)) :=
        single_le_finsum w hfin fun w' => mul_nonneg (blowUpOrder_nonneg w' hle) (Nat.cast_nonneg _)

end Degree

/-! ## F2 for H4 on `F₁` with the blow-down -/

section Contraction

variable [IsAlgClosed k] [CharZero k]

/-- Let `k` be algebraically closed of characteristic zero. The blow-down contracts a curve `C` of `F₁` exactly when `C₂ · C = 0`. The blow-down contracts only `E`, and `C₂ · E = L(E) - F(E) = 0`. A curve that the blow-down does not contract meets the chart `0` or the chart `1`, so `C₂ · C = L(C) - F(C) > 0`. -/
theorem isContracted_blowDown_iff (C : Curve (blowUpPlane k)) :
    IsContracted (X := blowUpPlane k) (blowDown k) C ↔
      IsIntersectionNumber (Finsupp.single (blowUpLine k) (1 : ℤ)) C 0 := by
  have hInt := isIntersectionNumber_blowUpPlane (Finsupp.single (blowUpLine k) (1 : ℤ)) C
    (a := 1) (b := 1) (by
      rw [one_smul, one_smul]
      exact ⟨_, isDivOn_blowUpLine⟩)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain rfl := eq_blowUpECurve_of_isContracted h
    rw [blowUpLDeg_blowUpECurve, blowUpFDeg_blowUpECurve] at hInt
    have e : (1 : ℤ) * 1 + (1 - 2 * 1) * 1 = 0 := by norm_num
    rwa [e] at hInt
  · by_cases hm : ∃ j : Fin 2, C.1 ∈ Set.range (blowUpChart k (blowDownLift j))
    · exfalso
      have hi : blowUpFirstChart C.1 = 0 ∨ blowUpFirstChart C.1 = 1 := by
        obtain ⟨j, hj⟩ := hm
        by_cases h0 : C.1 ∈ Set.range (blowUpChart k 0)
        · left
          rw [blowUpFirstChart, if_pos h0]
        · right
          have h1 : C.1 ∈ Set.range (blowUpChart k 1) := by
            fin_cases j
            · exact hj
            · exact absurd hj h0
          rw [blowUpFirstChart, if_neg h0, if_pos h1]
      have hEq := IsIntersectionNumber.eq_blowUpPlane h hInt
      have hpos := blowUpLDeg_sub_blowUpFDeg_pos C hi
      linarith
    · push Not at hm
      exact isClosed_singleton_of_notMem_planeChart fun j hj =>
        hm j (mem_range_blowUpChart_of_blowDown j hj)

/-- F2 for H4 on `F₁` with `L = C₂` and `f` the blow-down. Let `k` be algebraically closed of characteristic zero. Then `F₁` is projective, the line `C₂`, the pullback of a line of `ℙ²`, is free, and the blow-down `π : F₁ ⟶ ℙ²` is a contraction for it. The target `ℙ²` is projective, `π` contracts a curve `C` exactly when `C₂ · C = 0`, and `C₂` is principal on the inverse image of a neighbourhood of each point of `ℙ²` (Kollár and Mori, Theorem 3.7 (4)). -/
theorem freeContractionAt_blowUpPlane_line :
    IsProjective (blowUpPlane k) ∧ IsFree (Finsupp.single (blowUpLine k) (1 : ℤ)) ∧
      FreeContractionAt (blowUpPlane k) (Finsupp.single (blowUpLine k) (1 : ℤ)) :=
  ⟨isProjective_blowUpPlane, isFree_blowUpLine, projectivePlane k, blowDown k,
    blowDown_comp_P2Str, isContraction_blowDown, isProjective_projectivePlane,
    isContracted_blowDown_iff, exists_isDivOn_preimage_blowDown⟩

end Contraction

end MinimalModel
