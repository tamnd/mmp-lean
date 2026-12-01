/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.FlopSpaceIntersection
import MinimalModel.Fidelity.FlopSpaceCurve
import MinimalModel.Fidelity.FlopSpaceKlt

/-!
# The intersection numbers of the flopping curve of the small resolution

This file computes the intersection numbers of the curve `C = D₂ ∩ D₄` (`MinimalModel.flopCurve`) of the small resolution `X` of the projective quadric cone, with the intersection data `MinimalModel.flopIntersectionData`. The method is the method of `MinimalModel/Fidelity/BlowUpPlaneIntersection.lean` for the curves `E` and `F` of `F₁`.

* The degree against a coordinate: let `C` be the axis `Tₘ = 0, m ≠ l` of the chart `j₃`, and let `C` be in the charts `j₁` and `j₃` only. Let the monomial of `n` be `1` in the chart `j₁` and `Tₗ ^ m` in the chart `j₃`, and let `Tₗ` of the chart `j₃` times a coordinate of the chart `j₁` be `1`. Then the degree of `C` against `n` is `m` (`MinimalModel.flopCurveDegree_eq_of_axis`).
* The two degrees of `C`: the last chart of `C` is the chart `5`, so `A(C)` is the degree against `D₁` and `M(C)` the degree against `D₀`. The monomial of `D₀` is `1` in the charts `4` and `5`, so `M(C) = 0` (`MinimalModel.flopMDeg_flopCurve`). The monomial of `D₁` is `1` in the chart `5` and the coordinate `T₀` of the axis `C` in the chart `4`, so `A(C) = 1` (`MinimalModel.flopADeg_flopCurve`).
* Let `k` have characteristic zero. Then `D₃ · C = 1`, `D₄ · C = -1` and `K · C = 0` for the canonical divisor `K = -3 D₃ - 3 D₄` (`MinimalModel.dot_flopThree_flopCurve`, `MinimalModel.dot_flopFour_flopCurve`, `MinimalModel.dot_flopSpaceCanonical_flopCurve`). So `C` is a flopping curve: `K` is trivial on `C`.
-/

universe u

open AlgebraicGeometry CategoryTheory Order MvPolynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The degree against a coordinate -/

section Degree

variable {C : Curve (flopSpace k)}

/-- Let `C` be the axis `Tₘ = 0, m ≠ l` of the chart `j₃`, and let `C` be in the charts `j₁` and `j₃` only. Let the monomial of `n` be `1` in the chart `j₁` and `Tₗ ^ m` in the chart `j₃`, and let `Tₗ` of the chart `j₃` times `Tₗ'` of the chart `j₁` be `1`. Then the degree of `C` against `n` is `m`. -/
theorem flopCurveDegree_eq_of_axis {n : Fin 5 → ℕ} {j₁ j₃ : Fin 6} {l l' : Fin 3} (m : ℕ)
    (hC : C.1 = (flopSpaceChart k j₃).hom (SpaceChart.axisPoint k 3 l))
    (hj : ∀ j, C.1 ∈ Set.range (flopChart k j) → j = j₁ ∨ j = j₃)
    (h₁ : flopMono k j₁ n = 1) (h₃ : flopMono k j₃ n = X l ^ m)
    (hinv : (flopSpaceChart k j₃).fn (X l) * (flopSpaceChart k j₁).fn (X l') = 1) :
    flopCurveDegree C n = m := by
  let φ := flopSpaceChart k j₃
  obtain ⟨w₀, hw₀, hdeg, huniq⟩ := φ.exists_place_axis hC
  set u := (flopSpace k).toScheme.residue C.1 (φ.germ _ (specializes_of_eq hC) (X l))
  have hexp : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have hg3 : (flopSpace k).toScheme.residue C.1 (flopGerm C.1 j₃ n) = u ^ m := by
    rw [flopGerm_of_mem (j := j₃) n (y := SpaceChart.axisPoint k 3 l) hC.symm, h₃, map_pow,
      map_pow]
  have hg1 : flopGerm C.1 j₁ n = 1 := by
    rw [flopGerm]
    split_ifs
    · rw [h₁, map_one]
    · rfl
  have hord1 : ∀ w : Place C, flopChartOf w.flopCentre = j₁ → flopOrder w n = 0 :=
    fun w h => by
      rw [flopOrder, h, hg1, map_one, map_one, WithZero.log_one, neg_zero]
  have hord3 : ∀ w : Place C, flopChartOf w.flopCentre = j₃ →
      flopOrder w n = m * -WithZero.log (w.1 u) := fun w h => by
    rw [flopOrder, h, hg3, map_pow, WithZero.log_pow, nsmul_eq_mul, mul_neg]
  have hle3 : ∀ w : Place C, flopChartOf w.flopCentre = j₃ → w.1 u ≤ 1 := fun w h3 => by
    obtain ⟨h, hc⟩ := w.isPlaceCentre_flopCentre
    have hp := mem_range_flopChartOf w.flopCentre
    rw [h3] at hp
    obtain ⟨y', hy'⟩ := hp
    change w.1 ((flopSpace k).toScheme.residue C.1 (φ.germ _ (specializes_of_eq hC) (X l))) ≤ 1
    rw [φ.germ_eq (specializes_of_eq hC) (h.trans (specializes_of_eq hy'.symm))]
    exact φ.le_one_germ w hc hy' _ _
  have hw₀3 : flopChartOf w₀.flopCentre = j₃ := by
    rcases hj _ (mem_range_of_flopCentre w₀) with h1 | h3
    · exfalso
      obtain ⟨h, hc⟩ := w₀.isPlaceCentre_flopCentre
      have hp := mem_range_flopChartOf w₀.flopCentre
      rw [h1] at hp
      obtain ⟨y', hy'⟩ := hp
      let h' : C.1 ⤳ (flopSpaceChart k j₁).hom y' := h.trans (specializes_of_eq hy'.symm)
      have hprod : φ.germ _ (specializes_of_eq hC) (X l) *
          (flopSpaceChart k j₁).germ y' h' (X l') = 1 :=
        PlaneChart.algebraMap_stalk_injective (X := flopSpace k) C.1 (by
          rw [map_mul, SpaceChart.algebraMap_germ, SpaceChart.algebraMap_germ, map_one]
          exact hinv)
      have h1 := congrArg (fun s => w₀.1 ((flopSpace k).toScheme.residue C.1 s)) hprod
      simp only [map_mul, map_one] at h1
      change w₀.1 u * _ = 1 at h1
      rw [hw₀] at h1
      have hle := (flopSpaceChart k j₁).le_one_germ w₀ hc hy' h' (X l')
      have := mul_le_of_le_one_right' (a := WithZero.exp (-1 : ℤ)) hle
      rw [h1] at this
      exact absurd this (not_le.mpr hexp)
    · exact h3
  rw [flopCurveDegree, finsum_eq_single _ w₀ fun w hw => ?_]
  · rw [hord3 w₀ hw₀3, hdeg, hw₀, WithZero.log_exp]
    norm_num
  · rcases hj _ (mem_range_of_flopCentre w) with h1 | h3
    · rw [hord1 w h1, zero_mul]
    · have hlt : ¬ w.1 u < 1 := fun hlt => hw (huniq w hlt)
      rw [hord3 w h3, le_antisymm (hle3 w h3) (not_lt.mp hlt), WithZero.log_one, neg_zero,
        mul_zero, zero_mul]

end Degree

/-! ## The degrees of the curve `C` -/

section Curve

/-- The curve `C` is in the chart `5`. -/
theorem flopCurve_mem_range_five : (flopCurve k).1 ∈ Set.range (flopChart k 5) :=
  (flopCurve_mem_range_flopChart_iff 5).mpr (Or.inr rfl)

/-- The last chart of `C` is the chart `5`. -/
theorem flopChartOf_flopCurve : flopChartOf (flopCurve k).1 = 5 :=
  flopChartOf_of_mem_five flopCurve_mem_range_five

/-- With the coordinates `V₀, V₁, V₂` of the chart `4` and `U₀, U₁, U₂` of the chart `5`, `V₀ U₁ = 1`. -/
theorem flopFn_four_zero_mul_five_one :
    (flopSpaceChart k 4).fn (X 0) * (flopSpaceChart k 5).fn (X 1) = 1 := by
  have h := flopCoord_one_mul_five_one (k := k)
  rw [flopCoord_one_eq_four_zero] at h
  exact h

/-- The degree `M(C)` is zero: the monomial of `D₀` is `1` in the charts `4` and `5`. -/
theorem flopMDeg_flopCurve : flopMDeg (flopCurve k) = 0 := by
  rw [flopMDeg, flopChartOf_flopCurve]
  refine flopCurveDegree_eq_zero fun j h => ?_
  rcases (flopCurve_mem_range_flopChart_iff j).mp h with rfl | rfl
  · change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 0 * X 2 ^ 0 = 1
    ring
  · change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 0 * X 2 ^ 0 = 1
    ring

/-- The degree `A(C)` is one: the monomial of `D₁` is `1` in the chart `5` and the coordinate `V₀` of the axis `C` in the chart `4`. -/
theorem flopADeg_flopCurve : flopADeg (flopCurve k) = 1 := by
  rw [flopADeg, flopChartOf_flopCurve]
  have h := flopCurveDegree_eq_of_axis (C := flopCurve k) (n := flopAVec 5) (j₁ := 5) (j₃ := 4)
    (l := 0) (l' := 1) 1 rfl (fun j h => ((flopCurve_mem_range_flopChart_iff j).mp h).symm)
    (by
      change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 0 * X 2 ^ 0 = 1
      ring)
    (by
      change (X 0 : SpaceRing k 3) ^ 1 * X 1 ^ 0 * X 2 ^ 0 = X 0 ^ 1
      ring)
    flopFn_four_zero_mul_five_one
  rwa [Nat.cast_one] at h

end Curve

/-! ## The intersection numbers of `C` -/

section Dot

/-- The coefficients of the class of `a D₃ + b D₄`. -/
theorem flopClassInt_add (a b : ℤ) :
    flopClassThreeInt k (Finsupp.single (flopTorusPrime k 3) a +
        Finsupp.single (flopTorusPrime k 4) b) = a ∧
      flopClassFourInt k (Finsupp.single (flopTorusPrime k 3) a +
        Finsupp.single (flopTorusPrime k 4) b) = b := by
  obtain ⟨h31, h32⟩ := flopClassInt_single (k := k) (flopTorusPrime k 3) a
  obtain ⟨h41, h42⟩ := flopClassInt_single (k := k) (flopTorusPrime k 4) b
  rw [map_add, map_add, h31, h32, h41, h42, flopClass_three, flopClass_four]
  constructor <;> simp

/-- Let `k` have characteristic zero. The intersection number of the divisor `a D₃ + b D₄` with the curve `C'` is `a A(C') + b (M(C') - A(C'))`. -/
theorem dot_flop_add [CharZero k] (a b : ℤ) (C : Curve (flopSpace k)) :
    (flopIntersectionData k).dot (Divisor.toReal
      (Finsupp.single (flopTorusPrime k 3) a + Finsupp.single (flopTorusPrime k 4) b)) C =
      a * (flopADeg C : ℝ) + b * ((flopMDeg C : ℝ) - flopADeg C) := by
  obtain ⟨h1, h2⟩ := flopClassInt_add (k := k) a b
  rw [flopIntersectionData_dot, flopClassThree_toReal, flopClassFour_toReal, h1, h2]

/-- Let `k` have characteristic zero. The intersection number `D₃ · C` is one. -/
theorem dot_flopThree_flopCurve [CharZero k] :
    (flopIntersectionData k).dot
      (Divisor.toReal (Finsupp.single (flopTorusPrime k 3) 1)) (flopCurve k) = 1 := by
  have h := dot_flop_add (k := k) 1 0 (flopCurve k)
  rw [Finsupp.single_zero, add_zero, flopADeg_flopCurve, flopMDeg_flopCurve] at h
  rw [h]
  norm_num

/-- Let `k` have characteristic zero. The intersection number `D₄ · C` is `-1`. -/
theorem dot_flopFour_flopCurve [CharZero k] :
    (flopIntersectionData k).dot
      (Divisor.toReal (Finsupp.single (flopTorusPrime k 4) 1)) (flopCurve k) = -1 := by
  have h := dot_flop_add (k := k) 0 1 (flopCurve k)
  rw [Finsupp.single_zero, zero_add, flopADeg_flopCurve, flopMDeg_flopCurve] at h
  rw [h]
  norm_num

/-- For the pair `(X, 0)`, `K + Δ = -3 D₃ - 3 D₄`. -/
theorem flopSpacePair_KΔ :
    (flopSpacePair k).KΔ = Divisor.toReal
      (Finsupp.single (flopTorusPrime k 3) (-3) + Finsupp.single (flopTorusPrime k 4) (-3)) :=
  add_zero _

/-- Let `k` have characteristic zero. On `X`, `K · C = 0`: the canonical divisor is trivial on the flopping curve `C`. -/
theorem dot_flopSpaceCanonical_flopCurve [CharZero k] :
    (flopIntersectionData k).dot (flopSpacePair k).KΔ (flopCurve k) = 0 := by
  rw [flopSpacePair_KΔ, dot_flop_add, flopADeg_flopCurve, flopMDeg_flopCurve]
  norm_num

end Dot

end MinimalModel
