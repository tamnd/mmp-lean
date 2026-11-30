/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.BlowUpPlaneIntersection
import MinimalModel.ForMathlib.DerivationFractionField
import MinimalModel.Statements.LowDim

/-!
# The canonical divisor of `F₁` and the check F2 of S10

This file gives the canonical divisor of the blow-up `F₁` of `ℙ²` at a point, a model of the structure `PairModel` on `F₁`, and the check F2 of spec 06.3 for S10 (`Castelnuovo`). Let `E` be the exceptional curve and let `F` be the fibre `c = 0`.

* Let `T₀, T₁` be the coordinates of the chart `0`, `S₀, S₁` the coordinates of the chart `2`, and `R₀, R₁` the coordinates of the chart `1`. Then `T₀ = S₀⁻¹` and `T₁ = S₁`, so `dT₀ ∧ dT₁ = -S₀⁻² dS₀ ∧ dS₁` (`blowUpForm_zero_eq_two`). Also `T₀ = R₀ R₁⁻¹` and `T₁ = R₁⁻¹`, so `dT₀ ∧ dT₁ = -R₁⁻³ dR₀ ∧ dR₁` (`blowUpForm_zero_eq_one`).
* The curve `E` is the line `S₀ = 0` of the chart `2`, and `F` is the line `R₁ = 0` of the chart `1`. Each other prime divisor of `F₁` is a prime divisor of the chart `0`. Thus the divisor of `dT₀ ∧ dT₁` is `K = -2 E - 3 F` (`blowUpPlaneCanonical`).
* The pair `(F₁, 0)` with this canonical divisor, the intersection numbers of `F₁` and the projectivity of `F₁` give a `PairModel` (`blowUpPlanePairModel`). It is a smooth surface (`blowUpPlanePairModel_isSmoothSurface`).
* Let `k` have characteristic zero. Then `K · E = -1` and `K · F = -2` (`dot_blowUpPlaneCanonical_exceptional`, `dot_blowUpPlaneCanonical_fibre`).
* F2 for S10: the model `(F₁, 0)` is a smooth projective surface, and its curve `E` has `E² = -1` and `K · E = -1`. So it satisfies the hypotheses of `Castelnuovo` (`blowUpPlanePairModel_castelnuovo_hyp`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order MvPolynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The coordinates of the charts -/

section Coord

/-- The coordinates of the charts are not zero. -/
theorem blowUpPlaneChart_coord_ne_zero (c : Fin 4) (l : Fin 2) :
    (blowUpPlaneChart k c).coord l ≠ 0 :=
  (blowUpPlaneChart k c).fn_ne_zero (MvPolynomial.X_ne_zero l)

/-- The coordinate `Tₗ` of the chart `c` has order one along the line `Tₗ = 0` of the chart `c`. -/
theorem ordAt_blowUpPlaneChart_coord (c : Fin 4) (l : Fin 2) :
    ordAt ((blowUpPlaneChart k c).coord l) (blowUpChartDivisor c (coordDivisor k l)) = 1 := by
  rw [← blowUpPlaneChart_divisor, PlaneChart.coord, PlaneChart.ordAt_fn_divisor,
    ← (isDivOn_algebraMap_plane (Q := coordDivisor k l) (p := X l) rfl).2 (coordDivisor k l) trivial,
    Finsupp.single_eq_same]

/-- A nonzero constant multiple has the same order, so `ord_P (-g) = ord_P g`. -/
theorem ordAt_neg_blowUp {g : FF (blowUpPlane k)} (hg : g ≠ 0) (P : PrimeDivisor (blowUpPlane k)) :
    ordAt (-g) P = ordAt g P := by
  rw [← neg_one_smul k g, ordAt_smul (neg_ne_zero.mpr one_ne_zero) hg]

/-- With the coordinates `T₀, T₁` of the chart `0` and `S₀, S₁` of the chart `2`, `T₀ S₀ = 1`. -/
theorem blowUpCoord_zero_mul_two :
    (blowUpPlaneChart k 0).coord 0 * (blowUpPlaneChart k 2).coord 0 = 1 := by
  have h := fn_torusMono_mul (k := k) 0 2 (blowUpDeg_gen (2 : Fin 4).castSucc)
  have e1 : torusMono k 0 (blowUpGen (2 : Fin 4).castSucc).1 = X 0 := by
    change (X 0 : PlaneRing k) ^ 1 * X 1 ^ 0 = X 0
    rw [pow_zero, pow_one, mul_one]
  have e2 : torusMono k 2 (blowUpGenVec (0 : Fin 4).castSucc) = X 0 := by
    change (X 0 : PlaneRing k) ^ 1 * X 1 ^ 0 = X 0
    rw [pow_zero, pow_one, mul_one]
  have e3 : torusMono k 2 (blowUpGen (2 : Fin 4).castSucc).1 = 1 := by
    change (X 0 : PlaneRing k) ^ 0 * X 1 ^ 0 = 1
    rw [pow_zero, pow_zero, one_mul]
  rw [e1, e2, e3, blowUpPlaneChart_fn_one] at h
  exact h

/-- With the coordinates `T₀, T₁` of the chart `0` and `S₀, S₁` of the chart `2`, `T₁ = S₁`. -/
theorem blowUpCoord_one_eq_two :
    (blowUpPlaneChart k 0).coord 1 = (blowUpPlaneChart k 2).coord 1 := by
  have h := fn_torusMono_mul (k := k) 0 2 (blowUpDeg_gen (3 : Fin 4).castSucc)
  have e1 : torusMono k 0 (blowUpGen (3 : Fin 4).castSucc).1 = X 0 * X 1 := by
    change (X 0 : PlaneRing k) ^ 1 * X 1 ^ 1 = X 0 * X 1
    rw [pow_one, pow_one]
  have e2 : torusMono k 2 (blowUpGenVec (0 : Fin 4).castSucc) = X 0 := by
    change (X 0 : PlaneRing k) ^ 1 * X 1 ^ 0 = X 0
    rw [pow_zero, pow_one, mul_one]
  have e3 : torusMono k 2 (blowUpGen (3 : Fin 4).castSucc).1 = X 1 := by
    change (X 0 : PlaneRing k) ^ 0 * X 1 ^ 1 = X 1
    rw [pow_zero, pow_one, one_mul]
  rw [e1, e2, e3, blowUpPlaneChart_fn_mul] at h
  have h0 := blowUpCoord_zero_mul_two (k := k)
  unfold PlaneChart.coord at h0 ⊢
  linear_combination h - (blowUpPlaneChart k 0).fn (X 1) * h0

/-- With the coordinates `T₀, T₁` of the chart `0` and `R₀, R₁` of the chart `1`, `T₁ R₁ = 1`. -/
theorem blowUpCoord_one_mul_one :
    (blowUpPlaneChart k 0).coord 1 * (blowUpPlaneChart k 1).coord 1 = 1 := by
  have h := fn_torusMono_mul (k := k) 0 1 (blowUpDeg_gen 4)
  have e1 : torusMono k 0 (blowUpGen 4).1 = X 1 := by
    change (X 0 : PlaneRing k) ^ 0 * X 1 ^ 1 = X 1
    rw [pow_zero, pow_one, one_mul]
  have e2 : torusMono k 1 (blowUpGenVec (0 : Fin 4).castSucc) = X 1 * X 1 := by
    change (X 0 : PlaneRing k) ^ 0 * X 1 ^ 2 = X 1 * X 1
    rw [pow_zero, one_mul, pow_two]
  have e3 : torusMono k 1 (blowUpGen 4).1 = X 1 := by
    change (X 0 : PlaneRing k) ^ 0 * X 1 ^ 1 = X 1
    rw [pow_zero, pow_one, one_mul]
  rw [e1, e2, e3, blowUpPlaneChart_fn_mul] at h
  have hR := blowUpPlaneChart_coord_ne_zero (k := k) 1 1
  unfold PlaneChart.coord at hR ⊢
  refine mul_right_cancel₀ hR ?_
  rw [one_mul, mul_assoc]
  exact h

/-- With the coordinates `T₀, T₁` of the chart `0` and `R₀, R₁` of the chart `1`, `T₀ R₁ = R₀`. -/
theorem blowUpCoord_zero_mul_one :
    (blowUpPlaneChart k 0).coord 0 * (blowUpPlaneChart k 1).coord 1 =
      (blowUpPlaneChart k 1).coord 0 := by
  have h := fn_torusMono_mul (k := k) 0 1 (blowUpDeg_gen (2 : Fin 4).castSucc)
  have e1 : torusMono k 0 (blowUpGen (2 : Fin 4).castSucc).1 = X 0 := by
    change (X 0 : PlaneRing k) ^ 1 * X 1 ^ 0 = X 0
    rw [pow_zero, pow_one, mul_one]
  have e2 : torusMono k 1 (blowUpGenVec (0 : Fin 4).castSucc) = X 1 * X 1 := by
    change (X 0 : PlaneRing k) ^ 0 * X 1 ^ 2 = X 1 * X 1
    rw [pow_zero, one_mul, pow_two]
  have e3 : torusMono k 1 (blowUpGen (2 : Fin 4).castSucc).1 = X 0 * X 1 := by
    change (X 0 : PlaneRing k) ^ 1 * X 1 ^ 1 = X 0 * X 1
    rw [pow_one, pow_one]
  rw [e1, e2, e3, blowUpPlaneChart_fn_mul, blowUpPlaneChart_fn_mul] at h
  have hR := blowUpPlaneChart_coord_ne_zero (k := k) 1 1
  unfold PlaneChart.coord at hR ⊢
  refine mul_right_cancel₀ hR ?_
  rw [mul_assoc]
  exact h

end Coord

/-! ## The form `dT₀ ∧ dT₁` in the charts `2` and `1` -/

section Form

/-- With the coordinates `T₀, T₁` of the chart `0` and `S₀, S₁` of the chart `2`, `dT₀ ∧ dT₁ = -S₀⁻² dS₀ ∧ dS₁`. -/
theorem blowUpForm_zero_eq_two :
    (blowUpPlaneChart k 0).form (blowUpPlane_dim k) =
      (-((blowUpPlaneChart k 2).coord 0)⁻¹ ^ 2) • (blowUpPlaneChart k 2).form (blowUpPlane_dim k) := by
  have hT0 : (blowUpPlaneChart k 0).coord 0 = ((blowUpPlaneChart k 2).coord 0)⁻¹ :=
    eq_inv_of_mul_eq_one_left blowUpCoord_zero_mul_two
  have hD0 : KaehlerDifferential.D k _ ((blowUpPlaneChart k 0).coord 0) =
      (-((blowUpPlaneChart k 2).coord 0)⁻¹ ^ 2) •
          KaehlerDifferential.D k _ ((blowUpPlaneChart k 2).coord 0) +
        (0 : FF (blowUpPlane k)) • KaehlerDifferential.D k _ ((blowUpPlaneChart k 2).coord 1) := by
    rw [hT0, Derivation.leibniz_inv, zero_smul, add_zero]
  have hD1 : KaehlerDifferential.D k _ ((blowUpPlaneChart k 0).coord 1) =
      (0 : FF (blowUpPlane k)) • KaehlerDifferential.D k _ ((blowUpPlaneChart k 2).coord 0) +
        (1 : FF (blowUpPlane k)) • KaehlerDifferential.D k _ ((blowUpPlaneChart k 2).coord 1) := by
    rw [blowUpCoord_one_eq_two, zero_smul, zero_add, one_smul]
  rw [PlaneChart.form, PlaneChart.form, PlaneChart.surfaceWedge_eq, PlaneChart.surfaceWedge_eq, hD0, hD1,
    AlternatingMap.map_vecCons_two]
  congr 1
  ring

/-- With the coordinates `T₀, T₁` of the chart `0` and `R₀, R₁` of the chart `1`, `dT₀ ∧ dT₁ = -R₁⁻³ dR₀ ∧ dR₁`. -/
theorem blowUpForm_zero_eq_one :
    (blowUpPlaneChart k 0).form (blowUpPlane_dim k) =
      (-((blowUpPlaneChart k 1).coord 1)⁻¹ ^ 3) • (blowUpPlaneChart k 1).form (blowUpPlane_dim k) := by
  have hR := blowUpPlaneChart_coord_ne_zero (k := k) 1 1
  have hT1 : (blowUpPlaneChart k 0).coord 1 = ((blowUpPlaneChart k 1).coord 1)⁻¹ :=
    eq_inv_of_mul_eq_one_left blowUpCoord_one_mul_one
  have hT0 : (blowUpPlaneChart k 0).coord 0 =
      (blowUpPlaneChart k 1).coord 0 * ((blowUpPlaneChart k 1).coord 1)⁻¹ := by
    rw [← blowUpCoord_zero_mul_one, mul_inv_cancel_right₀ hR]
  have hD0 : KaehlerDifferential.D k _ ((blowUpPlaneChart k 0).coord 0) =
      ((blowUpPlaneChart k 1).coord 1)⁻¹ •
          KaehlerDifferential.D k _ ((blowUpPlaneChart k 1).coord 0) +
        ((blowUpPlaneChart k 1).coord 0 * -((blowUpPlaneChart k 1).coord 1)⁻¹ ^ 2) •
          KaehlerDifferential.D k _ ((blowUpPlaneChart k 1).coord 1) := by
    rw [hT0, Derivation.leibniz, Derivation.leibniz_inv]
    module
  have hD1 : KaehlerDifferential.D k _ ((blowUpPlaneChart k 0).coord 1) =
      (0 : FF (blowUpPlane k)) • KaehlerDifferential.D k _ ((blowUpPlaneChart k 1).coord 0) +
        (-((blowUpPlaneChart k 1).coord 1)⁻¹ ^ 2) •
          KaehlerDifferential.D k _ ((blowUpPlaneChart k 1).coord 1) := by
    rw [hT1, Derivation.leibniz_inv, zero_smul, zero_add]
  rw [PlaneChart.form, PlaneChart.form, PlaneChart.surfaceWedge_eq, PlaneChart.surfaceWedge_eq, hD0, hD1,
    AlternatingMap.map_vecCons_two]
  congr 1
  ring

/-- The form `g dT₀ ∧ dT₁` is regular along `E` exactly when `g` vanishes to order at least two there. -/
theorem smul_blowUpForm_mem_formLattice_exceptional_iff {g : FF (blowUpPlane k)} (hg : g ≠ 0) :
    g • (blowUpPlaneChart k 0).form (blowUpPlane_dim k) ∈
        formLattice (stalkSubring (blowUpExceptional k).1) ↔
      2 ≤ ordAt g (blowUpExceptional k) := by
  have hS := blowUpPlaneChart_coord_ne_zero (k := k) 2 0
  have hx : ((blowUpPlaneChart k 2).coord 0)⁻¹ ^ 2 ≠ 0 := pow_ne_zero _ (inv_ne_zero hS)
  have hh : -((blowUpPlaneChart k 2).coord 0)⁻¹ ^ 2 ≠ 0 := neg_ne_zero.mpr hx
  have he : ((blowUpPlaneChart k 2).coord 0)⁻¹ ^ 2 = (blowUpPlaneChart k 2).coord 0 ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, inv_pow]
  have h1 : ordAt ((blowUpPlaneChart k 2).coord 0) (blowUpExceptional k) = 1 :=
    ordAt_blowUpPlaneChart_coord 2 0
  rw [blowUpForm_zero_eq_two, smul_smul]
  change _ ∈ formLattice (stalkSubring ((blowUpPlaneChart k 2).divisor (coordDivisor k 0)).1) ↔ _
  rw [PlaneChart.smul_form_mem_formLattice_iff, mem_stalkSubring_iff _ (mul_ne_zero hg hh)]
  change 0 ≤ ordAt _ (blowUpExceptional k) ↔ _
  rw [ordAt_mul hg hh, ordAt_neg_blowUp hx, he, ordAt_zpow hS, h1]
  omega

/-- The form `g dT₀ ∧ dT₁` is regular along `F` exactly when `g` vanishes to order at least three there. -/
theorem smul_blowUpForm_mem_formLattice_fibre_iff {g : FF (blowUpPlane k)} (hg : g ≠ 0) :
    g • (blowUpPlaneChart k 0).form (blowUpPlane_dim k) ∈
        formLattice (stalkSubring (blowUpFibre k).1) ↔
      3 ≤ ordAt g (blowUpFibre k) := by
  have hR := blowUpPlaneChart_coord_ne_zero (k := k) 1 1
  have hx : ((blowUpPlaneChart k 1).coord 1)⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ (inv_ne_zero hR)
  have hh : -((blowUpPlaneChart k 1).coord 1)⁻¹ ^ 3 ≠ 0 := neg_ne_zero.mpr hx
  have he : ((blowUpPlaneChart k 1).coord 1)⁻¹ ^ 3 = (blowUpPlaneChart k 1).coord 1 ^ (-3 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, inv_pow]
  have h1 : ordAt ((blowUpPlaneChart k 1).coord 1) (blowUpFibre k) = 1 :=
    ordAt_blowUpPlaneChart_coord 1 1
  rw [blowUpForm_zero_eq_one, smul_smul]
  change _ ∈ formLattice (stalkSubring ((blowUpPlaneChart k 1).divisor (coordDivisor k 1)).1) ↔ _
  rw [PlaneChart.smul_form_mem_formLattice_iff, mem_stalkSubring_iff _ (mul_ne_zero hg hh)]
  change 0 ≤ ordAt _ (blowUpFibre k) ↔ _
  rw [ordAt_mul hg hh, ordAt_neg_blowUp hx, he, ordAt_zpow hR, h1]
  omega

end Form

/-! ## The canonical divisor and the model -/

section Canonical

variable (k) in
/-- The canonical divisor `-2 E - 3 F` of `F₁`, as the divisor of the form `dT₀ ∧ dT₁` of the chart `0`. -/
def blowUpPlaneCanonical : CanonicalDivisor (blowUpPlane k) :=
  ⟨Finsupp.single (blowUpExceptional k) (-2) + Finsupp.single (blowUpFibre k) (-3),
    (blowUpPlaneChart k 0).form (blowUpPlane_dim k),
    ⟨(blowUpPlaneChart k 0).form_ne_zero _, fun P g hg => by
      have hEF := blowUpExceptional_ne_blowUpFibre (k := k)
      rcases eq_blowUpExceptional_or_blowUpFibre_or_exists P with rfl | rfl | ⟨Q, rfl⟩
      · rw [smul_blowUpForm_mem_formLattice_exceptional_iff hg, Finsupp.add_apply,
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hEF.symm]
        omega
      · rw [smul_blowUpForm_mem_formLattice_fibre_iff hg, Finsupp.add_apply,
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hEF]
        omega
      · have hE : blowUpExceptional k ≠ (blowUpPlaneChart k 0).divisor Q := fun h =>
          blowUpExceptional_notMem (by rw [h]; exact ⟨Q.1, rfl⟩)
        have hF : blowUpFibre k ≠ (blowUpPlaneChart k 0).divisor Q := fun h =>
          blowUpFibre_notMem (by rw [h]; exact ⟨Q.1, rfl⟩)
        rw [← blowUpPlaneChart_divisor, PlaneChart.smul_form_mem_formLattice_iff,
          mem_stalkSubring_iff _ hg, Finsupp.add_apply, Finsupp.single_eq_of_ne' hE,
          Finsupp.single_eq_of_ne' hF]
        omega⟩⟩

/-- The canonical divisor of `F₁` is `-2 E - 3 F`. -/
theorem blowUpPlaneCanonical_K :
    (blowUpPlaneCanonical k).K =
      Finsupp.single (blowUpExceptional k) (-2) + Finsupp.single (blowUpFibre k) (-3) :=
  rfl

/-- The canonical divisor of `F₁` is the divisor of the form `dT₀ ∧ dT₁` of the chart `0`. -/
theorem blowUpPlaneCanonical_ω :
    (blowUpPlaneCanonical k).ω = (blowUpPlaneChart k 0).form (blowUpPlane_dim k) :=
  rfl

variable (k) in
/-- The pair `(F₁, 0)` with the canonical divisor `-2 E - 3 F`. Each divisor of `F₁` is Cartier, so `K` is `ℝ`-Cartier. -/
def blowUpPlanePair : Pair (blowUpPlane k) where
  K := blowUpPlaneCanonical k
  Δ := 0
  nonneg := le_refl 0
  rCartier := by
    rw [add_zero]
    exact Submodule.subset_span ⟨_, isCartier_blowUpPlane _, rfl⟩

variable (k) in
/-- Let `k` have characteristic zero. The surface `F₁` with the pair `(F₁, 0)`, its intersection numbers and its projectivity is a `PairModel`. -/
def blowUpPlanePairModel [CharZero k] : PairModel k where
  X := blowUpPlane k
  P := blowUpPlanePair k
  I := blowUpIntersectionData k
  projective := isProjective_blowUpPlane

/-- The model `(F₁, 0)` is a smooth surface. -/
theorem blowUpPlanePairModel_isSmoothSurface [CharZero k] :
    (blowUpPlanePairModel k).IsSmoothSurface :=
  ⟨isSmooth_blowUpPlane k, blowUpPlane_dim k, rfl⟩

/-- For the pair `(F₁, 0)`, `K + Δ = -2 E - 3 F`. -/
theorem blowUpPlanePair_KΔ :
    (blowUpPlanePair k).KΔ = Divisor.toReal
      (Finsupp.single (blowUpExceptional k) (-2) + Finsupp.single (blowUpFibre k) (-3)) :=
  add_zero _

/-- Let `k` have characteristic zero. On `F₁`, `K · E = -1`. -/
theorem dot_blowUpPlaneCanonical_exceptional [CharZero k] :
    (blowUpIntersectionData k).dot (blowUpPlanePair k).KΔ (blowUpECurve k) = -1 := by
  rw [blowUpPlanePair_KΔ, dot_blowUp_add, blowUpLDeg_blowUpECurve, blowUpFDeg_blowUpECurve]
  norm_num

/-- Let `k` have characteristic zero. On `F₁`, `K · F = -2`. -/
theorem dot_blowUpPlaneCanonical_fibre [CharZero k] :
    (blowUpIntersectionData k).dot (blowUpPlanePair k).KΔ (blowUpFCurve k) = -2 := by
  rw [blowUpPlanePair_KΔ, dot_blowUp_add, blowUpLDeg_blowUpFCurve, blowUpFDeg_blowUpFCurve]
  norm_num

/-- F2 for S10: let `k` have characteristic zero. The model `(F₁, 0)` is a smooth projective surface, and its exceptional curve `E` has `E² = -1` and `K · E = -1`. So `(F₁, 0)` and `E` satisfy the hypotheses of `Castelnuovo`. -/
theorem blowUpPlanePairModel_castelnuovo_hyp [CharZero k] :
    (blowUpPlanePairModel k).IsSmoothSurface ∧
      ∃ (E : PrimeDivisor (blowUpPlanePairModel k).X) (hE : height E.1 = 1),
        (blowUpPlanePairModel k).I.dot (Divisor.toReal (Finsupp.single E 1)) ⟨E.1, hE⟩ = -1 ∧
          (blowUpPlanePairModel k).I.dot (blowUpPlanePairModel k).P.KΔ ⟨E.1, hE⟩ = -1 :=
  ⟨blowUpPlanePairModel_isSmoothSurface, blowUpExceptional k, height_blowUpExceptional,
    dot_exceptional_exceptional, dot_blowUpPlaneCanonical_exceptional⟩

end Canonical

end MinimalModel
