/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import MinimalModel.ForMathlib.RuckertBasis
import MinimalModel.Fidelity.WeierstrassDivision

/-!
# Fidelity: the Rückert basis theorem

Checks F2 and F3 of spec 06.3 for `MinimalModel/ForMathlib/RuckertBasis.lean`, in the ring `ℂ{z, w}` of convergent power series in two variables, with `z = X 0` and `w = X 1` as in `MinimalModel/Fidelity/WeierstrassDivision.lean`. This is the last step of route A to the noetherian local rings of complex spaces. It does not state S59 `KahlerThreefoldMMP`.

* F2: the ring `ℂ{z, w}` is noetherian (`isNoetherianRing_convergent_two`). The shear `z ↦ z + w` turns `z w` into `z w + w ^ 2`, which is regular of order two in `w` (`isRegularOfOrder_shear_z_mul_w`).
* F3: `z w` is not regular of any order in `w`, nor in `z` (`not_isRegularOfOrder_z_mul_w`). So Weierstrass division by `z w` needs the change of coordinates first, as in the proof of the theorem.
-/

open MvPowerSeries

noncomputable section

namespace MinimalModel

/-- F2: the ring `ℂ{z, w}` of convergent power series in two variables is noetherian. -/
theorem isNoetherianRing_convergent_two : IsNoetherianRing (ConvergentPowerSeries (Fin 2) ℂ) :=
  ConvergentPowerSeries.isNoetherianRing (Fin 2)

theorem X_zero_mul_X_one :
    (X 0 * X 1 : MvPowerSeries (Fin 2) ℂ) = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
  rw [X_def, X_def, monomial_mul_monomial, mul_one]

/-- F3: `z w` is not regular of any order in `w`, nor in `z`. -/
theorem not_isRegularOfOrder_z_mul_w (i : Fin 2) (d : ℕ) :
    ¬ IsRegularOfOrder i d (zVar * wVar) := by
  intro h
  apply h.2
  change coeff (Finsupp.single i d) (X 0 * X 1 : MvPowerSeries (Fin 2) ℂ) = 0
  rw [X_zero_mul_X_one, coeff_monomial, ite_eq_right]
  intro he
  have h0 := congrArg (fun m : Fin 2 →₀ ℕ => m 0) he
  have h1 := congrArg (fun m : Fin 2 →₀ ℕ => m 1) he
  fin_cases i <;> simp at h0 h1

/-- The shear `z ↦ z + w`, `w ↦ w` turns `z w` into `z w + w ^ 2`. -/
theorem subst_shear_z_mul_w :
    subst (shear (1 : Fin 2) (fun _ => (1 : ℂ))) (X 0 * X 1 : MvPowerSeries (Fin 2) ℂ) =
      X 0 * X 1 + X 1 ^ 2 := by
  have hs := hasSubst_shear (1 : Fin 2) (fun _ => (1 : ℂ))
  rw [subst_mul hs, subst_X hs, subst_X hs, shear_self, shear_of_ne (by decide), map_one, one_mul]
  ring

/-- F2: after the shear `z ↦ z + w`, the series `z w` is regular of order two in `w`. -/
theorem isRegularOfOrder_shear_z_mul_w :
    IsRegularOfOrder 1 2 (subst (shear (1 : Fin 2) (fun _ => (1 : ℂ))) (zVar * wVar)) := by
  change IsRegularOfOrder 1 2
    (subst (shear (1 : Fin 2) (fun _ => (1 : ℂ))) (X 0 * X 1 : MvPowerSeries (Fin 2) ℂ))
  rw [subst_shear_z_mul_w]
  have hm : ∀ k, coeff (Finsupp.single 1 k) (X 0 * X 1 : MvPowerSeries (Fin 2) ℂ) = 0 := by
    intro k
    rw [X_zero_mul_X_one, coeff_monomial, ite_eq_right]
    intro he
    have h0 := congrArg (fun m : Fin 2 →₀ ℕ => m 0) he
    simp at h0
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [map_add, hm, coeff_X_pow, ite_eq_right, add_zero]
    intro he
    have h1 := congrArg (fun m : Fin 2 →₀ ℕ => m 1) he
    simp at h1
    omega
  · rw [map_add, hm, coeff_X_pow, ite_eq_left rfl, zero_add]
    exact one_ne_zero

end MinimalModel
