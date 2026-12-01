/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MinimalModel.ForMathlib.ConvergentAnalytic

/-!
# Fidelity: convergent power series and analytic functions

Checks F2 and F3 of spec 06.3 for `MinimalModel/ForMathlib/ConvergentAnalytic.lean`, in the ring `ℂ{z}` of convergent power series in one variable, with `z = X 0`. It does not state S59 `KahlerThreefoldMMP`.

* F2: the germ at the origin of the sum of `z` is the germ of the coordinate `z` (`germHom_X_zero`), and the germ of the sum of the inverse of `1 - z` in `ℂ{z}` is the germ of `1 / (1 - z)` (`germHom_inv_one_sub_X`). The germ of `exp z` is the germ of the sum of a convergent power series (`exists_germHom_eq_exp`).
* F3: the germ of the function that is `1` at the origin and `0` elsewhere is not the germ of the sum of a convergent power series, because it is not continuous (`germHom_ne_indicator_origin`).
-/

open MvPowerSeries Filter Topology

noncomputable section

namespace MinimalModel

/-- F2: the germ of the sum of `z` is the germ of the coordinate `z`. -/
theorem germHom_X_zero :
    ConvergentPowerSeries.germHom (Fin 1) ℂ (ConvergentPowerSeries.X 0) =
      ((fun y : Fin 1 → ℂ => y 0 : (Fin 1 → ℂ) → ℂ) : Germ (𝓝 (0 : Fin 1 → ℂ)) ℂ) := by
  rw [ConvergentPowerSeries.germHom_apply, ConvergentPowerSeries.coe_X]
  exact Germ.coe_eq.2 (Eventually.of_forall fun y => sumAt_X 0 y)

theorem isUnit_one_sub_X_convergent :
    IsUnit (1 - ConvergentPowerSeries.X 0 : ConvergentPowerSeries (Fin 1) ℂ) := by
  rw [ConvergentPowerSeries.isUnit_iff]
  simp

/-- F2: the germ of the sum of the inverse of `1 - z` in `ℂ{z}` is the germ of `1 / (1 - z)`. -/
theorem germHom_inv_one_sub_X :
    ConvergentPowerSeries.germHom (Fin 1) ℂ (isUnit_one_sub_X_convergent.unit⁻¹ :) =
      ((fun y : Fin 1 → ℂ => (1 - y 0)⁻¹ : (Fin 1 → ℂ) → ℂ) : Germ (𝓝 (0 : Fin 1 → ℂ)) ℂ) := by
  set φ := ConvergentPowerSeries.germHom (Fin 1) ℂ
  set u := isUnit_one_sub_X_convergent.unit
  have hb : φ (1 - ConvergentPowerSeries.X 0) =
      ((fun y : Fin 1 → ℂ => 1 - y 0 : (Fin 1 → ℂ) → ℂ) : Germ (𝓝 (0 : Fin 1 → ℂ)) ℂ) := by
    rw [map_sub, map_one, germHom_X_zero]
    rfl
  have hab : φ (u⁻¹ :) * φ (1 - ConvergentPowerSeries.X 0) = 1 := by
    rw [← map_mul, ← isUnit_one_sub_X_convergent.unit_spec, Units.inv_mul, map_one]
  have hbc : φ (1 - ConvergentPowerSeries.X 0) *
      ((fun y : Fin 1 → ℂ => (1 - y 0)⁻¹ : (Fin 1 → ℂ) → ℂ) : Germ (𝓝 (0 : Fin 1 → ℂ)) ℂ) = 1 := by
    rw [hb, ← Germ.coe_mul, ← Germ.coe_one]
    refine Germ.coe_eq.2 ?_
    have hc : ContinuousAt (fun y : Fin 1 → ℂ => y 0) 0 := (continuous_apply 0).continuousAt
    filter_upwards [hc.eventually_ne (show (0 : Fin 1 → ℂ) 0 ≠ 1 from zero_ne_one)] with y hy
    exact mul_inv_cancel₀ (sub_ne_zero.2 (Ne.symm hy))
  calc φ (u⁻¹ :) = φ (u⁻¹ :) * (φ (1 - ConvergentPowerSeries.X 0) *
        ((fun y : Fin 1 → ℂ => (1 - y 0)⁻¹ : (Fin 1 → ℂ) → ℂ) : Germ (𝓝 (0 : Fin 1 → ℂ)) ℂ)) := by
        rw [hbc, mul_one]
    _ = _ := by rw [← mul_assoc, hab, one_mul]

/-- F2: the germ of `exp z` is the germ of the sum of a convergent power series. -/
theorem exists_germHom_eq_exp :
    ∃ f : ConvergentPowerSeries (Fin 1) ℂ, ConvergentPowerSeries.germHom (Fin 1) ℂ f =
      ((fun y : Fin 1 → ℂ => Complex.exp (y 0) : (Fin 1 → ℂ) → ℂ) : Germ (𝓝 (0 : Fin 1 → ℂ)) ℂ) :=
  ConvergentPowerSeries.exists_germHom_eq
    (analyticAt_cexp.comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ)
      0).analyticAt 0))

/-- F3: the germ of the function that is `1` at the origin and `0` elsewhere is not the germ of the sum of a convergent power series. -/
theorem germHom_ne_indicator_origin (f : ConvergentPowerSeries (Fin 1) ℂ) :
    ConvergentPowerSeries.germHom (Fin 1) ℂ f ≠
      ((fun y : Fin 1 → ℂ => if y = 0 then (1 : ℂ) else 0 : (Fin 1 → ℂ) → ℂ) :
        Germ (𝓝 (0 : Fin 1 → ℂ)) ℂ) := by
  intro h
  rw [ConvergentPowerSeries.germHom_apply] at h
  obtain ⟨r, hr, han⟩ := ConvergentPowerSeries.analyticAt_sumAt f
  have hc := (han 0 (Metric.mem_ball_self (by exact_mod_cast hr))).continuousAt.congr
    (Germ.coe_eq.1 h)
  have h1 : Tendsto (fun y : Fin 1 → ℂ => if y = 0 then (1 : ℂ) else 0) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (fun y : Fin 1 → ℂ => if y = 0 then (1 : ℂ) else 0) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => by simp [show y ≠ 0 from hy])
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

end MinimalModel
