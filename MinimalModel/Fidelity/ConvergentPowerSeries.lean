/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Order.Floor
import MinimalModel.ForMathlib.ConvergentPowerSeries

/-!
# Fidelity: convergent power series

Checks F2 and F3 of spec 06.3 for the ring of convergent power series in `MinimalModel/ForMathlib/ConvergentPowerSeries.lean`, in one variable over `ℂ`. This is the first step of route A to the noetherian local rings of complex spaces. It does not state S59 `KahlerThreefoldMMP`.

* F2: `1 - z` is a unit of `ℂ{z}` (`isUnit_one_sub_X`). Its inverse is the geometric series `∑ zᵏ`, which converges for `|z| < 1`. The variable `z` is in the maximal ideal (`X_mem_maximalIdeal`), so it is not a unit and `ℂ{z}` is not a field.
* F3: the series `∑ k! zᵏ` is not convergent (`not_isConvergent_factorialSeries`). So convergence is a real condition, and `ℂ{z}` is smaller than the ring `ℂ⟦z⟧` of formal power series.
-/

open MvPowerSeries Filter Topology
open scoped NNReal

noncomputable section

namespace MinimalModel

/-- F2: `1 - z` is a unit of the ring `ℂ{z}` of convergent power series in one variable. -/
theorem isUnit_one_sub_X : IsUnit (1 - ConvergentPowerSeries.X 0 : ConvergentPowerSeries (Fin 1) ℂ) := by
  rw [ConvergentPowerSeries.isUnit_iff]
  simp

/-- F2: the variable `z` is in the maximal ideal of `ℂ{z}`, so it is not a unit. -/
theorem X_mem_maximalIdeal :
    ConvergentPowerSeries.X 0 ∈ IsLocalRing.maximalIdeal (ConvergentPowerSeries (Fin 1) ℂ) := by
  rw [ConvergentPowerSeries.mem_maximalIdeal_iff]
  simp

/-- The formal power series `∑ k! zᵏ` in one variable. -/
def factorialSeries : MvPowerSeries (Fin 1) ℂ :=
  fun m => ((m 0).factorial : ℂ)

/-- F3: the series `∑ k! zᵏ` is not convergent. -/
theorem not_isConvergent_factorialSeries : ¬ IsConvergent factorialSeries := by
  rw [isConvergent_iff_exists_bound]
  rintro ⟨r, hr, C, hC⟩
  have hk : ∀ k : ℕ, (k.factorial : ℝ) * (r 0 : ℝ) ^ k ≤ C := fun k => by
    have h := hC (Finsupp.single 0 k)
    have hc : coeff (Finsupp.single 0 k) factorialSeries = (k.factorial : ℂ) := by
      change ((((Finsupp.single (0 : Fin 1) k) 0).factorial : ℕ) : ℂ) = _
      rw [Finsupp.single_eq_same]
    rw [hc, Fin.prod_univ_one, Finsupp.single_eq_same, ← NNReal.coe_le_coe] at h
    push_cast at h
    simpa [Complex.norm_natCast] using h
  have hC1 : (1 : ℝ) ≤ C := by simpa using hk 0
  have hCpos : (0 : ℝ) < C := lt_of_lt_of_le one_pos hC1
  have hr0 : (0 : ℝ) < r 0 := hr 0
  obtain ⟨k, hk'⟩ := ((tendsto_order.1 (FloorSemiring.tendsto_pow_div_factorial_atTop ((r 0 : ℝ)⁻¹))).2
    (C : ℝ)⁻¹ (inv_pos.mpr hCpos)).exists
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hpow : (0 : ℝ) < (r 0 : ℝ) ^ k := pow_pos hr0 k
  rw [inv_pow, div_eq_mul_inv, ← mul_inv, inv_lt_inv₀ (mul_pos hpow hfac) hCpos] at hk'
  linarith [hk k]

end MinimalModel
