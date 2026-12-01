/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.GermNullstellensatz
import MinimalModel.Fidelity.GermPrimitive

/-!
# Fidelity: the Rückert Nullstellensatz for germs

Checks F2 and F3 of spec 06.3 for `MinimalModel/ForMathlib/GermNullstellensatz.lean`. It does not
state S59 `KahlerThreefoldMMP`.

* F2: for the cusp `w ^ 2 = z ^ 3` in `ℂ{z, w}`, the series that vanish near the origin on the
  cusp form the cusp ideal (`vanishingIdeal_zeroSet_cusp`), so they are the multiples of
  `w ^ 2 - z ^ 3` (`dvd_iff_vanishes_on_cusp`). The germ of the cusp is singular, so this is not
  the case of a submanifold.
* F3: the radical is needed. In `ℂ{z}`, `z` vanishes on the zero set of `z ^ 2`
  (`X_zero_mem_vanishingIdeal_zeroSet_sq`) but is not in the ideal `(z ^ 2)`
  (`X_zero_not_mem_span_sq`), so the vanishing ideal is not `(z ^ 2)`
  (`vanishingIdeal_zeroSet_sq_ne`).
-/

open ConvergentPowerSeries Polynomial Filter Topology
open MvPowerSeries (sumAt)

noncomputable section

namespace MinimalModel

/-! ## F2: the cusp -/

/-- F2: the vanishing ideal of the cusp `w ^ 2 = z ^ 3` near the origin is the cusp ideal. The
cusp ideal is prime, so it is its own radical. -/
theorem vanishingIdeal_zeroSet_cusp :
    vanishingIdeal (zeroSet fun _ : Unit =>
      (X (Sum.inr 0) ^ 2 - X (Sum.inl 0) ^ 3 : ConvergentPowerSeries (Fin 1 ⊕ Fin 1) ℂ)) =
      cuspIdeal := by
  rw [vanishingIdeal_zeroSet, Set.range_const, ← evalInl_cuspPoly]
  exact isPrime_cuspIdeal.radical

/-- F2: a convergent power series in `z, w` vanishes near the origin on the cusp `w ^ 2 = z ^ 3`
exactly when `w ^ 2 - z ^ 3` divides it. -/
theorem dvd_iff_vanishes_on_cusp (f : ConvergentPowerSeries (Fin 1 ⊕ Fin 1) ℂ) :
    (X (Sum.inr 0) ^ 2 - X (Sum.inl 0) ^ 3 : ConvergentPowerSeries (Fin 1 ⊕ Fin 1) ℂ) ∣ f ↔
      ∀ᶠ z in 𝓝 0,
        sumAt ((X (Sum.inr 0) ^ 2 - X (Sum.inl 0) ^ 3 :
          ConvergentPowerSeries (Fin 1 ⊕ Fin 1) ℂ) : MvPowerSeries (Fin 1 ⊕ Fin 1) ℂ) z = 0 →
        sumAt (f : MvPowerSeries (Fin 1 ⊕ Fin 1) ℂ) z = 0 := by
  have h := congrArg (f ∈ ·) vanishingIdeal_zeroSet_cusp
  simp only [eq_iff_iff] at h
  rw [cuspIdeal, evalInl_cuspPoly, Ideal.mem_span_singleton] at h
  rw [← h, mem_vanishingIdeal]
  simp [zeroSet]

/-! ## F3: the radical is needed -/

/-- F3: `z` vanishes on the zero set of `z ^ 2` in `ℂ{z}`. -/
theorem X_zero_mem_vanishingIdeal_zeroSet_sq :
    X 0 ∈ vanishingIdeal (zeroSet fun _ : Unit => (X 0 ^ 2 : ConvergentPowerSeries (Fin 1) ℂ)) := by
  rw [vanishingIdeal_zeroSet, Set.range_const]
  exact ⟨2, Ideal.mem_span_singleton_self _⟩

/-- F3: `z` is not in the ideal `(z ^ 2)` of `ℂ{z}`. -/
theorem X_zero_not_mem_span_sq :
    X 0 ∉ Ideal.span {(X 0 ^ 2 : ConvergentPowerSeries (Fin 1) ℂ)} := by
  rw [Ideal.mem_span_singleton]
  rintro ⟨a, ha⟩
  have hz := prime_X_zero
  have h1 : X 0 * 1 = X 0 * (X 0 * a) := by linear_combination ha
  exact hz.not_isUnit (IsUnit.of_mul_eq_one a (mul_left_cancel₀ hz.ne_zero h1).symm)

/-- F3: so the vanishing ideal of the zero set of `z ^ 2` is not the ideal `(z ^ 2)`, and the
radical in `vanishingIdeal_zeroSet` cannot be dropped. -/
theorem vanishingIdeal_zeroSet_sq_ne :
    vanishingIdeal (zeroSet fun _ : Unit => (X 0 ^ 2 : ConvergentPowerSeries (Fin 1) ℂ)) ≠
      Ideal.span (Set.range fun _ : Unit => (X 0 ^ 2 : ConvergentPowerSeries (Fin 1) ℂ)) := by
  intro h
  rw [Set.range_const] at h
  exact X_zero_not_mem_span_sq (h ▸ X_zero_mem_vanishingIdeal_zeroSet_sq)

end MinimalModel

end
