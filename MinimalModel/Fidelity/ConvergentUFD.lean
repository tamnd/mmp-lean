/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import MinimalModel.ForMathlib.ConvergentUFD

/-!
# Fidelity: the convergent power series are a unique factorization domain

Checks F2 and F3 of spec 06.3 for `MinimalModel/ForMathlib/ConvergentUFD.lean`, in the ring `ℂ{z, w}` of convergent power series in two variables, with `z = X 0` and `w = X 1`. This is the second step of the irreducible components of analytic germs, which the global map from Cartier divisors to Weil divisors needs. It does not state S59 `KahlerThreefoldMMP`.

* F2: the series `w ^ 2 - z ^ 2` factors as `(w - z) * (w + z)`, and both factors are prime (`prime_w_sub_z`, `prime_w_add_z`). By unique factorization, each irreducible factor of `w ^ 2 - z ^ 2` is associated to `w - z` or to `w + z` (`associated_of_irreducible_dvd_w_sq_sub_z_sq`). The ring is integrally closed (`isIntegrallyClosed_convergent_two`).
* F3: the two factors are not associated (`not_associated_w_sub_z_w_add_z`), so the factorization has two different prime factors, and `w ^ 2 - z ^ 2` is not irreducible (`not_irreducible_w_sq_sub_z_sq`).
-/

open ConvergentPowerSeries

noncomputable section

namespace MinimalModel

/-- The factorization of `w ^ 2 - z ^ 2`. -/
theorem w_sq_sub_z_sq :
    (X 1 ^ 2 - X 0 ^ 2 : ConvergentPowerSeries (Fin 2) ℂ) = (X 1 - X 0) * (X 1 + X 0) := by
  ring

/-- F2: `w - z` is prime in `ℂ{z, w}`. -/
theorem prime_w_sub_z : Prime (X 1 - X 0 : ConvergentPowerSeries (Fin 2) ℂ) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (irreducible_of_coeff_single_ne_zero (i := 1) (by simp [coe_X])
      (by simp [coe_X, MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff]))

/-- F2: `w + z` is prime in `ℂ{z, w}`. -/
theorem prime_w_add_z : Prime (X 1 + X 0 : ConvergentPowerSeries (Fin 2) ℂ) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (irreducible_of_coeff_single_ne_zero (i := 1) (by simp [coe_X])
      (by simp [coe_X, MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff]))

/-- F2: each irreducible factor of `w ^ 2 - z ^ 2` is associated to `w - z` or to `w + z`. -/
theorem associated_of_irreducible_dvd_w_sq_sub_z_sq {q : ConvergentPowerSeries (Fin 2) ℂ}
    (hq : Irreducible q) (h : q ∣ X 1 ^ 2 - X 0 ^ 2) :
    Associated q (X 1 - X 0) ∨ Associated q (X 1 + X 0) := by
  rw [w_sq_sub_z_sq] at h
  rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hq).dvd_or_dvd h with h | h
  · exact Or.inl (hq.associated_of_dvd prime_w_sub_z.irreducible h)
  · exact Or.inr (hq.associated_of_dvd prime_w_add_z.irreducible h)

/-- F2: the ring `ℂ{z, w}` is integrally closed. -/
theorem isIntegrallyClosed_convergent_two :
    IsIntegrallyClosed (ConvergentPowerSeries (Fin 2) ℂ) :=
  inferInstance

/-- F3: the factors `w - z` and `w + z` are not associated: a unit `u` with
`(w - z) * u = w + z` would have constant term `1` (the coefficient of `w`) and `-1` (the
coefficient of `z`). -/
theorem not_associated_w_sub_z_w_add_z :
    ¬ Associated (X 1 - X 0 : ConvergentPowerSeries (Fin 2) ℂ) (X 1 + X 0) := by
  classical
  rintro ⟨u, hu⟩
  have key : ∀ i : Fin 2, MvPowerSeries.coeff (Finsupp.single i 1)
      ((X 1 + X 0 : ConvergentPowerSeries (Fin 2) ℂ) : MvPowerSeries (Fin 2) ℂ) =
      MvPowerSeries.coeff (Finsupp.single i 1) ((X 1 - X 0 : ConvergentPowerSeries (Fin 2) ℂ) :
        MvPowerSeries (Fin 2) ℂ) * MvPowerSeries.constantCoeff (u : MvPowerSeries (Fin 2) ℂ) :=
      fun i => by
    rw [← hu, Subalgebra.coe_mul, MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single,
      Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
    simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coe_X]
  have h0 := key 0
  have h1 := key 1
  simp [coe_X, MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff] at h0 h1
  rw [← h1] at h0
  norm_num at h0

/-- F3: `w ^ 2 - z ^ 2` is not irreducible. -/
theorem not_irreducible_w_sq_sub_z_sq :
    ¬ Irreducible (X 1 ^ 2 - X 0 ^ 2 : ConvergentPowerSeries (Fin 2) ℂ) := by
  rw [w_sq_sub_z_sq]
  intro h
  rcases h.isUnit_or_isUnit rfl with h | h
  · exact prime_w_sub_z.not_isUnit h
  · exact prime_w_add_z.not_isUnit h

end MinimalModel
