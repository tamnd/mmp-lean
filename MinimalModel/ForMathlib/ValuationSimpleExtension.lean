/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-!
# The place `u = 0` of a field `k(u)`

Let `K` be a field over a field `k`, and let `u` be an element of `K` such that each element of `K` is a quotient `p(u) / q(u)` of two polynomials over `k`. Let `w` be a valuation of `K` with values in `ℤᵐ⁰` that is trivial on `k` and has `w u < 1`. This file shows these facts:

* For a polynomial `f`, the value `w (f u)` is at most one, and `w (f u - f 0) < 1` (`Valuation.aeval_sub_coeff_zero_lt_one`).
* If `w` takes the value `exp (-1)`, then `w u = exp (-1)` (`Valuation.eq_exp_neg_one_of_lt_one`).
* There is at most one such valuation (`Valuation.eq_of_lt_one`).
* Each element `a` with `w a ≤ 1` is congruent to an element of `k` modulo the maximal ideal (`Valuation.exists_sub_algebraMap_lt_one`). So the residue field of `w` is `k`.
* If `u` is transcendental over `k`, then the `u`-adic valuation is such a valuation (`Valuation.exists_eq_exp_neg_one`).

These are general facts that are not in Mathlib. They can go upstream.
-/

open Polynomial WithZero

namespace Valuation

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (w : Valuation K ℤᵐ⁰) {u : K}

/-- The value of an element of `k` under a valuation that is trivial on `k` is at most one. -/
theorem algebraMap_le_one (htriv : ∀ c : k, c ≠ 0 → w (algebraMap k K c) = 1) (c : k) :
    w (algebraMap k K c) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]
    exact zero_le
  · exact (htriv c hc).le

/-- Let `w` be trivial on `k` with `w u ≤ 1`. Then `w (f u) ≤ 1` for each polynomial `f`. -/
theorem aeval_le_one (htriv : ∀ c : k, c ≠ 0 → w (algebraMap k K c) = 1) (hu : w u ≤ 1)
    (f : k[X]) : w (aeval u f) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine map_sum_le w fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (algebraMap_le_one w htriv _) (pow_le_one' hu i)

/-- Let `w` be trivial on `k` with `w u < 1`. Then `w (f u - f 0) < 1` for each polynomial `f`. -/
theorem aeval_sub_coeff_zero_lt_one (htriv : ∀ c : k, c ≠ 0 → w (algebraMap k K c) = 1)
    (hu : w u < 1) (f : k[X]) : w (aeval u f - algebraMap k K (f.coeff 0)) < 1 := by
  have h0 : aeval u f = u * aeval u (divX f) + algebraMap k K (f.coeff 0) := by
    conv_lhs => rw [← X_mul_divX_add f]
    rw [map_add, map_mul, aeval_X, aeval_C]
  have h : aeval u f - algebraMap k K (f.coeff 0) = u * aeval u (divX f) := by
    rw [h0, add_sub_cancel_right]
  rw [h, map_mul]
  exact (mul_le_of_le_one_right' (aeval_le_one w htriv hu.le _)).trans_lt hu

/-- Let `w` be trivial on `k` with `w u < 1`. If `f 0 ≠ 0`, then `w (f u) = 1`. -/
theorem aeval_eq_one_of_coeff_zero_ne_zero (htriv : ∀ c : k, c ≠ 0 → w (algebraMap k K c) = 1)
    (hu : w u < 1) {f : k[X]} (hf : f.coeff 0 ≠ 0) : w (aeval u f) = 1 := by
  rw [← htriv _ hf]
  refine map_eq_of_sub_lt w ?_
  rw [htriv _ hf]
  exact aeval_sub_coeff_zero_lt_one w htriv hu f

/-- A nonzero polynomial is `X ^ m` times a polynomial with a nonzero constant term. -/
theorem _root_.Polynomial.exists_eq_X_pow_mul_coeff_zero_ne_zero {f : k[X]} (hf : f ≠ 0) :
    ∃ m : ℕ, ∃ g : k[X], f = X ^ m * g ∧ g.coeff 0 ≠ 0 := by
  obtain ⟨g, hg, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf 0
  rw [map_zero, sub_zero] at hg hdvd
  exact ⟨_, g, hg, fun h => hdvd (X_dvd_iff.mpr h)⟩

/-- Let `w` be trivial on `k` with `w u < 1`, and let `f = X ^ m g` with `g 0 ≠ 0`. Then `w (f u) = w u ^ m`. -/
theorem aeval_X_pow_mul (htriv : ∀ c : k, c ≠ 0 → w (algebraMap k K c) = 1) (hu : w u < 1)
    (m : ℕ) {g : k[X]} (hg : g.coeff 0 ≠ 0) : w (aeval u (X ^ m * g)) = w u ^ m := by
  rw [map_mul, map_pow, aeval_X, map_mul, map_pow, aeval_eq_one_of_coeff_zero_ne_zero w htriv hu hg,
    mul_one]

/-- Two valuations that are trivial on `k`, with the same value `< 1` at `u`, agree on the polynomials in `u`. -/
theorem aeval_eq_of_eq (w' : Valuation K ℤᵐ⁰) (htriv : ∀ c : k, c ≠ 0 → w (algebraMap k K c) = 1)
    (htriv' : ∀ c : k, c ≠ 0 → w' (algebraMap k K c) = 1) (hu : w u < 1) (huu : w u = w' u)
    (f : k[X]) : w (aeval u f) = w' (aeval u f) := by
  by_cases hf : f = 0
  · rw [hf, map_zero, map_zero, map_zero]
  obtain ⟨m, g, rfl, hg⟩ := exists_eq_X_pow_mul_coeff_zero_ne_zero hf
  rw [aeval_X_pow_mul w htriv hu m hg, aeval_X_pow_mul w' htriv' (huu ▸ hu) m hg, huu]

variable (hgen : ∀ z : K, ∃ p q : k[X], aeval u q ≠ 0 ∧ z * aeval u q = aeval u p)
include hgen

/-- Let `K = k(u)`, and let `w` be trivial on `k` with `w u < 1` and with the value `exp (-1)`. Then `w u = exp (-1)`. -/
theorem eq_exp_neg_one_of_lt_one (htriv : ∀ c : k, c ≠ 0 → w (algebraMap k K c) = 1)
    (hu : w u < 1) (hu0 : u ≠ 0) (hπ : ∃ π, w π = exp (-1 : ℤ)) : w u = exp (-1 : ℤ) := by
  obtain ⟨π, hπ⟩ := hπ
  obtain ⟨p, q, hq, hpq⟩ := hgen π
  have hq0 : q ≠ 0 := fun h => hq (by rw [h, map_zero])
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_eq_zero] at hpq
    rcases hpq with h | h
    · rw [h, map_zero] at hπ
      exact exp_ne_zero hπ.symm
    · exact hq h
  obtain ⟨a, q', rfl, hq'⟩ := exists_eq_X_pow_mul_coeff_zero_ne_zero hq0
  obtain ⟨b, p', rfl, hp'⟩ := exists_eq_X_pow_mul_coeff_zero_ne_zero hp0
  have hv := congrArg w hpq
  rw [map_mul, hπ, aeval_X_pow_mul w htriv hu a hq', aeval_X_pow_mul w htriv hu b hp'] at hv
  have hw0 : w u ≠ 0 := (ne_zero_iff w).mpr hu0
  rw [← exp_log hw0] at hv hu ⊢
  rw [← exp_nsmul, ← exp_nsmul, ← exp_add, exp_inj] at hv
  rw [exp_lt_one_iff] at hu
  rw [exp_inj]
  set m := log (w u)
  have h1 : (-m) * ((b : ℤ) - a) = 1 := by
    rw [nsmul_eq_mul, nsmul_eq_mul] at hv
    linarith
  exact neg_eq_iff_eq_neg.mp (Int.eq_one_of_mul_eq_one_right (by omega) h1)

/-- Let `K = k(u)`. There is at most one valuation of `K` that is trivial on `k`, takes the value `exp (-1)` and has `w u < 1`. -/
theorem eq_of_lt_one (w' : Valuation K ℤᵐ⁰) (htriv : ∀ c : k, c ≠ 0 → w (algebraMap k K c) = 1)
    (htriv' : ∀ c : k, c ≠ 0 → w' (algebraMap k K c) = 1) (hu : w u < 1) (hu' : w' u < 1)
    (hu0 : u ≠ 0) (hπ : ∃ π, w π = exp (-1 : ℤ)) (hπ' : ∃ π, w' π = exp (-1 : ℤ)) : w = w' := by
  have huu : w u = w' u := by
    rw [eq_exp_neg_one_of_lt_one w hgen htriv hu hu0 hπ,
      eq_exp_neg_one_of_lt_one w' hgen htriv' hu' hu0 hπ']
  refine ext fun z => ?_
  obtain ⟨p, q, hq, hpq⟩ := hgen z
  have h1 := congrArg w hpq
  have h2 := congrArg w' hpq
  rw [map_mul, aeval_eq_of_eq w w' htriv htriv' hu huu, aeval_eq_of_eq w w' htriv htriv' hu huu] at h1
  rw [map_mul, ← h1] at h2
  have hq' : w' (aeval u q) ≠ 0 := (ne_zero_iff w').mpr hq
  exact (mul_right_cancel₀ hq' h2).symm

/-- Let `K = k(u)`, and let `w` be trivial on `k` with `w u < 1` and with the value `exp (-1)`. Then each element `a` with `w a ≤ 1` is congruent to an element of `k`: `w (a - c) < 1` for some `c` in `k`. -/
theorem exists_sub_algebraMap_lt_one (htriv : ∀ c : k, c ≠ 0 → w (algebraMap k K c) = 1)
    (hu : w u < 1) (hu0 : u ≠ 0) (hπ : ∃ π, w π = exp (-1 : ℤ)) {a : K} (ha : w a ≤ 1) :
    ∃ c : k, w (a - algebraMap k K c) < 1 := by
  by_cases ha1 : w a < 1
  · exact ⟨0, by rwa [map_zero, sub_zero]⟩
  have ha1 : w a = 1 := le_antisymm ha (not_lt.mp ha1)
  obtain ⟨p, q, hq, hpq⟩ := hgen a
  have hq0 : q ≠ 0 := fun h => hq (by rw [h, map_zero])
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_eq_zero] at hpq
    rcases hpq with h | h
    · rw [h, map_zero] at ha1
      exact zero_ne_one ha1
    · exact hq h
  obtain ⟨m, g, rfl, hg⟩ := exists_eq_X_pow_mul_coeff_zero_ne_zero hq0
  obtain ⟨n, h, rfl, hh⟩ := exists_eq_X_pow_mul_coeff_zero_ne_zero hp0
  have hv := congrArg w hpq
  rw [map_mul, ha1, one_mul, aeval_X_pow_mul w htriv hu m hg, aeval_X_pow_mul w htriv hu n hh,
    eq_exp_neg_one_of_lt_one w hgen htriv hu hu0 hπ, ← exp_nsmul, ← exp_nsmul, exp_inj,
    nsmul_eq_mul, nsmul_eq_mul] at hv
  have hmn : m = n := by
    have : (m : ℤ) = n := by linarith
    exact_mod_cast this
  subst hmn
  have hgu : aeval u g ≠ 0 := fun h0 => hq (by rw [map_mul, h0, mul_zero])
  have hum : aeval u (X ^ m : k[X]) ≠ 0 := by
    rw [map_pow, aeval_X]
    exact pow_ne_zero _ hu0
  have hag : a * aeval u g = aeval u h := by
    rw [map_mul, map_mul, ← mul_assoc, mul_comm a, mul_assoc] at hpq
    exact mul_left_cancel₀ hum hpq
  refine ⟨h.coeff 0 / g.coeff 0, ?_⟩
  set c := h.coeff 0 / g.coeff 0
  have hr : (a - algebraMap k K c) * aeval u g = aeval u (h - Polynomial.C c * g) := by
    rw [sub_mul, hag, _root_.map_sub, _root_.map_mul, aeval_C]
  have hr0 : (h - Polynomial.C c * g).coeff 0 = 0 := by
    rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ hg, sub_self]
  have hlt := aeval_sub_coeff_zero_lt_one w htriv hu (h - Polynomial.C c * g)
  rw [hr0, map_zero, sub_zero, ← hr, map_mul,
    aeval_eq_one_of_coeff_zero_ne_zero w htriv hu hg, mul_one] at hlt
  exact hlt

omit hgen in
/-- Let `K = k(u)` with `u` transcendental over `k`. Then the `u`-adic valuation of `K` is trivial on `k` and has the value `exp (-1)` at `u`. -/
theorem exists_eq_exp_neg_one (htrans : ∀ q : k[X], aeval u q = 0 → q = 0)
    (hgen : ∀ z : K, ∃ p q : k[X], aeval u q ≠ 0 ∧ z * aeval u q = aeval u p) :
    ∃ w : Valuation K ℤᵐ⁰, (∀ c : k, c ≠ 0 → w (algebraMap k K c) = 1) ∧ w u = exp (-1 : ℤ) := by
  let : Algebra k[X] K := (aeval u).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap k[X] K) :=
    (injective_iff_map_eq_zero _).mpr htrans
  have : FaithfulSMul k[X] K := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : IsFractionRing k[X] K := IsFractionRing.of_field k[X] K fun z => by
    obtain ⟨p, q, hq, hpq⟩ := hgen z
    exact ⟨p, q, (eq_div_iff hq).mpr hpq⟩
  refine ⟨(idealX k).valuation K, fun c hc => ?_, ?_⟩
  · have h : algebraMap k K c = algebraMap k[X] K (Polynomial.C c) := (aeval_C u c).symm
    rw [h, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff, idealX_span,
      Ideal.mem_span_singleton, X_dvd_iff, coeff_C_zero]
    exact hc
  · have h : u = algebraMap k[X] K X := (aeval_X u).symm
    rw [h, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ X_ne_zero (idealX_span k)]

end Valuation
