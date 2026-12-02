/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.FundamentalIdentity
import MinimalModel.ForMathlib.FinitePoles

/-!
# The product formula for a function field of one variable

Let `k` be an algebraically closed field of characteristic zero, and let `K` be a field over `k` of transcendence degree at most one that is essentially of finite type over `k`. A place of `K` is a normalized discrete valuation of `K` that is trivial on `k`. A nonzero element `z` of `K` has as many zeros as poles, counted with their orders: the sum of `log (w z)` over the places `w` of `K` is zero (`Valuation.finsum_log_eq_zero`).

* If `z` is algebraic over `k`, then `z` and `z⁻¹` are integral over `k`. So `w z ≤ 1` and `w z⁻¹ ≤ 1`, and `w z = 1` at each place.
* If `z` is transcendental over `k`, then the zeros of `z` and the poles of `z`, counted with their orders, each add up to the degree `[K : k(z)]` (`Valuation.residue_and_finsum_of_transcendental` and `Valuation.finsum_pole_eq_finrank`).

This is a general fact that is not in Mathlib. It can go upstream.
-/

open WithZero

namespace Valuation

variable {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K]
  [Algebra.EssFiniteType k K]

/-- The product formula. Let `K` have transcendence degree at most one over `k`, and let `z ≠ 0` in `K`. Then the sum of `log (w z)` over the places `w` of `K` is zero. -/
theorem finsum_log_eq_zero (htr : Algebra.trdeg k K ≤ 1) {z : K} (hz : z ≠ 0) :
    ∑ᶠ w : {w : Valuation K ℤᵐ⁰ // (∀ a : k, a ≠ 0 → w (algebraMap k K a) = 1) ∧
        ∃ π, w π = exp (-1)}, log (w.1 z) = 0 := by
  have hk : ∀ w : Valuation K ℤᵐ⁰, (∀ a : k, a ≠ 0 → w (algebraMap k K a) = 1) →
      ∀ a : k, w (algebraMap k K a) ≤ 1 := fun w hw a => by
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
      exact zero_le
    · exact (hw a ha).le
  have hn : ∀ w : Valuation K ℤᵐ⁰, ∃ n : ℤ, w z = exp n := fun w =>
    ⟨log (w z), (exp_log ((Valuation.ne_zero_iff _).mpr hz)).symm⟩
  by_cases halg : IsAlgebraic k z
  · refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
    have h1 := w.1.le_one_of_isIntegral (hk w.1 w.2.1) halg.isIntegral
    have h2 := w.1.le_one_of_isIntegral (hk w.1 w.2.1) (IsAlgebraic.inv_iff.mpr halg).isIntegral
    obtain ⟨n, hn⟩ := hn w.1
    rw [hn, exp_le_one_iff] at h1
    rw [map_inv₀, hn, ← exp_neg, exp_le_one_iff] at h2
    rw [hn, log_exp]
    omega
  have ht : Transcendental k z := halg
  have hfin : ∀ y : K, y ≠ 0 → {w : {w : Valuation K ℤᵐ⁰ //
      (∀ a : k, a ≠ 0 → w (algebraMap k K a) = 1) ∧ ∃ π, w π = exp (-1)} | w.1 y < 1}.Finite :=
    fun y hy => ((finite_lt_one_of_trdeg_le_one htr hy).preimage
      Subtype.val_injective.injOn).subset fun w hw => ⟨w.2.1, w.2.2, hw⟩
  have e : ∀ w : {w : Valuation K ℤᵐ⁰ // (∀ a : k, a ≠ 0 → w (algebraMap k K a) = 1) ∧
      ∃ π, w π = exp (-1)}, log (w.1 z) =
        (if 1 < w.1 z then log (w.1 z) else 0) - (if w.1 z < 1 then -log (w.1 z) else 0) :=
    fun w => by
      obtain ⟨n, hn⟩ := hn w.1
      rw [hn, log_exp]
      simp only [one_lt_exp_iff, exp_lt_one_iff]
      split_ifs <;> omega
  have hpole : (Function.support fun w : {w : Valuation K ℤᵐ⁰ //
      (∀ a : k, a ≠ 0 → w (algebraMap k K a) = 1) ∧ ∃ π, w π = exp (-1)} =>
        if 1 < w.1 z then log (w.1 z) else 0).Finite := by
    refine (hfin z⁻¹ (inv_ne_zero hz)).subset fun w hw => ?_
    obtain ⟨n, hn⟩ := hn w.1
    rw [Function.mem_support, hn, log_exp] at hw
    simp only [one_lt_exp_iff] at hw
    change w.1 z⁻¹ < 1
    rw [map_inv₀, hn, ← exp_neg, exp_lt_one_iff]
    split_ifs at hw <;> omega
  have hzero : (Function.support fun w : {w : Valuation K ℤᵐ⁰ //
      (∀ a : k, a ≠ 0 → w (algebraMap k K a) = 1) ∧ ∃ π, w π = exp (-1)} =>
        if w.1 z < 1 then -log (w.1 z) else 0).Finite := by
    refine (hfin z hz).subset fun w hw => ?_
    obtain ⟨n, hn⟩ := hn w.1
    rw [Function.mem_support, hn, log_exp] at hw
    simp only [exp_lt_one_iff] at hw
    change w.1 z < 1
    rw [hn, exp_lt_one_iff]
    split_ifs at hw <;> omega
  rw [finsum_congr e, finsum_sub_distrib hpole hzero, finsum_pole_eq_finrank htr ht,
    (residue_and_finsum_of_transcendental htr ht).2, sub_self]

end Valuation
