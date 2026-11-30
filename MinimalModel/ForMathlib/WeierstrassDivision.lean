/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Tactic.LinearCombination
import MinimalModel.ForMathlib.ConvergentPowerSeries

/-!
# Weierstrass division and preparation for convergent power series

Let `𝕜` be a normed field, `σ` a finite type and `i : σ` a variable. Write `w` for the variable `X i` and `z` for the other variables. A power series `g` is regular of order `d` in `w` (`MvPowerSeries.IsRegularOfOrder i d g`) when `g(0, w) = w ^ d · (unit)`, that is, the coefficients of `1, w, …, w ^ (d - 1)` in `g` are zero and the coefficient of `w ^ d` is not zero.

* `MvPowerSeries.IsRegularOfOrder.exists_div`: Weierstrass division. If `g` is convergent and regular of order `d` in `w`, then each convergent `f` is `q * g + r` with `q` and `r` convergent and `r` of degree less than `d` in `w`.
* `MvPowerSeries.IsRegularOfOrder.eq_zero_of_mul_add_eq_zero`: the quotient and the remainder are unique among the convergent power series.
* `ConvergentPowerSeries.existsUnique_div`: the same two statements in the ring `ConvergentPowerSeries σ 𝕜`.
* `MvPowerSeries.IsRegularOfOrder.exists_weierstrass`: Weierstrass preparation. A convergent `g` that is regular of order `d` in `w` is `v * (w ^ d - r)` with `v` a convergent unit and `r` convergent, of degree less than `d` in `w`, with `r(0, w) = 0`. So `w ^ d - r` is a Weierstrass polynomial. `IsRegularOfOrder.weierstrass_unique` shows that `v` and `r` are unique.

The proof is the one of Grauert and Remmert with the weighted `ℓ¹` norm of `MinimalModel/ForMathlib/ConvergentPowerSeries.lean`. Division by `w ^ d` splits a series `f` as `divXPow i d f * w ^ d + modXPow i d f`, and both parts have norm at most the norm of `f`, up to the factor `s i ^ d`. After multiplication by a unit, `g = w ^ d + e` with `e(0, w) = 0`. Shrinking the radii of the variables `z` makes the norm of `e` small compared to `s i ^ d`, and then the division by `w ^ d + e` is a perturbation of the division by `w ^ d`: the iteration `f₀ = f`, `fₖ₊₁ = -(divXPow i d fₖ) * e` converges, and its terms have no monomial of degree less than `k` in `z`. So the sums of the quotients and the remainders are defined coefficient by coefficient, and their norms are finite.

Mathlib has Weierstrass division and preparation for formal power series in one variable over a complete local ring, in `Mathlib.RingTheory.PowerSeries.WeierstrassPreparation`. It has nothing for convergent power series. The next step is the Rückert basis theorem: `ConvergentPowerSeries σ 𝕜` is noetherian.
-/

open scoped ENNReal NNReal
open Finset

noncomputable section

namespace MvPowerSeries

variable {σ 𝕜 : Type*} [NormedField 𝕜]

section DegExcept

variable [Fintype σ] [DecidableEq σ]

/-- The degree of the monomial `m` in the variables other than `i`. -/
def degExcept (i : σ) (m : σ →₀ ℕ) : ℕ :=
  ∑ j ∈ univ.erase i, m j

theorem degExcept_add (i : σ) (a b : σ →₀ ℕ) :
    degExcept i (a + b) = degExcept i a + degExcept i b := by
  simp [degExcept, sum_add_distrib]

@[simp]
theorem degExcept_single (i : σ) (d : ℕ) : degExcept i (Finsupp.single i d) = 0 := by
  refine sum_eq_zero fun j hj => ?_
  rw [Finsupp.single_eq_of_ne (ne_of_mem_erase hj)]

@[simp]
theorem degExcept_add_single (i : σ) (m : σ →₀ ℕ) (d : ℕ) :
    degExcept i (m + Finsupp.single i d) = degExcept i m := by
  rw [degExcept_add, degExcept_single, add_zero]

theorem eq_single_of_degExcept_eq_zero {i : σ} {m : σ →₀ ℕ} (h : degExcept i m = 0) :
    m = Finsupp.single i (m i) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · rw [Finsupp.single_eq_of_ne hj]
    exact (sum_eq_zero_iff.mp h) j (mem_erase.mpr ⟨hj, mem_univ j⟩)

theorem exists_ne_of_degExcept_ne_zero {i : σ} {m : σ →₀ ℕ} (h : degExcept i m ≠ 0) :
    ∃ j, j ≠ i ∧ m j ≠ 0 := by
  obtain ⟨j, hj, hmj⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨j, ne_of_mem_erase hj, hmj⟩

/-- The series `f` has no monomial of degree less than `k` in the variables other than `i`. For `k = 1`, this says that `f` vanishes when these variables are zero. -/
def VanishesBelow (i : σ) (k : ℕ) (f : MvPowerSeries σ 𝕜) : Prop :=
  ∀ m, degExcept i m < k → coeff m f = 0

theorem vanishesBelow_zero_left (i : σ) (f : MvPowerSeries σ 𝕜) : VanishesBelow i 0 f :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem VanishesBelow.mul {i : σ} {k l : ℕ} {f g : MvPowerSeries σ 𝕜} (hf : VanishesBelow i k f)
    (hg : VanishesBelow i l g) : VanishesBelow i (k + l) (f * g) := by
  intro m hm
  rw [coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  rw [mem_antidiagonal] at hp
  have hdeg : degExcept i p.1 + degExcept i p.2 = degExcept i m := by rw [← hp, degExcept_add]
  rcases lt_or_ge (degExcept i p.1) k with h1 | h1
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem VanishesBelow.neg {i : σ} {k : ℕ} {f : MvPowerSeries σ 𝕜} (hf : VanishesBelow i k f) :
    VanishesBelow i k (-f) := fun m hm => by rw [map_neg, hf m hm, neg_zero]

theorem vanishesBelow_one_iff {i : σ} {f : MvPowerSeries σ 𝕜} :
    VanishesBelow i 1 f ↔ ∀ k, coeff (Finsupp.single i k) f = 0 := by
  constructor
  · intro hf k
    exact hf _ (by simp)
  · intro hf m hm
    rw [eq_single_of_degExcept_eq_zero (Nat.lt_one_iff.mp hm)]
    exact hf _

end DegExcept

section DivXPow

/-- The quotient of the division of `f` by `X i ^ d`, without its terms of degree less than `d` in `X i`. -/
def divXPow (i : σ) (d : ℕ) (f : MvPowerSeries σ 𝕜) : MvPowerSeries σ 𝕜 :=
  fun m => coeff (m + Finsupp.single i d) f

/-- The remainder of the division of `f` by `X i ^ d`: the terms of `f` of degree less than `d` in `X i`. -/
def modXPow (i : σ) (d : ℕ) (f : MvPowerSeries σ 𝕜) : MvPowerSeries σ 𝕜 :=
  fun m => if m i < d then coeff m f else 0

variable {i : σ} {d : ℕ}

theorem coeff_divXPow (m : σ →₀ ℕ) (f : MvPowerSeries σ 𝕜) :
    coeff m (divXPow i d f) = coeff (m + Finsupp.single i d) f :=
  rfl

theorem coeff_modXPow (m : σ →₀ ℕ) (f : MvPowerSeries σ 𝕜) :
    coeff m (modXPow i d f) = if m i < d then coeff m f else 0 :=
  rfl

theorem coeff_modXPow_of_le {m : σ →₀ ℕ} (hm : d ≤ m i) (f : MvPowerSeries σ 𝕜) :
    coeff m (modXPow i d f) = 0 := by
  rw [coeff_modXPow, ite_eq_right (not_lt.mpr hm)]

theorem divXPow_mul_add_modXPow (f : MvPowerSeries σ 𝕜) :
    divXPow i d f * X i ^ d + modXPow i d f = f := by
  ext m
  rw [map_add, X_pow_eq, coeff_mul_monomial, coeff_modXPow, coeff_divXPow]
  by_cases h : Finsupp.single i d ≤ m
  · have h' : ¬ m i < d := not_lt.mpr (Finsupp.single_le_iff.mp h)
    rw [ite_eq_left h, ite_eq_right h', mul_one, add_zero, tsub_add_cancel_of_le h]
  · have h' : m i < d := lt_of_not_ge fun h'' => h (Finsupp.single_le_iff.mpr h'')
    rw [ite_eq_right h, ite_eq_left h', zero_add]

theorem divXPow_neg (f : MvPowerSeries σ 𝕜) : divXPow i d (-f) = -divXPow i d f := by
  ext m
  simp [coeff_divXPow]

/-- Dividing `q * X i ^ d + r` by `X i ^ d` gives back `q` when `r` has degree less than `d` in `X i`. -/
theorem divXPow_mul_X_pow_add {q r : MvPowerSeries σ 𝕜} (hr : ∀ m, d ≤ m i → coeff m r = 0) :
    divXPow i d (q * X i ^ d + r) = q := by
  ext m
  rw [coeff_divXPow, map_add, X_pow_eq, coeff_mul_monomial, ite_eq_left le_add_self, add_tsub_cancel_right,
    mul_one, hr _ (by simp), add_zero]

theorem VanishesBelow.divXPow [Fintype σ] [DecidableEq σ] {k : ℕ} {f : MvPowerSeries σ 𝕜}
    (hf : VanishesBelow i k f) : VanishesBelow i k (divXPow i d f) := fun m hm => by
  rw [coeff_divXPow]
  exact hf _ (by rwa [degExcept_add_single])

theorem VanishesBelow.modXPow [Fintype σ] [DecidableEq σ] {k : ℕ} {f : MvPowerSeries σ 𝕜}
    (hf : VanishesBelow i k f) : VanishesBelow i k (modXPow i d f) := fun m hm => by
  rw [coeff_modXPow, hf m hm, ite_self]

end DivXPow

section Estimates

variable [Fintype σ] {i : σ} {d : ℕ}

theorem polyWeight_single (s : σ → ℝ≥0) (i : σ) (d : ℕ) :
    polyWeight s (Finsupp.single i d) = (s i : ℝ≥0∞) ^ d := by
  classical
  rw [polyWeight, Fintype.prod_eq_single i fun j hj => by rw [Finsupp.single_eq_of_ne hj, pow_zero],
    Finsupp.single_eq_same]

theorem weightedNorm_divXPow_mul_le (s : σ → ℝ≥0) (f : MvPowerSeries σ 𝕜) :
    weightedNorm s (divXPow i d f) * (s i : ℝ≥0∞) ^ d ≤ weightedNorm s f := by
  rw [weightedNorm, ← ENNReal.tsum_mul_right]
  calc ∑' m, (‖coeff m (divXPow i d f)‖₊ : ℝ≥0∞) * polyWeight s m * (s i : ℝ≥0∞) ^ d
      = ∑' m, (fun n => (‖coeff n f‖₊ : ℝ≥0∞) * polyWeight s n) (m + Finsupp.single i d) := by
        congr 1
        ext m
        dsimp only
        rw [coeff_divXPow, polyWeight_add, polyWeight_single, mul_assoc]
    _ ≤ weightedNorm s f :=
        ENNReal.tsum_comp_le_tsum_of_injective (f := fun m : σ →₀ ℕ => m + Finsupp.single i d)
          (add_left_injective _) fun n => (‖coeff n f‖₊ : ℝ≥0∞) * polyWeight s n

theorem weightedNorm_modXPow_le (s : σ → ℝ≥0) (f : MvPowerSeries σ 𝕜) :
    weightedNorm s (modXPow i d f) ≤ weightedNorm s f := by
  refine ENNReal.tsum_le_tsum fun m => ?_
  rw [coeff_modXPow]
  split_ifs
  · exact le_rfl
  · simp

theorem polyWeight_pos {s : σ → ℝ≥0} (hs : ∀ j, 0 < s j) (m : σ →₀ ℕ) : polyWeight s m ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (ENNReal.coe_ne_zero.mpr (hs j).ne')

theorem eq_zero_of_weightedNorm_eq_zero {s : σ → ℝ≥0} (hs : ∀ j, 0 < s j)
    {f : MvPowerSeries σ 𝕜} (h : weightedNorm s f = 0) : f = 0 := by
  ext m
  have hm := ENNReal.tsum_eq_zero.mp h m
  rw [mul_eq_zero, or_iff_left (polyWeight_pos hs m), ENNReal.coe_eq_zero, nnnorm_eq_zero] at hm
  rw [hm, map_zero]

theorem IsConvergent.divXPow {f : MvPowerSeries σ 𝕜} (hf : IsConvergent f) :
    IsConvergent (divXPow i d f) := by
  obtain ⟨s, hs, hfs⟩ := hf
  refine ⟨s, hs, ?_⟩
  have hpow : (s i : ℝ≥0∞) ^ d ≠ 0 := pow_ne_zero _ (ENNReal.coe_ne_zero.mpr (hs i).ne')
  have h := weightedNorm_divXPow_mul_le (i := i) (d := d) s f
  rw [← ENNReal.le_div_iff_mul_le (Or.inl hpow) (Or.inl (ENNReal.pow_ne_top ENNReal.coe_ne_top))]
    at h
  exact h.trans_lt (ENNReal.div_lt_top hfs.ne hpow)

theorem IsConvergent.modXPow {f : MvPowerSeries σ 𝕜} (hf : IsConvergent f) :
    IsConvergent (modXPow i d f) := by
  obtain ⟨s, hs, hfs⟩ := hf
  exact ⟨s, hs, (weightedNorm_modXPow_le s f).trans_lt hfs⟩

/-- The polyradius `s` with the radii of the variables other than `i` multiplied by `t`. -/
def scaleExcept [DecidableEq σ] (i : σ) (t : ℝ≥0) (s : σ → ℝ≥0) : σ → ℝ≥0 :=
  fun j => (if j = i then 1 else t) * s j

/-- If `g` vanishes when the variables other than `i` are zero, then shrinking their radii by `t ≤ 1` shrinks the norm of `g` by at least `t`. -/
theorem weightedNorm_scaleExcept_le [DecidableEq σ] (s : σ → ℝ≥0) {t : ℝ≥0} (ht : t ≤ 1)
    {g : MvPowerSeries σ 𝕜} (hg : VanishesBelow i 1 g) :
    weightedNorm (scaleExcept i t s) g ≤ t * weightedNorm s g := by
  rw [weightedNorm, weightedNorm, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun m => ?_
  rcases Nat.eq_zero_or_pos (degExcept i m) with hm | hm
  · rw [hg m (by omega)]
    simp
  obtain ⟨j, hji, hmj⟩ := exists_ne_of_degExcept_ne_zero hm.ne'
  set c : σ → ℝ≥0∞ := fun k => ((if k = i then 1 else t : ℝ≥0) : ℝ≥0∞) ^ m k
  have hw : polyWeight (scaleExcept i t s) m = (∏ k, c k) * polyWeight s m := by
    simp only [polyWeight, scaleExcept, c, ENNReal.coe_mul, mul_pow, prod_mul_distrib]
  have hc : ∏ k, c k ≤ t := by
    have hc1 : ∀ k, c k ≤ 1 := fun k => pow_le_one₀ zero_le
      (ENNReal.coe_le_one_iff.mpr (by split_ifs <;> simp [ht]))
    rw [← mul_prod_erase univ c (mem_univ j)]
    calc c j * ∏ k ∈ univ.erase j, c k ≤ (t : ℝ≥0∞) * 1 := by
          refine mul_le_mul' ?_ (prod_le_one fun k _ => hc1 k)
          simp only [c, ite_eq_right hji]
          calc (t : ℝ≥0∞) ^ m j ≤ (t : ℝ≥0∞) ^ 1 :=
                pow_le_pow_right_of_le_one' (ENNReal.coe_le_one_iff.mpr ht)
                  (Nat.one_le_iff_ne_zero.mpr hmj)
            _ = t := pow_one _
      _ = t := mul_one _
  rw [hw]
  calc (‖coeff m g‖₊ : ℝ≥0∞) * ((∏ k, c k) * polyWeight s m)
      = (∏ k, c k) * ((‖coeff m g‖₊ : ℝ≥0∞) * polyWeight s m) := mul_left_comm _ _ _
    _ ≤ t * ((‖coeff m g‖₊ : ℝ≥0∞) * polyWeight s m) := mul_le_mul_left hc _

omit [Fintype σ] in
theorem scaleExcept_le [DecidableEq σ] (s : σ → ℝ≥0) {t : ℝ≥0} (ht : t ≤ 1) :
    scaleExcept i t s ≤ s := fun j => by
  simp only [scaleExcept]
  split_ifs
  · rw [one_mul]
  · exact mul_le_of_le_one_left zero_le ht

/-- If `e` is convergent and vanishes when the variables other than `i` are zero, there is a polyradius where `x` has finite norm and the norm of `e` is at most half of `s i ^ d`. -/
theorem exists_radius [DecidableEq σ] {x e : MvPowerSeries σ 𝕜} (hx : IsConvergent x)
    (he : IsConvergent e) (he0 : VanishesBelow i 1 e) (d : ℕ) :
    ∃ s : σ → ℝ≥0, (∀ j, 0 < s j) ∧ weightedNorm s x < ⊤ ∧
      weightedNorm s e ≤ 2⁻¹ * (s i : ℝ≥0∞) ^ d := by
  obtain ⟨s, hs, hxs, hes⟩ := hx.exists_common he
  set N := (weightedNorm s e).toNNReal
  have hN : weightedNorm s e = N := (ENNReal.coe_toNNReal hes.ne).symm
  set c : ℝ≥0 := min 1 (2⁻¹ * s i ^ d)
  have hc : 0 < c := lt_min one_pos (mul_pos (by norm_num) (pow_pos (hs i) d))
  set t : ℝ≥0 := c * (N + 1)⁻¹
  have hN1 : (0 : ℝ≥0) < N + 1 := add_pos_of_nonneg_of_pos zero_le one_pos
  have ht0 : 0 < t := mul_pos hc (inv_pos.mpr hN1)
  have ht1 : t ≤ 1 :=
    mul_le_one' (min_le_left _ _) (inv_le_one_of_one_le₀ (le_add_of_nonneg_left zero_le))
  have htN : t * N ≤ 2⁻¹ * s i ^ d := by
    calc t * N = c * (N / (N + 1)) := by rw [mul_assoc, div_eq_inv_mul]
      _ ≤ c * 1 := mul_le_mul_right (div_le_one_of_le₀ (le_add_of_nonneg_right zero_le) zero_le) _
      _ = c := mul_one c
      _ ≤ 2⁻¹ * s i ^ d := min_le_right _ _
  refine ⟨scaleExcept i t s, fun j => mul_pos (by split_ifs <;> simp [ht0]) (hs j),
    (weightedNorm_mono (scaleExcept_le s ht1) x).trans_lt hxs, ?_⟩
  have hsi : scaleExcept i t s i = s i := by simp [scaleExcept]
  rw [hsi]
  refine (weightedNorm_scaleExcept_le s ht1 he0).trans ?_
  rw [hN, ← ENNReal.coe_mul]
  refine (ENNReal.coe_le_coe.mpr htN).trans_eq ?_
  rw [ENNReal.coe_mul, ENNReal.coe_inv two_ne_zero, ENNReal.coe_pow, ENNReal.coe_ofNat]

end Estimates

section Iteration

variable [Fintype σ] [DecidableEq σ] (i : σ) (d : ℕ) (e f : MvPowerSeries σ 𝕜)

/-- The iteration of the division by `X i ^ d + e`: `f₀ = f` and `fₖ₊₁ = -(divXPow i d fₖ) * e`. -/
def divIter : ℕ → MvPowerSeries σ 𝕜
  | 0 => f
  | k + 1 => -(divXPow i d (divIter k) * e)

/-- The partial sums of the quotients of the division by `X i ^ d + e`. -/
def divQuot (n : ℕ) : MvPowerSeries σ 𝕜 :=
  ∑ k ∈ range n, divXPow i d (divIter i d e f k)

/-- The partial sums of the remainders of the division by `X i ^ d + e`. -/
def divRem (n : ℕ) : MvPowerSeries σ 𝕜 :=
  ∑ k ∈ range n, modXPow i d (divIter i d e f k)

/-- The series whose coefficient at `m` is the coefficient of `Q (degExcept i m + 1)`. When the coefficients of `Q n` at `m` do not change for `n > degExcept i m`, this is the limit of `Q n`. -/
def limExcept (Q : ℕ → MvPowerSeries σ 𝕜) : MvPowerSeries σ 𝕜 :=
  fun m => coeff m (Q (degExcept i m + 1))

variable {i d e f}

omit [Fintype σ] [DecidableEq σ] in
theorem divIter_succ (k : ℕ) :
    divIter i d e f (k + 1) = -(divXPow i d (divIter i d e f k) * e) :=
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem eq_divQuot_mul_add (n : ℕ) :
    f = divQuot i d e f n * (X i ^ d + e) + divRem i d e f n + divIter i d e f n := by
  induction n with
  | zero => simp [divQuot, divRem, divIter]
  | succ n ih =>
    have h := divXPow_mul_add_modXPow (i := i) (d := d) (divIter i d e f n)
    rw [divQuot, divRem, sum_range_succ, sum_range_succ, divIter_succ]
    rw [divQuot, divRem] at ih
    linear_combination ih - h

theorem vanishesBelow_divIter (he0 : VanishesBelow i 1 e) (k : ℕ) :
    VanishesBelow i k (divIter i d e f k) := by
  induction k with
  | zero => exact vanishesBelow_zero_left i f
  | succ k ih =>
    rw [divIter_succ]
    exact (ih.divXPow.mul he0).neg

theorem coeff_limExcept_eq {Q : ℕ → MvPowerSeries σ 𝕜}
    (hQ : ∀ m k, degExcept i m < k → coeff m (Q (k + 1)) = coeff m (Q k)) {m : σ →₀ ℕ} {n : ℕ}
    (hn : degExcept i m < n) : coeff m (limExcept i Q) = coeff m (Q n) := by
  change coeff m (Q (degExcept i m + 1)) = _
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [ih, hQ m n (by omega)]

theorem divQuot_stable (he0 : VanishesBelow i 1 e) (m : σ →₀ ℕ) (k : ℕ) (hk : degExcept i m < k) :
    coeff m (divQuot i d e f (k + 1)) = coeff m (divQuot i d e f k) := by
  rw [divQuot, divQuot, sum_range_succ, map_add, coeff_divXPow,
    vanishesBelow_divIter he0 k _ (by rwa [degExcept_add_single]), add_zero]

theorem divRem_stable (he0 : VanishesBelow i 1 e) (m : σ →₀ ℕ) (k : ℕ) (hk : degExcept i m < k) :
    coeff m (divRem i d e f (k + 1)) = coeff m (divRem i d e f k) := by
  rw [divRem, divRem, sum_range_succ, map_add, coeff_modXPow, vanishesBelow_divIter he0 k _ hk,
    ite_self, add_zero]

theorem eq_limExcept_mul_add (he0 : VanishesBelow i 1 e) :
    f = limExcept i (divQuot i d e f) * (X i ^ d + e) + limExcept i (divRem i d e f) := by
  ext m
  have hmn : degExcept i m < degExcept i m + 1 := Nat.lt_succ_self _
  conv_lhs => rw [eq_divQuot_mul_add (i := i) (d := d) (e := e) (f := f) (degExcept i m + 1)]
  rw [map_add, map_add, map_add, vanishesBelow_divIter he0 _ m hmn, add_zero,
    coeff_limExcept_eq (divRem_stable he0) hmn, coeff_mul, coeff_mul]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  have hp1 : degExcept i p.1 < degExcept i m + 1 := by
    rw [← hp, degExcept_add]
    omega
  rw [coeff_limExcept_eq (divQuot_stable he0) hp1]

variable (s : σ → ℝ≥0)

omit [DecidableEq σ] in
theorem weightedNorm_divIter_le (he : weightedNorm s e ≤ 2⁻¹ * (s i : ℝ≥0∞) ^ d) (k : ℕ) :
    weightedNorm s (divIter i d e f k) ≤ 2⁻¹ ^ k * weightedNorm s f := by
  induction k with
  | zero => simp [divIter]
  | succ k ih =>
    rw [divIter_succ, weightedNorm_neg]
    calc weightedNorm s (divXPow i d (divIter i d e f k) * e)
        ≤ weightedNorm s (divXPow i d (divIter i d e f k)) * weightedNorm s e :=
          weightedNorm_mul_le _ _ _
      _ ≤ weightedNorm s (divXPow i d (divIter i d e f k)) * (2⁻¹ * (s i : ℝ≥0∞) ^ d) :=
          mul_le_mul_right he _
      _ = 2⁻¹ * (weightedNorm s (divXPow i d (divIter i d e f k)) * (s i : ℝ≥0∞) ^ d) := by
          ring
      _ ≤ 2⁻¹ * weightedNorm s (divIter i d e f k) :=
          mul_le_mul_right (weightedNorm_divXPow_mul_le s _) _
      _ ≤ 2⁻¹ * (2⁻¹ ^ k * weightedNorm s f) := mul_le_mul_right ih _
      _ = 2⁻¹ ^ (k + 1) * weightedNorm s f := by ring

omit [DecidableEq σ] in
theorem sum_weightedNorm_divIter_le (he : weightedNorm s e ≤ 2⁻¹ * (s i : ℝ≥0∞) ^ d) (n : ℕ) :
    ∑ k ∈ range n, weightedNorm s (divIter i d e f k) ≤ 2 * weightedNorm s f :=
  calc ∑ k ∈ range n, weightedNorm s (divIter i d e f k)
      ≤ ∑ k ∈ range n, 2⁻¹ ^ k * weightedNorm s f :=
        sum_le_sum fun k _ => weightedNorm_divIter_le s he k
    _ ≤ ∑' k, 2⁻¹ ^ k * weightedNorm s f := ENNReal.sum_le_tsum _
    _ = 2 * weightedNorm s f := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

theorem weightedNorm_limExcept_le {Q : ℕ → MvPowerSeries σ 𝕜}
    (hQ : ∀ m k, degExcept i m < k → coeff m (Q (k + 1)) = coeff m (Q k)) {B : ℝ≥0∞}
    (hB : ∀ n, weightedNorm s (Q n) ≤ B) : weightedNorm s (limExcept i Q) ≤ B := by
  rw [weightedNorm, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  calc ∑ m ∈ F, (‖coeff m (limExcept i Q)‖₊ : ℝ≥0∞) * polyWeight s m
      = ∑ m ∈ F, (‖coeff m (Q (F.sup (degExcept i) + 1))‖₊ : ℝ≥0∞) * polyWeight s m :=
        sum_congr rfl fun m hm => by
          rw [coeff_limExcept_eq hQ (Nat.lt_succ_of_le (le_sup (f := degExcept i) hm))]
    _ ≤ weightedNorm s (Q (F.sup (degExcept i) + 1)) := ENNReal.sum_le_tsum F
    _ ≤ B := hB _

/-- Weierstrass division by `X i ^ d + e` when `e` vanishes for `z = 0`. The quotient and the remainder have the same terms of degree zero in `z` as for the division by `X i ^ d`. -/
theorem exists_div_X_pow_add (hf : IsConvergent f) (he : IsConvergent e)
    (he0 : VanishesBelow i 1 e) :
    ∃ q r : MvPowerSeries σ 𝕜, IsConvergent q ∧ IsConvergent r ∧
      (∀ m, d ≤ m i → coeff m r = 0) ∧ f = q * (X i ^ d + e) + r ∧
      ∀ m, degExcept i m = 0 →
        coeff m q = coeff m (divXPow i d f) ∧ coeff m r = coeff m (modXPow i d f) := by
  obtain ⟨s, hs, hfs, hes⟩ := exists_radius hf he he0 d
  have hpow : (s i : ℝ≥0∞) ^ d ≠ 0 := pow_ne_zero _ (ENNReal.coe_ne_zero.mpr (hs i).ne')
  have hpowt : (s i : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have h2f : 2 * weightedNorm s f ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfs.ne
  refine ⟨limExcept i (divQuot i d e f), limExcept i (divRem i d e f), ⟨s, hs, ?_⟩, ⟨s, hs, ?_⟩,
    ?_, eq_limExcept_mul_add he0, ?_⟩
  · refine (weightedNorm_limExcept_le s (divQuot_stable he0) fun n => ?_).trans_lt
      (ENNReal.div_lt_top h2f hpow)
    rw [ENNReal.le_div_iff_mul_le (Or.inl hpow) (Or.inl hpowt)]
    calc weightedNorm s (divQuot i d e f n) * (s i : ℝ≥0∞) ^ d
        ≤ (∑ k ∈ range n, weightedNorm s (divXPow i d (divIter i d e f k))) * (s i : ℝ≥0∞) ^ d :=
          mul_le_mul_left (weightedNorm_sum_le _ _ _) _
      _ = ∑ k ∈ range n, weightedNorm s (divXPow i d (divIter i d e f k)) * (s i : ℝ≥0∞) ^ d :=
          sum_mul _ _ _
      _ ≤ ∑ k ∈ range n, weightedNorm s (divIter i d e f k) :=
          sum_le_sum fun k _ => weightedNorm_divXPow_mul_le s _
      _ ≤ 2 * weightedNorm s f := sum_weightedNorm_divIter_le s hes n
  · refine (weightedNorm_limExcept_le s (divRem_stable he0) fun n => ?_).trans_lt h2f.lt_top
    calc weightedNorm s (divRem i d e f n)
        ≤ ∑ k ∈ range n, weightedNorm s (modXPow i d (divIter i d e f k)) := weightedNorm_sum_le _ _ _
      _ ≤ ∑ k ∈ range n, weightedNorm s (divIter i d e f k) :=
          sum_le_sum fun k _ => weightedNorm_modXPow_le s _
      _ ≤ 2 * weightedNorm s f := sum_weightedNorm_divIter_le s hes n
  · intro m hm
    change coeff m (divRem i d e f (degExcept i m + 1)) = 0
    rw [divRem, map_sum]
    exact sum_eq_zero fun k _ => coeff_modXPow_of_le hm _
  · intro m hm
    constructor
    · change coeff m (divQuot i d e f (degExcept i m + 1)) = _
      rw [hm, zero_add, divQuot, sum_range_one]
      rfl
    · change coeff m (divRem i d e f (degExcept i m + 1)) = _
      rw [hm, zero_add, divRem, sum_range_one]
      rfl

end Iteration

section Regular

/-- The power series `g` is regular of order `d` in the variable `X i`: `g(0, X i) = X i ^ d · (unit)`. That is, the coefficients of `1, X i, …, X i ^ (d - 1)` in `g` are zero and the coefficient of `X i ^ d` is not zero. -/
def IsRegularOfOrder (i : σ) (d : ℕ) (g : MvPowerSeries σ 𝕜) : Prop :=
  (∀ k < d, coeff (Finsupp.single i k) g = 0) ∧ coeff (Finsupp.single i d) g ≠ 0

variable [Fintype σ] {i : σ} {d : ℕ} {g : MvPowerSeries σ 𝕜}

/-- A regular series of order `d` is a unit times `X i ^ d + e` with `e` zero for `z = 0`. -/
theorem IsRegularOfOrder.exists_unit_mul [DecidableEq σ] (hg : IsRegularOfOrder i d g)
    (hgc : IsConvergent g) :
    ∃ u e : MvPowerSeries σ 𝕜, IsConvergent u ∧ constantCoeff u ≠ 0 ∧ IsConvergent e ∧
      VanishesBelow i 1 e ∧ g = u * (X i ^ d + e) := by
  set u := divXPow i d g
  set h := modXPow i d g
  have hu0 : constantCoeff u ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_divXPow, zero_add]
    exact hg.2
  have hh0 : VanishesBelow i 1 h := vanishesBelow_one_iff.mpr fun k => by
    rw [coeff_modXPow, Finsupp.single_eq_same]
    split_ifs with hk
    · exact hg.1 k hk
    · rfl
  have hu : u * u⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ hu0
  refine ⟨u, h * u⁻¹, hgc.divXPow, hu0, hgc.modXPow.mul hgc.divXPow.inv,
    hh0.mul (vanishesBelow_zero_left i u⁻¹), ?_⟩
  calc g = u * X i ^ d + h := (divXPow_mul_add_modXPow g).symm
    _ = u * (X i ^ d + h * u⁻¹) := by linear_combination (-h) * hu

/-- **Weierstrass division** for convergent power series. If `g` is convergent and regular of order `d` in `X i`, then each convergent `f` is `q * g + r` with `q` and `r` convergent and `r` of degree less than `d` in `X i`. -/
theorem IsRegularOfOrder.exists_div (hg : IsRegularOfOrder i d g) (hgc : IsConvergent g)
    {f : MvPowerSeries σ 𝕜} (hf : IsConvergent f) :
    ∃ q r : MvPowerSeries σ 𝕜, IsConvergent q ∧ IsConvergent r ∧
      (∀ m, d ≤ m i → coeff m r = 0) ∧ f = q * g + r := by
  classical
  obtain ⟨u, e, hu, hu0, he, he0, hge⟩ := hg.exists_unit_mul hgc
  obtain ⟨q, r, hq, hr, hrd, hfqr, -⟩ := exists_div_X_pow_add (d := d) hf he he0
  refine ⟨q * u⁻¹, r, hq.mul hu.inv, hr, hrd, ?_⟩
  calc f = q * (X i ^ d + e) + r := hfqr
    _ = q * u⁻¹ * (u * (X i ^ d + e)) + r := by
        rw [mul_assoc q, ← mul_assoc u⁻¹, MvPowerSeries.inv_mul_cancel _ hu0, one_mul]
    _ = q * u⁻¹ * g + r := by rw [← hge]

/-- Uniqueness in **Weierstrass division**: if `q * g + r = 0` with `q` convergent and `r` of degree less than `d` in `X i`, then `q = 0` and `r = 0`. -/
theorem IsRegularOfOrder.eq_zero_of_mul_add_eq_zero (hg : IsRegularOfOrder i d g)
    (hgc : IsConvergent g) {q r : MvPowerSeries σ 𝕜} (hq : IsConvergent q)
    (hrd : ∀ m, d ≤ m i → coeff m r = 0) (h : q * g + r = 0) : q = 0 ∧ r = 0 := by
  classical
  obtain ⟨u, e, hu, hu0, he, he0, hge⟩ := hg.exists_unit_mul hgc
  have h1 : q * u * X i ^ d + r = -(q * u * e) := by
    rw [hge] at h
    linear_combination h
  have h2 : q * u = -divXPow i d (q * u * e) := by
    rw [← divXPow_neg, ← h1, divXPow_mul_X_pow_add hrd]
  obtain ⟨s, hs, hQs, hes⟩ := exists_radius (hq.mul hu) he he0 d
  have hpow : (s i : ℝ≥0∞) ^ d ≠ 0 := pow_ne_zero _ (ENNReal.coe_ne_zero.mpr (hs i).ne')
  have hpowt : (s i : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hx : weightedNorm s (q * u) * (s i : ℝ≥0∞) ^ d ≤
      2⁻¹ * (weightedNorm s (q * u) * (s i : ℝ≥0∞) ^ d) :=
    calc weightedNorm s (q * u) * (s i : ℝ≥0∞) ^ d
        = weightedNorm s (divXPow i d (q * u * e)) * (s i : ℝ≥0∞) ^ d := by
          conv_lhs => rw [h2, weightedNorm_neg]
      _ ≤ weightedNorm s (q * u * e) := weightedNorm_divXPow_mul_le s _
      _ ≤ weightedNorm s (q * u) * weightedNorm s e := weightedNorm_mul_le s _ _
      _ ≤ weightedNorm s (q * u) * (2⁻¹ * (s i : ℝ≥0∞) ^ d) := mul_le_mul_right hes _
      _ = 2⁻¹ * (weightedNorm s (q * u) * (s i : ℝ≥0∞) ^ d) := by ring
  have hx0 : weightedNorm s (q * u) * (s i : ℝ≥0∞) ^ d = 0 := by
    by_contra hne
    have hlt := ENNReal.half_lt_self hne (ENNReal.mul_ne_top hQs.ne hpowt)
    rw [ENNReal.div_eq_inv_mul] at hlt
    exact absurd hx (not_le.mpr hlt)
  have hQ0 : q * u = 0 :=
    eq_zero_of_weightedNorm_eq_zero hs ((mul_eq_zero.mp hx0).resolve_right hpow)
  have hq0 : q = 0 :=
    calc q = q * u * u⁻¹ := by rw [mul_assoc, MvPowerSeries.mul_inv_cancel _ hu0, mul_one]
      _ = 0 := by rw [hQ0, zero_mul]
  refine ⟨hq0, ?_⟩
  rwa [hq0, zero_mul, zero_add] at h

/-- **Weierstrass preparation** for convergent power series. If `g` is convergent and regular of order `d` in `X i`, then `g = v * (X i ^ d - r)` with `v` a convergent unit and `r` convergent, of degree less than `d` in `X i` and zero for `z = 0`. So `X i ^ d - r` is a Weierstrass polynomial. -/
theorem IsRegularOfOrder.exists_weierstrass (hg : IsRegularOfOrder i d g) (hgc : IsConvergent g) :
    ∃ v r : MvPowerSeries σ 𝕜, IsConvergent v ∧ constantCoeff v ≠ 0 ∧ IsConvergent r ∧
      (∀ m, d ≤ m i → coeff m r = 0) ∧ (∀ k, coeff (Finsupp.single i k) r = 0) ∧
      g = v * (X i ^ d - r) := by
  classical
  obtain ⟨u, e, hu, hu0, he, he0, hge⟩ := hg.exists_unit_mul hgc
  have hXc : IsConvergent (X i ^ d : MvPowerSeries σ 𝕜) :=
    (convergentSubalgebra σ 𝕜).pow_mem (isConvergent_X i) d
  obtain ⟨q, r, hq, hr, hrd, hX, h0⟩ := exists_div_X_pow_add (d := d) hXc he he0
  have hq0 : constantCoeff q = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, (h0 0 (by simp [degExcept])).1, coeff_divXPow,
      zero_add, coeff_X_pow, ite_eq_left rfl]
  have hr0 : ∀ k, coeff (Finsupp.single i k) r = 0 := fun k => by
    rw [(h0 _ (degExcept_single i k)).2, coeff_modXPow, coeff_X_pow]
    split_ifs with h1 h2
    · rw [h2, Finsupp.single_eq_same] at h1
      exact absurd h1 (lt_irrefl d)
    · rfl
    · rfl
  set w := q * u⁻¹
  have hw0 : constantCoeff w ≠ 0 := by
    rw [map_mul, hq0, one_mul, constantCoeff_inv]
    exact inv_ne_zero hu0
  have hXw : X i ^ d - r = w * g := by
    calc X i ^ d - r = q * (X i ^ d + e) := by rw [sub_eq_iff_eq_add]; exact hX
      _ = w * g := by
        rw [hge, mul_assoc q, ← mul_assoc u⁻¹, MvPowerSeries.inv_mul_cancel _ hu0, one_mul]
  refine ⟨w⁻¹, r, (hq.mul hu.inv).inv, by rw [constantCoeff_inv]; exact inv_ne_zero hw0, hr, hrd, hr0, ?_⟩
  rw [hXw, ← mul_assoc, MvPowerSeries.inv_mul_cancel _ hw0, one_mul]

/-- Uniqueness in **Weierstrass preparation**: the unit and the Weierstrass polynomial are unique. -/
theorem IsRegularOfOrder.weierstrass_unique (hg : IsRegularOfOrder i d g) (hgc : IsConvergent g)
    {v r v' r' : MvPowerSeries σ 𝕜} (hv : IsConvergent v) (hv0 : constantCoeff v ≠ 0)
    (hrd : ∀ m, d ≤ m i → coeff m r = 0) (hgv : g = v * (X i ^ d - r))
    (hv' : IsConvergent v') (hv0' : constantCoeff v' ≠ 0)
    (hrd' : ∀ m, d ≤ m i → coeff m r' = 0) (hgv' : g = v' * (X i ^ d - r')) :
    v = v' ∧ r = r' := by
  have hX : ∀ {v r : MvPowerSeries σ 𝕜}, constantCoeff v ≠ 0 → g = v * (X i ^ d - r) →
      v⁻¹ * g = X i ^ d - r := fun hv0 hgv => by
    rw [hgv, ← mul_assoc, MvPowerSeries.inv_mul_cancel _ hv0, one_mul]
  have h := hg.eq_zero_of_mul_add_eq_zero hgc (r := r + -r') (hv.inv.add hv'.inv.neg)
    (fun m hm => by rw [map_add, map_neg, hrd m hm, hrd' m hm, neg_zero, add_zero])
    (by linear_combination hX (r := r) hv0 hgv - hX (r := r') hv0' hgv')
  have hinv : v⁻¹ = v'⁻¹ := by rw [← sub_eq_zero, sub_eq_add_neg]; exact h.1
  refine ⟨?_, by rw [← sub_eq_zero, sub_eq_add_neg]; exact h.2⟩
  calc v = v * (v'⁻¹ * v') := by rw [MvPowerSeries.inv_mul_cancel _ hv0', mul_one]
    _ = v * (v⁻¹ * v') := by rw [hinv]
    _ = v' := by rw [← mul_assoc, MvPowerSeries.mul_inv_cancel _ hv0, one_mul]

end Regular

end MvPowerSeries

open MvPowerSeries

namespace ConvergentPowerSeries

variable {σ 𝕜 : Type*} [Fintype σ] [NormedField 𝕜] {i : σ} {d : ℕ}

/-- **Weierstrass division** in the ring of convergent power series: if `g` is regular of order `d` in `X i`, then each `f` is `q * g + r` for a unique pair `(q, r)` with `r` of degree less than `d` in `X i`. -/
theorem existsUnique_div {g : ConvergentPowerSeries σ 𝕜}
    (hg : IsRegularOfOrder i d (g : MvPowerSeries σ 𝕜)) (f : ConvergentPowerSeries σ 𝕜) :
    ∃! qr : ConvergentPowerSeries σ 𝕜 × ConvergentPowerSeries σ 𝕜,
      (∀ m, d ≤ m i → coeff m (qr.2 : MvPowerSeries σ 𝕜) = 0) ∧ f = qr.1 * g + qr.2 := by
  obtain ⟨q, r, hq, hr, hrd, hf⟩ := hg.exists_div g.isConvergent f.isConvergent
  set Q : ConvergentPowerSeries σ 𝕜 := ⟨q, hq⟩
  set R : ConvergentPowerSeries σ 𝕜 := ⟨r, hr⟩
  have hfQR : f = Q * g + R := Subtype.ext hf
  refine ⟨(Q, R), ⟨hrd, hfQR⟩, ?_⟩
  rintro ⟨q', r'⟩ ⟨hrd', hf'⟩
  have hzero : (q' - Q) * g + (r' - R) = 0 := by linear_combination hf'.symm.trans hfQR
  have h := hg.eq_zero_of_mul_add_eq_zero g.isConvergent (r := ((r' - R : ConvergentPowerSeries σ 𝕜) :
    MvPowerSeries σ 𝕜)) (q' - Q).isConvergent
    (fun m hm => by
      change coeff m ((r' : MvPowerSeries σ 𝕜) - r) = 0
      rw [map_sub, hrd' m hm, hrd m hm, sub_zero])
    (congrArg Subtype.val hzero)
  exact Prod.ext (sub_eq_zero.mp (Subtype.ext h.1)) (sub_eq_zero.mp (Subtype.ext h.2))

end ConvergentPowerSeries
