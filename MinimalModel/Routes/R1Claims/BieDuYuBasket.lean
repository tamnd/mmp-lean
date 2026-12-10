/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Route R1: the initial baskets of Bie, Du and Yu (part BDY1)

This file checks the part BDY1 of the claim record `claims/arXiv-2611-12786.yaml` of tamnd/mmp: Bie, Du and Yu, "The Minimum Canonical Volume of Threefolds of General Type", arXiv:2611.12786 v1, Section 3, Lemma 3.1 and the count of the initial baskets before Proposition 3.2. The main claim of the paper, `vol ≥ 1/420` for a smooth threefold of general type, is not proved here.

Section 3 works with the numbers `x = χ(𝒪_Y) ∈ {2, 3}`, the plurigenera `p₃, p₄, p₅, p₆, P₇ ∈ {0, 1}` and the multiplicities `n⁰_{1,r}` of the tail of the canonical initial basket, for `r ≥ 5`. Put `σ₅ = ∑_{r ≥ 5} n⁰_{1,r}`. The paper states

* (3.1): `n⁰_{1,5} + 2 ∑_{r ≥ 6} n⁰_{1,r} = p₄ + p₅ + p₆ - p₃ - P₇ ≤ 3`;
* (3.2): `V(B⁽⁵⁾) = (x - 3p₃ + p₅ + 2p₆ - 13σ₅) / 60 + ∑_{r ≥ 5} n⁰_{1,r} / r > 0`.

The file has three steps.

* Step 1 is Lemma 3.1: under (3.1) and (3.2), each `r` with `n⁰_{1,r} > 0` satisfies `r ≤ 8` (`tail_index_le_eight`). The tail is a finitely supported function `ℕ →₀ ℕ`, so no bound on `r` is assumed.
* Step 2 checks that (3.2) is the formula (2.2), `V = 6χ - ∑ n b + ∑ n b² / r`, for the basket `B⁽⁵⁾`. This basket has the multiplicities `n⁰_{1,2} - ε₅`, `n⁰_{1,3} - ε₅`, `n⁰_{1,4}` and `ε₅` at `(1, 2)`, `(1, 3)`, `(1, 4)` and `(2, 5)`, from the identities that the paper takes from [CC10I, (3.6) to (3.8)], and the tail (`volume_basketFive`).
* Step 3 counts the initial baskets. By step 1 and (3.1) a tail is given by `(n₅, n₆, n₇, n₈)` with `n₅ ≤ 3` and `n₆, n₇, n₈ ≤ 1`. The tuples that satisfy (3.1), nonnegative multiplicities, `V(B⁽⁵⁾) ≥ 1/1680`, `P₃ > 0 → P₆ > 0` and `P₃ P₄ > 0 → P₇ > 0` are 25 for `x = 2` and 31 for `x = 3` (`card_initialBaskets_two`, `card_initialBaskets_three`). These are the numbers of the paper.

What is not checked: Proposition 2.1, the formulas (2.1) and (2.2) themselves, the identities of [CC10I, (3.6) to (3.8)], and the packing enumeration of Proposition 3.2 (part BDY2). So this file does not prove Theorem 1.1. It checks the arithmetic of Lemma 3.1 and of the list of the initial baskets.

## Main results

* `MinimalModel.BieDuYu.tail_index_le_eight`: Lemma 3.1.
* `MinimalModel.BieDuYu.volume_basketFive`: (3.2) is (2.2) for the basket `B⁽⁵⁾`.
* `MinimalModel.BieDuYu.mem_initialBaskets`: the finite set `initialBaskets x` is the set of the initial baskets.
* `MinimalModel.BieDuYu.card_initialBaskets_two` and `MinimalModel.BieDuYu.card_initialBaskets_three`: the counts 25 and 31.
-/

namespace MinimalModel.BieDuYu

open Finset

section Lemma31

/-- The sum `σ₅` of the multiplicities of a tail. -/
def sigma (n : ℕ →₀ ℕ) : ℕ := ∑ r ∈ n.support, n r

/-- The left side `n₅ + 2 ∑_{r ≥ 6} n_r` of (3.1). -/
def tailWeight (n : ℕ →₀ ℕ) : ℕ := n 5 + 2 * ∑ r ∈ n.support.filter (6 ≤ ·), n r

/-- The volume (3.2) of the basket `B⁽⁵⁾`, as a function of `x`, `p₃`, `p₅`, `p₆` and the tail. -/
def tailVolume (x p₃ p₅ p₆ : ℕ) (n : ℕ →₀ ℕ) : ℚ :=
  ((x : ℚ) - 3 * p₃ + p₅ + 2 * p₆ - 13 * sigma n) / 60 + ∑ r ∈ n.support, (n r : ℚ) / r

/-- A sum over the support of a tail in `r ≥ 5` is the term at `5` plus the sum over `r ≥ 6`. -/
theorem sum_support_eq {M : Type*} [AddCommMonoid M] (n : ℕ →₀ ℕ)
    (hn : ∀ r ∈ n.support, 5 ≤ r) (f : ℕ → M) (hf : n 5 = 0 → f 5 = 0) :
    ∑ r ∈ n.support, f r = f 5 + ∑ r ∈ n.support.filter (6 ≤ ·), f r := by
  rw [← Finset.sum_filter_add_sum_filter_not n.support (6 ≤ ·), add_comm]
  congr 1
  rw [Finset.sum_eq_single 5]
  · intro b hb hb5
    rw [Finset.mem_filter] at hb
    have := hn b hb.1
    omega
  · intro h5
    apply hf
    by_contra hne
    exact h5 (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hne, by norm_num⟩)

/-- If one index `r ≥ 6` of a tail with (3.1) has `n_r > 0`, then `n_r = 1`, `n₅ ≤ 1`, and `n_s = 0` for the other `s ≥ 6`. -/
theorem tail_of_large (n : ℕ →₀ ℕ) (hw : tailWeight n ≤ 3) {r : ℕ} (hr : 6 ≤ r) (hnr : n r ≠ 0) :
    n r = 1 ∧ n 5 ≤ 1 ∧ ∑ s ∈ n.support.filter (6 ≤ ·), n s = 1 ∧
      ∀ s ∈ n.support.filter (6 ≤ ·), s ≠ r → n s = 0 := by
  have hmem : r ∈ n.support.filter (6 ≤ ·) :=
    Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hnr, hr⟩
  have hsplit := Finset.add_sum_erase (n.support.filter (6 ≤ ·)) n hmem
  unfold tailWeight at hw
  have hpos : 1 ≤ n r := Nat.one_le_iff_ne_zero.2 hnr
  have hrest : ∑ s ∈ (n.support.filter (6 ≤ ·)).erase r, n s = 0 := by omega
  refine ⟨by omega, by omega, by omega, fun s hs hsr => ?_⟩
  exact (Finset.sum_eq_zero_iff.1 hrest) s (Finset.mem_erase.2 ⟨hsr, hs⟩)

/-- **Lemma 3.1** of Bie, Du and Yu: every initial tail index is at most eight. Let `x ∈ {2, 3}`, let `p₃, …, p₆, P₇ ≤ 1`, and let `n` be a tail with support in `r ≥ 5` that satisfies (3.1) and (3.2). Then `n r ≠ 0` gives `r ≤ 8`. -/
theorem tail_index_le_eight {x p₃ p₄ p₅ p₆ P₇ : ℕ} (hx : x = 2 ∨ x = 3) (hp₃ : p₃ ≤ 1)
    (hp₄ : p₄ ≤ 1) (hp₅ : p₅ ≤ 1) (hp₆ : p₆ ≤ 1) (hP₇ : P₇ ≤ 1) (n : ℕ →₀ ℕ)
    (hn : ∀ r ∈ n.support, 5 ≤ r)
    (h31 : (tailWeight n : ℤ) = p₄ + p₅ + p₆ - p₃ - P₇)
    (h32 : 0 < tailVolume x p₃ p₅ p₆ n) :
    ∀ r, n r ≠ 0 → r ≤ 8 := by
  intro r hnr
  by_contra hr
  rw [not_le] at hr
  have hw : tailWeight n ≤ 3 := by omega
  obtain ⟨hr1, h5, hsum, hzero⟩ := tail_of_large n hw (by omega : 6 ≤ r) hnr
  have hmem : r ∈ n.support.filter (6 ≤ ·) :=
    Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hnr, by omega⟩
  -- the sum `σ₅` is `n₅ + 1`
  have hsigma : sigma n = n 5 + 1 := by
    unfold sigma
    rw [sum_support_eq n hn (fun s => n s) id, hsum]
  -- the sum of `n_s / s` is `n₅ / 5 + 1 / r`
  have hfrac : ∑ s ∈ n.support, (n s : ℚ) / s = (n 5 : ℚ) / 5 + 1 / r := by
    rw [sum_support_eq n hn (fun s => (n s : ℚ) / s) (fun h => by simp [h]),
      Finset.sum_eq_single r]
    · rw [hr1]
      norm_num
    · intro s hs hsr
      rw [hzero s hs hsr]
      simp
    · intro h
      exact absurd hmem h
  unfold tailVolume at h32
  rw [hfrac, hsigma] at h32
  have hrq : (9 : ℚ) ≤ r := by exact_mod_cast hr
  have hinv : (1 : ℚ) / r ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) hrq
  have hxq : (x : ℚ) ≤ 3 := by rcases hx with h | h <;> subst h <;> norm_num
  have hp₅q : (p₅ : ℚ) ≤ 1 := by exact_mod_cast hp₅
  have hp₆q : (p₆ : ℚ) ≤ 1 := by exact_mod_cast hp₆
  have hp₃q : (0 : ℚ) ≤ p₃ := Nat.cast_nonneg _
  have h5q : (n 5 : ℚ) ≤ 1 := by exact_mod_cast h5
  have h5q' : (0 : ℚ) ≤ n 5 := Nat.cast_nonneg _
  push_cast at h32
  nlinarith

end Lemma31

section Volume

/-- The multiplicity `n⁰_{1,2} = 5x - 4p₃ + p₄` of the canonical initial basket. -/
def n12 (x p₃ p₄ : ℤ) : ℤ := 5 * x - 4 * p₃ + p₄

/-- The multiplicity `n⁰_{1,3} = 4x + 2p₃ - 3p₄ + p₅`. -/
def n13 (x p₃ p₄ p₅ : ℤ) : ℤ := 4 * x + 2 * p₃ - 3 * p₄ + p₅

/-- The multiplicity `n⁰_{1,4} = x + p₃ + 2p₄ - p₅ - σ₅`. -/
def n14 (x p₃ p₄ p₅ σ : ℤ) : ℤ := x + p₃ + 2 * p₄ - p₅ - σ

/-- The number `ε₅ = 2x - p₃ + 2p₅ - p₆ - σ₅` of the copies of `(1, 2) + (1, 3)` that `B⁽⁵⁾` replaces by `(2, 5)`. -/
def eps5 (x p₃ p₅ p₆ σ : ℤ) : ℤ := 2 * x - p₃ + 2 * p₅ - p₆ - σ

/-- A basket, as a list of entries `(b, r, m)`: `m` copies of the singularity of type `(b, r)`. -/
abbrev Basket := List (ℤ × ℤ × ℤ)

/-- The volume (2.2) of a basket: `V = 6χ - ∑ n_{b,r} b + ∑ n_{b,r} b² / r`. -/
def volume (χ : ℤ) (B : Basket) : ℚ :=
  6 * χ - (B.map fun e => (e.2.2 : ℚ) * e.1).sum + (B.map fun e => (e.2.2 : ℚ) * e.1 ^ 2 / e.2.1).sum

/-- The basket `B⁽⁵⁾` for the tail `(n₅, n₆, n₇, n₈)`. -/
def basketFive (x p₃ p₄ p₅ p₆ n₅ n₆ n₇ n₈ : ℤ) : Basket :=
  [(1, 2, n12 x p₃ p₄ - eps5 x p₃ p₅ p₆ (n₅ + n₆ + n₇ + n₈)),
    (1, 3, n13 x p₃ p₄ p₅ - eps5 x p₃ p₅ p₆ (n₅ + n₆ + n₇ + n₈)),
    (1, 4, n14 x p₃ p₄ p₅ (n₅ + n₆ + n₇ + n₈)),
    (2, 5, eps5 x p₃ p₅ p₆ (n₅ + n₆ + n₇ + n₈)),
    (1, 5, n₅), (1, 6, n₆), (1, 7, n₇), (1, 8, n₈)]

/-- The formula (3.2) is the formula (2.2) for the basket `B⁽⁵⁾`. -/
theorem volume_basketFive (x p₃ p₄ p₅ p₆ n₅ n₆ n₇ n₈ : ℤ) :
    volume x (basketFive x p₃ p₄ p₅ p₆ n₅ n₆ n₇ n₈) =
      ((x : ℚ) - 3 * p₃ + p₅ + 2 * p₆ - 13 * (n₅ + n₆ + n₇ + n₈)) / 60 +
        (n₅ : ℚ) / 5 + (n₆ : ℚ) / 6 + (n₇ : ℚ) / 7 + (n₈ : ℚ) / 8 := by
  simp only [volume, basketFive, n12, n13, n14, eps5, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  push_cast
  ring

end Volume

section Count

/-- The data `(p₃, p₄, p₅, p₆, P₇, n₅, n₆, n₇, n₈)` of an initial basket. -/
abbrev Data := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

/-- The conditions of the paper on the data of an initial basket for `x = χ(𝒪_Y)`: the plurigenera are `0` or `1`, the multiplicities are nonnegative, (3.1) holds, `V(B⁽⁵⁾) ≥ 1/1680` by (2.2), `P₃ > 0 → P₆ > 0`, and `P₃ P₄ > 0 → P₇ > 0`. -/
def IsInitial (x : ℤ) : Data → Prop
  | (p₃, p₄, p₅, p₆, P₇, n₅, n₆, n₇, n₈) =>
    (0 ≤ p₃ ∧ p₃ ≤ 1) ∧ (0 ≤ p₄ ∧ p₄ ≤ 1) ∧ (0 ≤ p₅ ∧ p₅ ≤ 1) ∧ (0 ≤ p₆ ∧ p₆ ≤ 1) ∧
      (0 ≤ P₇ ∧ P₇ ≤ 1) ∧
      (∀ e ∈ basketFive x p₃ p₄ p₅ p₆ n₅ n₆ n₇ n₈, 0 ≤ e.2.2) ∧
      n₅ + 2 * (n₆ + n₇ + n₈) = p₄ + p₅ + p₆ - p₃ - P₇ ∧
      (1 / 1680 : ℚ) ≤ volume x (basketFive x p₃ p₄ p₅ p₆ n₅ n₆ n₇ n₈) ∧
      (0 < p₃ → 0 < p₆) ∧ (0 < p₃ * p₄ → 0 < P₇)

/-- The same conditions in integer arithmetic, with `1680 V(B⁽⁵⁾)` in place of `V(B⁽⁵⁾)`. -/
def initialTest (x : ℤ) : Data → Bool
  | (p₃, p₄, p₅, p₆, P₇, n₅, n₆, n₇, n₈) =>
    decide (0 ≤ n₅ ∧ 0 ≤ n₆ ∧ 0 ≤ n₇ ∧ 0 ≤ n₈ ∧
      0 ≤ n12 x p₃ p₄ - eps5 x p₃ p₅ p₆ (n₅ + n₆ + n₇ + n₈) ∧
      0 ≤ n13 x p₃ p₄ p₅ - eps5 x p₃ p₅ p₆ (n₅ + n₆ + n₇ + n₈) ∧
      0 ≤ n14 x p₃ p₄ p₅ (n₅ + n₆ + n₇ + n₈) ∧ 0 ≤ eps5 x p₃ p₅ p₆ (n₅ + n₆ + n₇ + n₈) ∧
      n₅ + 2 * (n₆ + n₇ + n₈) = p₄ + p₅ + p₆ - p₃ - P₇ ∧
      1 ≤ 28 * (x - 3 * p₃ + p₅ + 2 * p₆ - 13 * (n₅ + n₆ + n₇ + n₈)) +
        336 * n₅ + 280 * n₆ + 240 * n₇ + 210 * n₈ ∧
      (0 < p₃ → 0 < p₆) ∧ (0 < p₃ * p₄ → 0 < P₇))

/-- The box of the data: `p₃, …, P₇ ∈ {0, 1}`, `0 ≤ n₅ ≤ 3` and `0 ≤ n₆, n₇, n₈ ≤ 1`. By Lemma 3.1 and (3.1), it contains the data of each initial basket. -/
def box : Finset Data :=
  Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 3 ×ˢ Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1

/-- The finite set of the initial baskets for `x`. -/
def initialBaskets (x : ℤ) : Finset Data :=
  box.filter fun d => initialTest x d = true

/-- The condition `V(B⁽⁵⁾) ≥ 1/1680` in integer arithmetic. -/
theorem one_div_le_volume_iff (x p₃ p₄ p₅ p₆ n₅ n₆ n₇ n₈ : ℤ) :
    (1 / 1680 : ℚ) ≤ volume x (basketFive x p₃ p₄ p₅ p₆ n₅ n₆ n₇ n₈) ↔
      1 ≤ 28 * (x - 3 * p₃ + p₅ + 2 * p₆ - 13 * (n₅ + n₆ + n₇ + n₈)) +
        336 * n₅ + 280 * n₆ + 240 * n₇ + 210 * n₈ := by
  rw [volume_basketFive, ← Int.cast_le (R := ℚ)]
  push_cast
  constructor <;> intro h <;> linarith

/-- The finite set `initialBaskets x` is the set of the data that satisfy the conditions of the paper. -/
theorem mem_initialBaskets (x : ℤ) (d : Data) : d ∈ initialBaskets x ↔ IsInitial x d := by
  obtain ⟨p₃, p₄, p₅, p₆, P₇, n₅, n₆, n₇, n₈⟩ := d
  simp only [initialBaskets, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    initialTest, decide_eq_true_eq, IsInitial, one_div_le_volume_iff]
  simp only [basketFive, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨⟨h₃, h₄, h₅, h₆, h₇, -, -, -, -⟩, hn₅, hn₆, hn₇, hn₈, m₂, m₃, m₄, e, h31, hv, i₁, i₂⟩
    exact ⟨h₃, h₄, h₅, h₆, h₇, ⟨m₂, m₃, m₄, e, hn₅, hn₆, hn₇, hn₈⟩, h31, hv, i₁, i₂⟩
  · rintro ⟨h₃, h₄, h₅, h₆, h₇, ⟨m₂, m₃, m₄, e, hn₅, hn₆, hn₇, hn₈⟩, h31, hv, i₁, i₂⟩
    refine ⟨⟨h₃, h₄, h₅, h₆, h₇, ⟨hn₅, ?_⟩, ⟨hn₆, ?_⟩, ⟨hn₇, ?_⟩, ⟨hn₈, ?_⟩⟩,
      hn₅, hn₆, hn₇, hn₈, m₂, m₃, m₄, e, h31, hv, i₁, i₂⟩ <;> omega

/-- There are 25 initial baskets for `x = χ(𝒪_Y) = 2`. -/
theorem card_initialBaskets_two : (initialBaskets 2).card = 25 := by
  decide

/-- There are 31 initial baskets for `x = χ(𝒪_Y) = 3`. -/
theorem card_initialBaskets_three : (initialBaskets 3).card = 31 := by
  decide

end Count

end MinimalModel.BieDuYu
