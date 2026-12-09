/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.NefThreshold
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# The rationality lemma on a surface

Let `X` be a smooth projective surface over an algebraically closed field `k`, let `H` be an ample divisor, and suppose that the canonical divisor `K` is not nef. This file proves that the nef threshold `t` of `H` and `K` is a rational number (`MinimalModel.Surface.nefThreshold_eq_div`). This is the rationality lemma of the proof of the minimal model program for surfaces, as in Kollár and Mori, Theorem 1.24, or Hartshorne V.1. It does not bound the denominator, as the rationality theorem S07 does.

Suppose that `t` is irrational, and let `L = H + t K`.

* `L` meets each curve positively, since `L · C = 0` would make `t = -(H · C) / (K · C)` rational.
* So `L² = 0`, by `MinimalModel.Surface.exists_dot_eq_zero_of_inter_self_pos`. Also `H · L > 0`, since `H · L = 0` would make `t = -H² / (H · K)` rational. Then `K · L < 0`.
* For large integers `q` and `p` with `0 < p - q t < 1 / 3`, which exist since `t` is irrational (`MinimalModel.exists_int_sub_mul_mem_Ioo`), the divisor `D = q H + p K` has `H · (K - D) < 0` and `χ + D · (D - K) / 2 > 0`. By Riemann-Roch, `D` is linearly equivalent to an effective divisor, which contradicts `MinimalModel.false_of_forall_dot_pos`.

This is the second part of step E2 of milestone S5.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

namespace MinimalModel

/-- Let `ξ` be an irrational real number. For each natural number `N`, there are integers `q ≥ N` and `p` with `0 < p - q ξ < 1 / 3`. By Dirichlet's theorem, `ε = k ξ - j` is small and nonzero for some integers `k > 0` and `j`. If `ε < 0`, take `q = (N + 1) k` and `p = (N + 1) j`. If `ε > 0`, take `m = ⌊1 / ε⌋`, `q = m k` and `p = m j + 1`. -/
theorem exists_int_sub_mul_mem_Ioo {ξ : ℝ} (hξ : Irrational ξ) (N : ℕ) :
    ∃ q p : ℤ, (N : ℝ) ≤ q ∧ 0 < p - q * ξ ∧ p - q * ξ < 1 / 3 := by
  obtain ⟨j, k, hk, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le ξ (n := 3 * N + 3) (by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨ε, hε⟩ : ∃ ε, (k : ℝ) * ξ - j = ε := ⟨_, rfl⟩
  rw [hε] at hjk
  have hεN : |ε| * (3 * N + 4) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hjk
    push_cast at hjk
    linarith
  have hε0 : ε ≠ 0 := by
    intro h0
    refine hξ.ne_rational j k ?_
    rw [eq_div_iff (by linarith : (0 : ℝ) < k).ne']
    linarith
  rcases lt_or_gt_of_ne hε0 with hneg | hpos
  · -- If `ε < 0`, then `p - q ξ = -(N + 1) ε`.
    rw [abs_of_neg hneg] at hεN
    refine ⟨(N + 1) * k, (N + 1) * j, ?_, ?_, ?_⟩
    · push_cast
      have := mul_le_mul_of_nonneg_left hk1 (by linarith : (0 : ℝ) ≤ N + 1)
      linarith
    · push_cast
      have h : ((N : ℝ) + 1) * j - (N + 1) * k * ξ = -(N + 1) * ε := by
        rw [← hε]
        ring
      have := mul_pos_of_neg_of_neg (by linarith : -((N : ℝ) + 1) < 0) hneg
      linarith
    · push_cast
      have h : ((N : ℝ) + 1) * j - (N + 1) * k * ξ = -(N + 1) * ε := by
        rw [← hε]
        ring
      linarith
  · -- If `ε > 0`, then `p - q ξ = 1 - m ε` with `m = ⌊1 / ε⌋`.
    rw [abs_of_pos hpos] at hεN
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ⌊1 / ε⌋₊ = m := ⟨_, rfl⟩
    have hm1 : (m : ℝ) * ε ≤ 1 := by
      have h := Nat.floor_le (div_pos one_pos hpos).le
      rw [hm, le_div_iff₀ hpos] at h
      exact h
    have hm2 : 1 < ((m : ℝ) + 1) * ε := by
      have h := Nat.lt_floor_add_one (1 / ε)
      rw [hm, div_lt_iff₀ hpos] at h
      exact h
    have hmN : (N : ℝ) ≤ m := by
      by_contra hlt
      have h := mul_le_mul_of_nonneg_right (by linarith : (m : ℝ) + 1 ≤ 3 * N + 4) hpos.le
      linarith
    have hm0 : (0 : ℝ) < m := by
      by_contra hle
      have h : (m : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg m)
      rw [h, zero_add, one_mul] at hm2
      have := mul_nonneg hN hpos.le
      linarith
    have hne : (m : ℝ) * ε ≠ 1 := by
      intro h1
      refine hξ.ne_rational (1 + m * j) (m * k) ?_
      push_cast
      rw [eq_div_iff (mul_pos hm0 (by linarith : (0 : ℝ) < k)).ne']
      rw [← hε] at h1
      linear_combination h1
    have h : ((m : ℝ) * j + 1) - m * k * ξ = 1 - m * ε := by
      rw [← hε]
      ring
    refine ⟨m * k, m * j + 1, ?_, ?_, ?_⟩
    · push_cast
      have := mul_le_mul_of_nonneg_left hk1 hm0.le
      linarith
    · push_cast
      linarith [lt_of_le_of_ne hm1 hne]
    · push_cast
      have := mul_nonneg hN hpos.le
      linarith

namespace Surface

variable {k : Type u} [Field k]

/-- The rationality lemma: let `H` be an ample divisor on a smooth projective surface whose canonical divisor `K` is not nef. Then the nef threshold of `H` and `K` is a fraction `u / v` of natural numbers. Suppose not, and let `L = H + t K`. Then `L` meets each curve positively and `L² = 0`. For large integers `q` and `p` with `0 < p - q t < 1 / 3`, Riemann-Roch gives a section of `q H + p K`, which contradicts `MinimalModel.false_of_forall_dot_pos`. From the named hypotheses H1, H2, H3 and H6. -/
theorem nefThreshold_eq_div [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k) (h6 : IntersectionNumberBasics k)
    (A : PairModel k) (hA : A.IsSmoothSurface) {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str)
    (hKn : ¬ IsNef A.I A.P.K.K.toReal) :
    ∃ u v : ℕ, 0 < v ∧ nefThreshold A.I H.toReal A.P.K.K.toReal = u / v := by
  have hS := hA.1
  have hd := hA.2.1
  have hX := A.projective
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hS
  have hsingle : ∀ P : PrimeDivisor A.X, IsCartier (Finsupp.single P (1 : ℤ)) := fun P => hcart _
  have hsymm := (h3 A hA).1
  have hR := isRCartier_of_forall_isCartier_single hsingle
  have hHn : IsNef A.I H.toReal := fun C => (hH.dot_pos h6 hX hS hd hcart A.I C).le
  have hLn := isNef_nefThreshold A.I (hR _) (hR _) hHn hKn
  have ht0 := nefThreshold_nonneg A.I (hR _) (hR _) hHn hKn
  by_cases hirr : Irrational (nefThreshold A.I H.toReal A.P.K.K.toReal)
  swap
  · -- A nonnegative rational number is a fraction of natural numbers.
    simp only [Irrational, not_not, Set.mem_range] at hirr
    obtain ⟨q, hq⟩ := hirr
    rw [← hq] at ht0 ⊢
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast ht0
    refine ⟨q.num.toNat, q.den, q.pos, ?_⟩
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq0)).symm
  exfalso
  have hKH : inter A.I A.P.K.K.toReal H.toReal = inter A.I H.toReal A.P.K.K.toReal :=
    inter_comm_of_single A.I hsingle hsymm _ _
  obtain ⟨C₀, -⟩ : ∃ C, A.I.dot A.P.K.K.toReal C < 0 := by
    simpa only [IsNef, not_forall, not_le] using hKn
  have haP := inter_self_pos_of_isRelAmple A.I h6 hX hS hd hcart hsymm hH C₀
  have hab0 := inter_nonneg_of_isRelAmple A.I h6 hX hS hd hcart hsymm hH hLn
  rw [inter_add_left A.I (hR _) (hR _), inter_smul_left A.I _ (hR _), hKH] at hab0
  have hfn := inter_self_nefThreshold_nonneg h1 h2 h3 h6 A hA hH hKn
  have hez := fun hf => exists_dot_eq_zero_of_inter_self_pos h1 h2 h3 h6 A hA hH hKn hf
  obtain ⟨χ, hRR1, -⟩ := h2 A hA
  obtain ⟨za, hza⟩ := exists_inter_eq_intCast A.I (hcart H) H
  obtain ⟨zb, hzb⟩ := exists_inter_eq_intCast A.I (hcart H) A.P.K.K
  obtain ⟨t, ht⟩ : ∃ t, nefThreshold A.I H.toReal A.P.K.K.toReal = t := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, inter A.I H.toReal H.toReal = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, inter A.I H.toReal A.P.K.K.toReal = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, inter A.I A.P.K.K.toReal A.P.K.K.toReal = c := ⟨_, rfl⟩
  rw [ht] at hLn ht0 hab0 hirr
  rw [ha, hb] at hab0
  rw [ha] at haP hza
  rw [hb] at hzb
  simp only [ht, ha, hb, hc] at hfn hez
  -- Step 1: `L` meets each curve positively.
  have hpos : ∀ C, 0 < A.I.dot (H.toReal + t • A.P.K.K.toReal) C := by
    intro C
    refine lt_of_le_of_ne (hLn C) fun h0 => ?_
    rw [A.I.dot_add_smul (hR _) (hR _)] at h0
    obtain ⟨dH, hdH⟩ := A.I.exists_dot_eq_intCast (hcart H) C
    obtain ⟨dK, hdK⟩ := A.I.exists_dot_eq_intCast (hcart A.P.K.K) C
    have hHC := hH.dot_pos h6 hX hS hd hcart A.I C
    rw [hdH, hdK] at h0
    rw [hdH] at hHC
    have hdK0 : (dK : ℝ) ≠ 0 := by
      intro h
      rw [h, mul_zero, add_zero] at h0
      linarith
    refine hirr.ne_rational (-dH) dK ?_
    push_cast
    rw [eq_div_iff hdK0]
    linarith
  -- Step 2: `L² = 0`.
  have hf0 : a + 2 * t * b + t ^ 2 * c = 0 := by
    rcases hfn.eq_or_lt with h | h
    · exact h.symm
    · obtain ⟨C, hC⟩ := hez h
      exact absurd hC (hpos C).ne'
  -- Step 3: `H · L > 0` and `K · L < 0`.
  have hab : 0 < a + t * b := by
    refine lt_of_le_of_ne hab0 fun h0 => ?_
    have hb0 : b ≠ 0 := by
      intro h
      rw [h, mul_zero, add_zero] at h0
      exact haP.ne h0
    rw [hzb] at hb0
    refine hirr.ne_rational (-za) zb ?_
    push_cast
    rw [eq_div_iff hb0, ← hza, ← hzb]
    linarith
  have htpos : 0 < t := by
    refine lt_of_le_of_ne ht0 fun h0 => ?_
    refine hirr.ne_rational 0 1 ?_
    rw [← h0]
    norm_num
  have hbc : b + t * c < 0 := by
    by_contra hle
    have := mul_nonneg ht0 (not_lt.mp hle)
    linarith
  -- Step 4: integers `q` and `p` with `q` large and `0 < p - q t < 1 / 3`.
  obtain ⟨N, hN⟩ :=
    exists_nat_gt (max (|b| / (a + t * b)) ((3 * |c| + 6 * |(χ : ℝ)|) / -(b + t * c)))
  obtain ⟨q, p, hqN, hδ0, hδ1⟩ := exists_int_sub_mul_mem_Ioo hirr N
  obtain ⟨δ, hδ⟩ : ∃ δ, (p : ℝ) - q * t = δ := ⟨_, rfl⟩
  rw [hδ] at hδ0 hδ1
  have hp : (p : ℝ) = q * t + δ := by linarith
  have hq1 : |b| < q * (a + t * b) := by
    have h := (le_max_left _ _).trans_lt hN
    rw [div_lt_iff₀ hab] at h
    have := mul_le_mul_of_nonneg_right hqN hab.le
    linarith
  have hq2 : 3 * |c| + 6 * |(χ : ℝ)| < q * -(b + t * c) := by
    have h := (le_max_right _ _).trans_lt hN
    rw [div_lt_iff₀ (by linarith)] at h
    have := mul_le_mul_of_nonneg_right hqN (by linarith : 0 ≤ -(b + t * c))
    linarith
  have hq0 : (0 : ℝ) < q := by
    by_contra hle
    have := mul_nonpos_iff.mpr (Or.inr ⟨not_lt.mp hle, hab.le⟩)
    linarith [abs_nonneg b]
  -- Step 5: `D = q H + p K` has a section, by Riemann-Roch.
  obtain ⟨D, hD⟩ : ∃ D : Divisor ℤ A.X, q • H + p • A.P.K.K = D := ⟨_, rfl⟩
  have hDr : D.toReal = (q : ℝ) • H.toReal + (p : ℝ) • A.P.K.K.toReal := by
    rw [← hD, Divisor.toReal_add, Divisor.toReal_zsmul, Divisor.toReal_zsmul]
  have hKD : h0 (A.P.K.K - D) = 0 := by
    refine h0_eq_zero_of_inter_neg A.I h6 hX hS hd hsingle hsymm hHn ?_
    rw [Divisor.toReal_sub, inter_sub_right, hDr, inter_add_right, inter_smul_right,
      inter_smul_right, ha, hb, hp]
    have := mul_le_mul_of_nonneg_right (le_abs_self b) (by linarith : 0 ≤ 1 - δ)
    have := mul_nonneg (abs_nonneg b) hδ0.le
    linarith
  have hexp : inter A.I D.toReal (D - A.P.K.K).toReal =
      q * (2 * δ - 1) * (b + t * c) + c * (δ ^ 2 - δ) := by
    have hsub : (q : ℝ) • H.toReal + (p : ℝ) • A.P.K.K.toReal - A.P.K.K.toReal =
        (q : ℝ) • H.toReal + ((p : ℝ) - 1) • A.P.K.K.toReal := by
      rw [sub_smul, one_smul]
      abel
    rw [Divisor.toReal_sub, hDr, hsub, inter_smul_add_smul A.I hR hKH, ha, hb, hc, hp]
    linear_combination (q : ℝ) ^ 2 * hf0
  have hRR := hRR1 D
  rw [hexp, hKD, Nat.cast_zero, add_zero] at hRR
  have hw0 : 0 ≤ δ - δ ^ 2 := by
    have := mul_nonneg hδ0.le (by linarith : 0 ≤ 1 - δ)
    linarith
  have hc1 := mul_le_mul_of_nonneg_right (le_abs_self c) hw0
  have hc2 : |c| * (δ - δ ^ 2) ≤ |c| :=
    mul_le_of_le_one_right (abs_nonneg c) (by linarith [sq_nonneg δ])
  have hq3 := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) / 3 ≤ 1 - 2 * δ)
    (mul_nonneg hq0.le (by linarith : 0 ≤ -(b + t * c)))
  have hχ := neg_abs_le (χ : ℝ)
  have hD0 : 0 < h0 D := by
    have h : (0 : ℝ) < h0 D := by linarith
    exact_mod_cast h
  obtain ⟨E, hE, hprin⟩ := exists_nonneg_isPrincipal_sub_of_h0_pos hD0
  -- Step 6: `E` contradicts `MinimalModel.false_of_forall_dot_pos`.
  refine false_of_forall_dot_pos h6 hX hS hd hcart A.I (hR _) (hR _) hHn hKn
    (by rw [ht]; exact hpos) hE (q := q) (p := p) hq0 (by rw [ht]; linarith) fun C => ?_
  rw [A.I.dot_eq_of_isPrincipal_sub h6 hX hS hd (hcart _) hprin C, hDr,
    A.I.dot_add _ _ (hR _) (hR _), A.I.dot_smul _ _ (hR _), A.I.dot_smul _ _ (hR _)]

/-- The rationality lemma for `K + Δ`: on a smooth projective surface the boundary is `0`, so `K + Δ = K`, and the nef threshold of an ample divisor `H` and `K + Δ` is a fraction `u / v` of natural numbers when `K + Δ` is not nef. From the named hypotheses H1, H2, H3 and H6. -/
theorem nefThreshold_KΔ_eq_div [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k) (h6 : IntersectionNumberBasics k)
    (A : PairModel k) (hA : A.IsSmoothSurface) {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str)
    (hKn : ¬ IsNef A.I A.P.KΔ) :
    ∃ u v : ℕ, 0 < v ∧ nefThreshold A.I H.toReal A.P.KΔ = u / v := by
  have hK : A.P.KΔ = A.P.K.K.toReal := by rw [Pair.KΔ, hA.2.2, add_zero]
  rw [hK] at hKn ⊢
  exact nefThreshold_eq_div h1 h2 h3 h6 A hA hH hKn

end Surface

end MinimalModel
