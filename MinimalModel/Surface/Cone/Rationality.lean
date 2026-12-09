/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.Cone.Base
import MinimalModel.Surface.Rationality

/-!
# The rationality lemma for a divisor that is ample in the sense of Kleiman

This file is step R5 of the plan `docs/reductions/S11-surface-cone.md`. Lane E's rationality lemma
`MinimalModel.Surface.nefThreshold_eq_div` takes an integral divisor with `IsRelAmple`. The proof
of the cone theorem needs it for an integral divisor `M` that is positive on each nonzero class of
`NE(X)`, which is ample by Kleiman's criterion but need not carry `IsRelAmple`. The proof is the
same, with numerical facts in place of ampleness:

* a nef `ℝ`-divisor has its class in `NE(X)` (`ConeSurface.divClass_mem_of_isNef`), so `M² > 0`
  and `M · L ≥ 0` for each nef `L`;
* a nef divisor `L` with `L² > 0` that is positive on each curve is positive on each nonzero class
  of `NE(X)` (`ConeSurface.pos_of_inter_self_pos`): a class orthogonal to `L` has a negative
  square, and the decomposition lemma splits off a curve that `L` meets positively;
* so if the nef threshold `t` of `M` and `K` is irrational, then `L = M + t K` has `L² = 0`,
  since otherwise `L + s K` is nef for a small `s > 0`. The rest is lane E's argument.

The result is `ConeSurface.nefThreshold_eq_div`.
-/

universe u

open AlgebraicGeometry Order Filter Topology

namespace MinimalModel

namespace Surface

variable {k : Type u} [Field k]

namespace ConeSurface

variable {A : PairModel k} {H : Divisor ℤ A.X} (S : ConeSurface A H)
include S

/-- The class of a nef `ℝ`-divisor `D` lies in `NE(X)`: it is the limit of the classes of
`D + H / (n + 1)`, which have a positive square and a positive `H`-degree. -/
theorem divClass_mem_of_isNef {D : Divisor ℝ A.X} (hD : IsNef A.I D) :
    divClass A.I D ∈ A.I.coneOfCurves := by
  by_cases hne : Nonempty (Curve A.X)
  swap
  · have h0 : divClass A.I D = 0 := (S.divClass_eq_zero_iff D).mpr fun C => (hne ⟨C⟩).elim
    rw [h0]
    exact A.I.coneOfCurves.zero_mem
  have hHH := S.inter_self_pos hne
  have hH := S.divClass_mem_of_inter_self_pos hHH hHH
  have hDH : 0 ≤ inter A.I D H.toReal := by
    have h := S.apply_nonneg_of_isNef hD hH
    rwa [divClass_apply, S.rc_coe] at h
  have hHD : 0 ≤ inter A.I H.toReal D := by rwa [S.symm] at hDH
  have hDD := S.inter_self_nonneg_of_isNef hD
  have hlim : Tendsto (fun n : ℕ => divClass A.I ((1 : ℝ) • D + (1 / ((n : ℝ) + 1)) • H.toReal))
      atTop (𝓝 (divClass A.I D)) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h := (h0.smul_const (divClass A.I H.toReal)).const_add (divClass A.I D)
    rw [zero_smul, add_zero] at h
    refine h.congr fun n => ?_
    rw [map_add, map_smul, map_smul, one_smul]
  refine S.isClosed_coneOfCurves.mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  have hc : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  refine S.divClass_mem_of_inter_self_pos ?_ ?_
  · rw [S.inter_smul_add_smul_right]
    nlinarith [mul_pos hc hHH]
  · rw [S.inter_smul_add_smul']
    nlinarith [mul_pos (mul_pos hc hc) hHH, mul_nonneg hc.le hDH]

/-- A nef `ℝ`-divisor `L` with `L² > 0` that meets each curve positively is positive on each
nonzero class `z` of `NE(X)`. If `L · z = 0`, then `z² < 0` by the Hodge index theorem, so `z`
meets some curve `C` negatively, and the decomposition lemma writes `z = b [C] + z'` with `b > 0`,
so `L · z ≥ b L · C > 0`. -/
theorem pos_of_inter_self_pos {L : Divisor ℝ A.X} (hLL : 0 < inter A.I L L)
    (hL : ∀ C, 0 < A.I.dot L C) {z : CurveSpace A.X} (hz : z ∈ A.I.coneOfCurves) (h0 : z ≠ 0) :
    0 < z (S.rc L) := by
  have hLn : IsNef A.I L := fun C => (hL C).le
  refine lt_of_le_of_ne (S.apply_nonneg_of_isNef hLn hz) fun hzL => ?_
  obtain ⟨Z, rfl⟩ := exists_divClass_eq A.I S.dim_eq (A.I.mem_N₁_of_mem_coneOfCurves hz)
  rw [divClass_apply, S.rc_coe] at hzL
  have hZ : ∃ C, A.I.dot Z C ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h0 ((S.divClass_eq_zero_iff Z).mpr hall)
  have hZZ := S.inter_self_neg hLL hzL.symm hZ
  obtain ⟨C, hC⟩ : ∃ C, A.I.dot Z C < 0 := by
    by_contra hall
    push Not at hall
    exact absurd (S.inter_self_nonneg_of_isNef hall) (not_le.mpr hZZ)
  have hzC : divClass A.I Z (S.rc (S.toDiv C)) < 0 := by
    rwa [divClass_apply, S.rc_coe, S.inter_toDiv_left]
  obtain ⟨b, hb, z', hz', -, hdec⟩ := S.exists_eq_smul_curveClass_add hz hzC
  have hval := congrFun hdec (S.rc L)
  rw [Pi.add_apply, Pi.smul_apply, S.curveClass_rc, smul_eq_mul, divClass_apply, S.rc_coe,
    ← hzL] at hval
  have h1 := S.apply_nonneg_of_isNef hLn hz'
  nlinarith [mul_pos hb (hL C)]

/-- The rationality lemma for an integral divisor `M` that is positive on each nonzero class of
`NE(X)`, when the canonical divisor `K` is not nef: the nef threshold of `M` and `K` is a fraction
`u / v` of natural numbers. The proof follows `MinimalModel.Surface.nefThreshold_eq_div`, with
`ConeSurface.pos_of_inter_self_pos` and `ConeSurface.exists_isNef_add_smul` for `L² = 0`. From the
named hypothesis H6 for the effective divisors. -/
theorem nefThreshold_eq_div [IsAlgClosed k] (h6 : IntersectionNumberBasics k)
    (hA : A.IsSmoothSurface) {M : Divisor ℤ A.X}
    (hM : ∀ z ∈ A.I.coneOfCurves, z ≠ 0 → 0 < z (S.rc M.toReal))
    (hKn : ¬ IsNef A.I A.P.K.K.toReal) :
    ∃ u v : ℕ, 0 < v ∧ nefThreshold A.I M.toReal A.P.K.K.toReal = u / v := by
  have hR := S.rCartier
  have hMC : ∀ C, 0 < A.I.dot M.toReal C := fun C => by
    have h := hM _ (S.curveClass_mem C) (S.curveClass_ne_zero C)
    rwa [S.curveClass_rc] at h
  have hMn : IsNef A.I M.toReal := fun C => (hMC C).le
  have hLn := isNef_nefThreshold A.I (hR _) (hR _) hMn hKn
  have ht0 := nefThreshold_nonneg A.I (hR _) (hR _) hMn hKn
  by_cases hirr : Irrational (nefThreshold A.I M.toReal A.P.K.K.toReal)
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
  have hKM : inter A.I A.P.K.K.toReal M.toReal = inter A.I M.toReal A.P.K.K.toReal :=
    S.symm _ _
  obtain ⟨C₀, -⟩ : ∃ C, A.I.dot A.P.K.K.toReal C < 0 := by
    simpa only [IsNef, not_forall, not_le] using hKn
  have hMcl := S.divClass_mem_of_isNef hMn
  have hMne : divClass A.I M.toReal ≠ 0 := fun h =>
    (hMC C₀).ne' ((S.divClass_eq_zero_iff _).mp h C₀)
  have haP : 0 < inter A.I M.toReal M.toReal := by
    have h := hM _ hMcl hMne
    rwa [divClass_apply, S.rc_coe] at h
  have hab0 := S.apply_nonneg_of_isNef hLn hMcl
  rw [divClass_apply, S.rc_coe, S.inter_add_left', S.inter_smul_left', hKM] at hab0
  have hfn := S.inter_self_nonneg_of_isNef hLn
  have hL1 : M.toReal + nefThreshold A.I M.toReal A.P.K.K.toReal • A.P.K.K.toReal =
      (1 : ℝ) • M.toReal + nefThreshold A.I M.toReal A.P.K.K.toReal • A.P.K.K.toReal := by
    rw [one_smul]
  rw [hL1, S.inter_smul_add_smul'] at hfn
  obtain ⟨χ, hRR1⟩ := S.riemannRoch
  obtain ⟨za, hza⟩ := exists_inter_eq_intCast A.I (S.cartier M) M
  obtain ⟨zb, hzb⟩ := exists_inter_eq_intCast A.I (S.cartier M) A.P.K.K
  obtain ⟨t, ht⟩ : ∃ t, nefThreshold A.I M.toReal A.P.K.K.toReal = t := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, inter A.I M.toReal M.toReal = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, inter A.I M.toReal A.P.K.K.toReal = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, inter A.I A.P.K.K.toReal A.P.K.K.toReal = c := ⟨_, rfl⟩
  have hLL : inter A.I (M.toReal + t • A.P.K.K.toReal) (M.toReal + t • A.P.K.K.toReal) =
      a + 2 * t * b + t ^ 2 * c := by
    rw [← ht, hL1, S.inter_smul_add_smul', ht, ha, hb, hc]
    ring
  rw [ht] at hLn ht0 hab0 hirr hfn
  rw [ha, hb] at hab0
  rw [ha] at haP hza
  rw [hb] at hzb
  rw [ha, hb, hc] at hfn
  -- Step 1: `L` meets each curve positively.
  have hpos : ∀ C, 0 < A.I.dot (M.toReal + t • A.P.K.K.toReal) C := by
    intro C
    refine lt_of_le_of_ne (hLn C) fun h0 => ?_
    rw [A.I.dot_add_smul (hR _) (hR _)] at h0
    obtain ⟨dH, hdH⟩ := A.I.exists_dot_eq_intCast (S.cartier M) C
    obtain ⟨dK, hdK⟩ := A.I.exists_dot_eq_intCast (S.cartier A.P.K.K) C
    have hHC := hMC C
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
  -- Step 2: `L² = 0`, since otherwise `L + s K` is nef for some `s > 0`.
  have hf0 : a + 2 * t * b + t ^ 2 * c = 0 := by
    refine le_antisymm (not_lt.mp fun hlt => ?_) (by nlinarith [hfn])
    rw [← hLL] at hlt
    obtain ⟨s, hs, hsn⟩ := S.exists_isNef_add_smul
      (fun z hz h0 => S.pos_of_inter_self_pos hlt hpos hz h0) A.P.K.K.toReal
    rw [add_assoc, ← add_smul] at hsn
    have hle := le_nefThreshold A.I (hR _) (hR _) hKn (by linarith) hsn
    rw [ht] at hle
    linarith
  -- Step 3: `M · L > 0` and `K · L < 0`.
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
  have hbc : b + t * c < 0 := by
    by_contra hle
    have := mul_nonneg ht0 (not_lt.mp hle)
    nlinarith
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
  -- Step 5: `D = q M + p K` has a section, by Riemann-Roch.
  obtain ⟨D, hD⟩ : ∃ D : Divisor ℤ A.X, q • M + p • A.P.K.K = D := ⟨_, rfl⟩
  have hDr : D.toReal = (q : ℝ) • M.toReal + (p : ℝ) • A.P.K.K.toReal := by
    rw [← hD, Divisor.toReal_add, Divisor.toReal_zsmul, Divisor.toReal_zsmul]
  have hKD : h0 (A.P.K.K - D) = 0 := by
    refine S.vanish M.toReal _ hMn ?_
    rw [Divisor.toReal_sub, inter_sub_right, hDr, inter_add_right, inter_smul_right,
      inter_smul_right, ha, hb, hp]
    have := mul_le_mul_of_nonneg_right (le_abs_self b) (by linarith : 0 ≤ 1 - δ)
    have := mul_nonneg (abs_nonneg b) hδ0.le
    nlinarith
  have hexp : inter A.I D.toReal (D - A.P.K.K).toReal =
      q * (2 * δ - 1) * (b + t * c) + c * (δ ^ 2 - δ) := by
    have hsub : (q : ℝ) • M.toReal + (p : ℝ) • A.P.K.K.toReal - A.P.K.K.toReal =
        (q : ℝ) • M.toReal + ((p : ℝ) - 1) • A.P.K.K.toReal := by
      rw [sub_smul, one_smul]
      abel
    rw [Divisor.toReal_sub, hDr, hsub, S.inter_smul_add_smul', ha, hb, hc, hp]
    linear_combination (q : ℝ) ^ 2 * hf0
  have hRR := hRR1 D
  rw [hexp, hKD, Nat.cast_zero, add_zero] at hRR
  have hw0 : 0 ≤ δ - δ ^ 2 := by
    have := mul_nonneg hδ0.le (by linarith : 0 ≤ 1 - δ)
    nlinarith
  have hc1 := mul_le_mul_of_nonneg_right (le_abs_self c) hw0
  have hc2 : |c| * (δ - δ ^ 2) ≤ |c| :=
    mul_le_of_le_one_right (abs_nonneg c) (by nlinarith [sq_nonneg δ])
  have hq3 := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) / 3 ≤ 1 - 2 * δ)
    (mul_nonneg hq0.le (by linarith : 0 ≤ -(b + t * c)))
  have hχ := neg_abs_le (χ : ℝ)
  have hD0 : 0 < h0 D := by
    have h : (0 : ℝ) < h0 D := by linarith
    exact_mod_cast h
  obtain ⟨E, hE, hprin⟩ := exists_nonneg_isPrincipal_sub_of_h0_pos hD0
  -- Step 6: `E` contradicts `MinimalModel.false_of_forall_dot_pos`.
  refine false_of_forall_dot_pos h6 A.projective hA.1 hA.2.1 S.cartier A.I (hR _) (hR _) hMn
    hKn (by rw [ht]; exact hpos) hE (q := q) (p := p) hq0 (by rw [ht]; linarith) fun C => ?_
  rw [A.I.dot_eq_of_isPrincipal_sub h6 A.projective hA.1 hA.2.1 (S.cartier _) hprin C, hDr,
    A.I.dot_add _ _ (hR _) (hR _), A.I.dot_smul _ _ (hR _), A.I.dot_smul _ _ (hR _)]

end ConeSurface

end Surface

end MinimalModel
