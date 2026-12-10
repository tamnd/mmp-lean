/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Topology.Order.IntermediateValue

/-!
# Route R1: the function `ψ` and the estimate (8) of Han (part HAN4)

This file checks the part HAN4 of the claim record `claims/arXiv-2609-01574.yaml` of tamnd/mmp: Han, "A linear bound for Fujita's freeness conjecture", arXiv:2609.01574 v2, the proof of Proposition 5.1 with `r = 1`. The main claim of the paper, Theorem 1.1 (`K_X + mL` is globally generated for `m ≥ ⌈C₀ n⌉`), is not proved here.

Let `φ = (1 + √5)/2` and `ψ(z) = 2 log(1 - z) / log z`. The constant of Theorem 1.1 is
`C₀ = ∫_0^{φ⁻²} 2(-z log z - (1 - z) log(1 - z)) / (z^{3/2} log² z) dz`.

The file has two steps.

* Step 1 is the function `ψ`. In Lean `log 0 = 0`, so the formula gives `ψ(0) = 0`, which is the extension of the paper. The file proves `ψ(φ⁻²) = 1` (`psi_zMax`), `ψ(z) → 0` as `z → 0⁺` (`tendsto_psi_zero`), the derivative of `ψ` on `(0, 1)` (`hasDerivAt_psi`), the identity `(1 - z)/√z · ψ'(z) = 2(-z log z - (1 - z) log(1 - z)) / (z^{3/2} log² z)` (`psiDeriv_mul`), so that the integrand of `C₀` is `(1 - z)/√z · ψ'(z)`, its positivity (`integrand_pos`), and that `ψ` is a strictly increasing bijection `[0, φ⁻²] → [0, 1]` (`strictMonoOn_psi`, `bijOn_psi`).
* Step 2 is the estimate (8). For `a, c ≥ 0` and `0 < u < 1`, `(a + c)^{a+c} / (a^a c^c) ≤ u^{-a} (1 - u)^{-c}` (`entropy_bound`, the inequality that the paper takes from the proof of Proposition 4.1). If `ψ(z) = b/n`, then `1 - z = z^{b/(2n)}` (`one_sub_eq_rpow_of_psi_eq`). With `d ≥ 1`, `a = (d - b)/2 ≥ 0` and `0 ≤ c ≤ n - d`, this gives (8): `((a + c)^{a+c} / (a^a c^c))^{1/d} ≤ (1 - z)/√z` (`bound_eight`). The summand of (6) is then at most `n (ψ(z_i) - ψ(z_{i+1})) (1 - z_i)/√z_i` (`summand_le`).

What is not checked: the convergence of the integral `C₀` and its value `1.77629988…`, the comparison (7) of the sum with the integral, the existence of `δ_n`, the case `r > 1` of (6), and Theorems 1.1 and 1.4. So this file does not prove Proposition 5.1 or Theorem 1.1. It checks the function `ψ` and the pointwise estimate (8) of the proof.

## Main results

* `MinimalModel.Han.bijOn_psi`: `ψ` is a bijection `[0, φ⁻²] → [0, 1]`, and `MinimalModel.Han.strictMonoOn_psi`: it is strictly increasing.
* `MinimalModel.Han.psiDeriv_mul`: the integrand of `C₀` is `(1 - z)/√z · ψ'(z)`.
* `MinimalModel.Han.entropy_bound`: `(a + c)^{a+c} / (a^a c^c) ≤ u^{-a} (1 - u)^{-c}`.
* `MinimalModel.Han.bound_eight`: the estimate (8).
-/

namespace MinimalModel.Han

open Real Filter Topology Set

section Psi

/-- The function `ψ(z) = 2 log(1 - z) / log z` of the proof of Proposition 5.1. Since `log 0 = 0` in Lean, `ψ 0 = 0`. -/
noncomputable def psi (z : ℝ) : ℝ := 2 * log (1 - z) / log z

/-- The point `φ⁻²`, the upper end of the integral `C₀`. -/
noncomputable def zMax : ℝ := (goldenRatio ^ 2)⁻¹

theorem zMax_pos : 0 < zMax := inv_pos.2 (pow_pos goldenRatio_pos 2)

theorem zMax_lt_one : zMax < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_goldenRatio two_ne_zero)

/-- `1 - φ⁻² = φ⁻¹`, from `φ² = φ + 1`. -/
theorem one_sub_zMax : 1 - zMax = goldenRatio⁻¹ := by
  have h := goldenRatio_sq
  have hφ : goldenRatio ≠ 0 := goldenRatio_ne_zero
  unfold zMax
  generalize goldenRatio = x at h hφ ⊢
  field_simp
  linarith

theorem psi_zero : psi 0 = 0 := by simp [psi]

/-- `ψ(φ⁻²) = 1`. -/
theorem psi_zMax : psi zMax = 1 := by
  have hlog : 0 < log goldenRatio := log_pos one_lt_goldenRatio
  rw [psi, one_sub_zMax, zMax, log_inv, log_inv, log_pow]
  field_simp
  push_cast
  ring

/-- `ψ(z) → 0` as `z → 0⁺`. -/
theorem tendsto_psi_zero : Tendsto psi (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun z : ℝ => log (1 - z)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun z : ℝ => log (1 - z)) (𝓝 0) (𝓝 (log (1 - 0))) :=
      ((continuous_const.sub continuous_id).tendsto 0).log (by norm_num)
    simpa using this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun z : ℝ => (log z)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero
  have := (h1.const_mul 2).mul h2
  rw [show psi = fun z => 2 * log (1 - z) * (log z)⁻¹ from
    funext fun z => by rw [psi, div_eq_mul_inv]]
  simpa using this

/-- The derivative of `ψ` on `(0, 1)`. -/
noncomputable def psiDeriv (z : ℝ) : ℝ := 2 * (-(log z) / (1 - z) - log (1 - z) / z) / log z ^ 2

theorem hasDerivAt_psi {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : HasDerivAt psi (psiDeriv z) z := by
  have hf : HasDerivAt (fun y : ℝ => 2 * log (1 - y)) (2 * ((-1) / (1 - z))) z := by
    have h : HasDerivAt (fun y : ℝ => 1 - y) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub 1
    exact (h.log (by linarith)).const_mul 2
  have hg : HasDerivAt log z⁻¹ z := hasDerivAt_log hz0.ne'
  have hlog : log z ≠ 0 := (log_neg hz0 hz1).ne
  have h1z : 1 - z ≠ 0 := (by linarith : (0 : ℝ) < 1 - z).ne'
  have hz : z ≠ 0 := hz0.ne'
  have := hf.div hg hlog
  convert this using 1
  · funext y
    rfl
  · unfold psiDeriv
    field_simp

/-- The integrand of `C₀`. -/
noncomputable def integrand (z : ℝ) : ℝ :=
  2 * (-z * log z - (1 - z) * log (1 - z)) / (z ^ ((3 : ℝ) / 2) * log z ^ 2)

theorem rpow_three_halves {z : ℝ} (hz : 0 < z) : z ^ ((3 : ℝ) / 2) = z * sqrt z := by
  rw [sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add hz, rpow_one]

/-- The integrand of `C₀` is `(1 - z)/√z · ψ'(z)`. -/
theorem psiDeriv_mul {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    (1 - z) / sqrt z * psiDeriv z = integrand z := by
  have hs : 0 < sqrt z := sqrt_pos.2 hz0
  have hlog : log z ≠ 0 := (log_neg hz0 hz1).ne
  have h1 : 1 - z ≠ 0 := by linarith
  unfold integrand psiDeriv
  rw [rpow_three_halves hz0]
  field_simp

/-- The integrand of `C₀` is positive on `(0, 1)`. -/
theorem integrand_pos {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : 0 < integrand z := by
  have hl1 : log z < 0 := log_neg hz0 hz1
  have hl2 : log (1 - z) < 0 := log_neg (by linarith) (by linarith)
  have hnum : 0 < -z * log z - (1 - z) * log (1 - z) := by
    have : 0 < -z * log z := by nlinarith
    have : 0 < -((1 - z) * log (1 - z)) := by nlinarith
    linarith
  unfold integrand
  apply div_pos (by linarith)
  exact mul_pos (rpow_pos_of_pos hz0 _) (by nlinarith)

theorem psiDeriv_pos {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : 0 < psiDeriv z := by
  have hq : 0 < (1 - z) / sqrt z := div_pos (by linarith) (sqrt_pos.2 hz0)
  have h := integrand_pos hz0 hz1
  rw [← psiDeriv_mul hz0 hz1] at h
  exact pos_of_mul_pos_right h hq.le

theorem continuousOn_psi : ContinuousOn psi (Ico 0 1) := by
  intro z hz
  rcases eq_or_lt_of_le hz.1 with h | h
  · subst h
    have : ContinuousWithinAt psi (Ioi 0) 0 := by
      rw [ContinuousWithinAt, psi_zero]
      exact tendsto_psi_zero
    exact (continuousWithinAt_Ioi_iff_Ici.1 this).mono Ico_subset_Ici_self
  · exact (hasDerivAt_psi h hz.2).continuousAt.continuousWithinAt

/-- `ψ` is strictly increasing on `[0, 1)`. -/
theorem strictMonoOn_psi : StrictMonoOn psi (Ico 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico 0 1) continuousOn_psi
  intro z hz
  rw [interior_Ico] at hz
  rw [(hasDerivAt_psi hz.1 hz.2).deriv]
  exact psiDeriv_pos hz.1 hz.2

theorem Icc_zMax_subset : Icc 0 zMax ⊆ Ico 0 1 :=
  fun _ hz => ⟨hz.1, lt_of_le_of_lt hz.2 zMax_lt_one⟩

/-- `ψ` is a bijection `[0, φ⁻²] → [0, 1]`. -/
theorem bijOn_psi : BijOn psi (Icc 0 zMax) (Icc 0 1) := by
  have hmono := strictMonoOn_psi.mono Icc_zMax_subset
  have h0 : (0 : ℝ) ∈ Icc 0 zMax := ⟨le_rfl, zMax_pos.le⟩
  have h1 : zMax ∈ Icc 0 zMax := ⟨zMax_pos.le, le_rfl⟩
  refine ⟨fun z hz => ?_, hmono.injOn, fun y hy => ?_⟩
  · rw [← psi_zero, ← psi_zMax]
    exact ⟨hmono.monotoneOn h0 hz hz.1, hmono.monotoneOn hz h1 hz.2⟩
  · have hivt := intermediate_value_Icc zMax_pos.le (continuousOn_psi.mono Icc_zMax_subset)
    rw [psi_zero, psi_zMax] at hivt
    exact hivt hy

/-- For `0 < b ≤ n` there is `z ∈ (0, φ⁻²]` with `ψ(z) = b/n`. -/
theorem exists_psi_eq {b n : ℝ} (hb : 0 < b) (hbn : b ≤ n) :
    ∃ z ∈ Ioc 0 zMax, psi z = b / n := by
  have hn : 0 < n := lt_of_lt_of_le hb hbn
  obtain ⟨z, hz, hpz⟩ := bijOn_psi.surjOn
    ⟨(div_pos hb hn).le, (div_le_one hn).2 hbn⟩
  refine ⟨z, ⟨lt_of_le_of_ne hz.1 ?_, hz.2⟩, hpz⟩
  rintro rfl
  rw [psi_zero] at hpz
  exact (div_pos hb hn).ne hpz

end Psi

section Eight

/-- The inequality `(a + c)^{a+c} / (a^a c^c) ≤ u^{-a} (1 - u)^{-c}` for `a, c ≥ 0` and `0 < u < 1`, from the proof of Proposition 4.1. -/
theorem entropy_bound {a c u : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hu0 : 0 < u) (hu1 : u < 1) :
    (a + c) ^ (a + c) / (a ^ a * c ^ c) ≤ u ^ (-a) * (1 - u) ^ (-c) := by
  have hv : 0 < 1 - u := by linarith
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hcc : 0 < c ^ c := by
      rcases eq_or_lt_of_le hc with rfl | hc'
      · simp
      · exact rpow_pos_of_pos hc' c
    rw [zero_add, rpow_zero, one_mul, div_self hcc.ne', neg_zero, rpow_zero, one_mul]
    exact one_le_rpow_of_pos_of_le_one_of_nonpos hv (by linarith) (by linarith)
  rcases eq_or_lt_of_le hc with rfl | hc'
  · rw [add_zero, rpow_zero, mul_one, div_self (rpow_pos_of_pos ha' a).ne', neg_zero, rpow_zero,
      mul_one]
    exact one_le_rpow_of_pos_of_le_one_of_nonpos hu0 hu1.le (by linarith)
  have hac : 0 < a + c := by linarith
  have hL : 0 < (a + c) ^ (a + c) / (a ^ a * c ^ c) :=
    div_pos (rpow_pos_of_pos hac _) (mul_pos (rpow_pos_of_pos ha' _) (rpow_pos_of_pos hc' _))
  have hR : 0 < u ^ (-a) * (1 - u) ^ (-c) := mul_pos (rpow_pos_of_pos hu0 _) (rpow_pos_of_pos hv _)
  rw [← log_le_log_iff hL hR, log_div (rpow_pos_of_pos hac _).ne'
    (mul_pos (rpow_pos_of_pos ha' _) (rpow_pos_of_pos hc' _)).ne',
    log_mul (rpow_pos_of_pos ha' _).ne' (rpow_pos_of_pos hc' _).ne',
    log_mul (rpow_pos_of_pos hu0 _).ne' (rpow_pos_of_pos hv _).ne',
    log_rpow hac, log_rpow ha', log_rpow hc', log_rpow hu0, log_rpow hv]
  -- `log x ≤ x - 1` at `x = u (a + c) / a` and at `x = (1 - u)(a + c) / c`
  have h1 := log_le_sub_one_of_pos (div_pos (mul_pos hu0 hac) ha')
  have h2 := log_le_sub_one_of_pos (div_pos (mul_pos hv hac) hc')
  rw [log_div (mul_pos hu0 hac).ne' ha'.ne', log_mul hu0.ne' hac.ne'] at h1
  rw [log_div (mul_pos hv hac).ne' hc'.ne', log_mul hv.ne' hac.ne'] at h2
  have e1 : a * (u * (a + c) / a - 1) = u * (a + c) - a := by field_simp
  have e2 : c * ((1 - u) * (a + c) / c - 1) = (1 - u) * (a + c) - c := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hc]

/-- If `ψ(z) = b/n` with `0 < z < 1` and `n > 0`, then `1 - z = z^{b/(2n)}`. -/
theorem one_sub_eq_rpow_of_psi_eq {z b n : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hn : 0 < n)
    (h : psi z = b / n) : 1 - z = z ^ (b / (2 * n)) := by
  have hlog : log z ≠ 0 := (log_neg hz0 hz1).ne
  have hl : log (1 - z) = b / (2 * n) * log z := by
    unfold psi at h
    field_simp at h ⊢
    linarith
  rw [rpow_def_of_pos hz0, mul_comm, ← hl, exp_log (by linarith)]

/-- **The estimate (8)** of the proof of Proposition 5.1. Let `n > 0`, `d ≥ 1`, `b ≥ 0`, `a = (d - b)/2 ≥ 0` and `0 ≤ c ≤ n - d`, and let `0 < z < 1` with `1 - z = z^{b/(2n)}`. Then `((a + c)^{a+c} / (a^a c^c))^{1/d} ≤ (1 - z)/√z`. -/
theorem bound_eight {n d b c z : ℝ} (hn : 0 < n) (hd : 1 ≤ d) (hb : 0 ≤ b)
    (ha : 0 ≤ (d - b) / 2) (hc0 : 0 ≤ c) (hc : c ≤ n - d) (hz0 : 0 < z) (hz1 : z < 1)
    (hz : 1 - z = z ^ (b / (2 * n))) :
    (((d - b) / 2 + c) ^ ((d - b) / 2 + c) / (((d - b) / 2) ^ ((d - b) / 2) * c ^ c)) ^ (1 / d) ≤
      (1 - z) / sqrt z := by
  set a := (d - b) / 2 with ha_def
  have hd0 : 0 < d := by linarith
  have hQ : 0 ≤ (a + c) ^ (a + c) / (a ^ a * c ^ c) :=
    div_nonneg (rpow_nonneg (by linarith) _) (mul_nonneg (rpow_nonneg ha _) (rpow_nonneg hc0 _))
  -- the bound of `entropy_bound` at `u = z`, written as one power of `z`
  have h1 : (a + c) ^ (a + c) / (a ^ a * c ^ c) ≤ z ^ (-(a + b * c / (2 * n))) := by
    have := entropy_bound ha hc0 hz0 hz1
    rw [hz, ← rpow_mul hz0.le, ← rpow_add hz0] at this
    convert this using 2
    field_simp
    ring
  have h2 : ((a + c) ^ (a + c) / (a ^ a * c ^ c)) ^ (1 / d) ≤
      z ^ (-(a + b * c / (2 * n)) * (1 / d)) := by
    rw [rpow_mul hz0.le]
    exact rpow_le_rpow hQ h1 (by positivity)
  -- the exponent: `a + b c / (2n) ≤ (d/2)(1 - b/n)`
  have hexp : -(1 - b / n) / 2 ≤ -(a + b * c / (2 * n)) * (1 / d) := by
    have hbc : b * c ≤ b * (n - d) := mul_le_mul_of_nonneg_left hc hb
    have key : a + b * c / (2 * n) ≤ d / 2 * (1 - b / n) := by
      rw [ha_def]
      have : b * c / (2 * n) ≤ b * (n - d) / (2 * n) :=
        div_le_div_of_nonneg_right hbc (by positivity)
      have e : (d - b) / 2 + b * (n - d) / (2 * n) = d / 2 * (1 - b / n) := by
        field_simp
        ring
      linarith
    have : (a + b * c / (2 * n)) * (1 / d) ≤ (1 - b / n) / 2 := by
      rw [mul_one_div, div_le_iff₀ hd0]
      linarith
    linarith
  have h3 : z ^ (-(a + b * c / (2 * n)) * (1 / d)) ≤ z ^ (-(1 - b / n) / 2) :=
    rpow_le_rpow_of_exponent_ge hz0 hz1.le hexp
  have h4 : z ^ (-(1 - b / n) / 2) = (1 - z) / sqrt z := by
    rw [hz, sqrt_eq_rpow, ← rpow_sub hz0]
    congr 1
    ring
  linarith

/-- The summand of (6) with `r = 1` is at most `n (ψ(z_i) - ψ(z_{i+1})) (1 - z_i)/√z_i`, when `ψ(z_i) = b_i/n` and `ψ(z_{i+1}) = b_{i+1}/n`. -/
theorem summand_le {n d b b' c z z' : ℝ} (hn : 0 < n) (hd : 1 ≤ d) (hb' : b' ≤ b)
    (hb : 0 ≤ b) (ha : 0 ≤ (d - b) / 2) (hc0 : 0 ≤ c) (hc : c ≤ n - d) (hz0 : 0 < z) (hz1 : z < 1)
    (hpz : psi z = b / n) (hpz' : psi z' = b' / n) :
    (b - b') * (((d - b) / 2 + c) ^ ((d - b) / 2 + c) /
        (((d - b) / 2) ^ ((d - b) / 2) * c ^ c)) ^ (1 / d) ≤
      n * (psi z - psi z') * ((1 - z) / sqrt z) := by
  have h8 := bound_eight hn hd hb ha hc0 hc hz0 hz1 (one_sub_eq_rpow_of_psi_eq hz0 hz1 hn hpz)
  have hdiff : n * (psi z - psi z') = b - b' := by
    rw [hpz, hpz']
    field_simp
  rw [hdiff]
  exact mul_le_mul_of_nonneg_left h8 (by linarith)

end Eight

end MinimalModel.Han
