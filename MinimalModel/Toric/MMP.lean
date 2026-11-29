/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.Termination
import MinimalModel.Toric.Trichotomy
import MinimalModel.Statements.ToricMMP

/-!
# Toric flips, part 14: the toric minimal model program

This file proves the pinned statement `MinimalModel.ToricMMP` (S39). The step `IsToricStep` asks its base `G` to be projective. Then the fan of each model of a toric program from a projective fan is projective (`IsToricStep.isProjectiveFan`). So each model has an ample divisor, and the termination of part 11 and the trichotomy of part 12 give S39.

## A step keeps projectivity

Let `IsToricStep A B` hold with the base `G`. Let `ψ` be the support function of an ample divisor of `G`, and `φ` the support function of `D_B`, which is ample over `G`. For `ε > 0` the function `ψ + εφ` is a support function of `B`: each cone of `B` is in a cone of `G`, where `ψ` is linear. Let `σ` be a maximal cone of `B`, `τ` a maximal cone of `G` that contains `σ`, `m_ψ` the linear form of `ψ` on `τ` and `m_φ` the linear form of `φ` on `σ`. For a ray of `B` outside `σ` with the generator `u`, `m_ψ(u) + ε m_φ(u) - ψ(u) - εφ(u)` is positive: if `u ∈ τ`, the first part is zero and the second part is positive, since `φ` is strictly convex at `σ` on `τ`; if `u ∉ τ`, the first part is positive, so the sum is positive for small `ε`. There are finitely many rays and maximal cones, so one `ε` serves for all of them. A point `x` outside `σ` is a nonnegative combination of the generators of a cone of `B`, and one of them is outside `σ`, so `ψ + εφ < m_ψ + ε m_φ` at `x`. So `ψ + εφ` is strictly convex at each maximal cone of `B`, and `B` is projective (`Fan.isProjectiveFan_of_isSupportFunction`). This is the argument of Reid 1983, Section 2.

## Main results

* `IsToricStep.isProjectiveFan`: the fan of the target of a step is projective.
* `isProjectiveFan_of_steps`: the fan of each model of a toric program from a projective fan is projective.
* `MinimalModel.toricMMP`: the toric minimal model program, S39.
-/

open Filter Topology

namespace MinimalModel.Toric

variable {n : ℕ}

/-- **A step keeps projectivity** (Reid 1983, Section 2). The fan of the target of a toric step is projective. The ample divisor has the support function `ψ + εφ` for a small `ε > 0`, where `ψ` is the support function of an ample divisor of the base and `φ` is the support function of `D_B` (see the module docstring). -/
theorem IsToricStep.isProjectiveFan {A B : ToricModel n} (h : IsToricStep A B) :
    B.F.IsProjectiveFan := by
  obtain ⟨G, ⟨hGc, _, -, ψ, hψ, hψstr⟩, -, -, -, -, hBG, -, ⟨φ, hφ, hφstr⟩, -⟩ := h
  have hc : B.F.IsComplete := hBG.isComplete_of_base hGc
  have key : ∀ σ, B.F.IsMaximalCone σ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ M : NR n →ₗ[ℝ] ℝ,
      (∀ x ∈ σ, ψ x + ε * φ x = M x) ∧ ∀ ρ : B.F.Ray, ¬ ρ.1 ≤ σ →
        ψ (toNR (B.F.generator ρ)) + ε * φ (toNR (B.F.generator ρ)) <
          M (toNR (B.F.generator ρ)) := by
    intro σ hσ
    obtain ⟨τ₀, hτ₀, hστ₀⟩ := hBG.1 σ hσ.mem
    obtain ⟨τ, hτ₀τ, hτ⟩ := G.exists_le_isMaximalCone hτ₀
    have hστ : σ ≤ τ := hστ₀.trans hτ₀τ
    obtain ⟨mψ, hmψ, hψlt⟩ := hψstr ⊤ (Set.mem_singleton _) τ hτ le_top
    obtain ⟨mφ, hmφ, hφlt⟩ := hφstr τ hτ.mem σ hσ hστ
    have hray : ∀ ρ : B.F.Ray, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ¬ ρ.1 ≤ σ →
        ψ (toNR (B.F.generator ρ)) + ε * φ (toNR (B.F.generator ρ)) <
          mψ (toNR (B.F.generator ρ)) + ε * mφ (toNR (B.F.generator ρ)) := by
      intro ρ
      by_cases hρ : ρ.1 ≤ σ
      · exact Eventually.of_forall fun _ h => absurd hρ h
      set u := toNR (B.F.generator ρ)
      have hu : u ∉ σ := fun h => hρ (Fan.le_of_generator_mem h)
      by_cases huτ : u ∈ τ
      · have h1 := hmψ _ huτ
        have h2 := hφlt _ huτ hu
        refine (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)).mono fun ε hε _ => ?_
        have h3 := mul_lt_mul_of_pos_left h2 (show (0 : ℝ) < ε from hε)
        linarith
      · have h1 := hψlt _ Submodule.mem_top huτ
        have ht : Tendsto (fun ε : ℝ => (mψ u - ψ u) + ε * (mφ u - φ u)) (𝓝 0)
            (𝓝 ((mψ u - ψ u) + 0 * (mφ u - φ u))) :=
          (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
        rw [zero_mul, add_zero] at ht
        refine ((ht.eventually (lt_mem_nhds (sub_pos.mpr h1))).filter_mono
          nhdsWithin_le_nhds).mono fun ε hε _ => ?_
        have h4 : 0 < (mψ u - ψ u) + ε * (mφ u - φ u) := hε
        rw [mul_sub] at h4
        linarith
    refine (eventually_all.mpr hray).mono fun ε hε => ⟨mψ + ε • mφ, fun x hx => ?_, fun ρ hρ => ?_⟩
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hmψ x (hστ hx), hmφ x hx]
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      exact hε ρ hρ
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ∀ σ ∈ B.F.cones, B.F.IsMaximalCone σ →
      ∃ M : NR n →ₗ[ℝ] ℝ, (∀ x ∈ σ, ψ x + ε * φ x = M x) ∧ ∀ ρ : B.F.Ray, ¬ ρ.1 ≤ σ →
        ψ (toNR (B.F.generator ρ)) + ε * φ (toNR (B.F.generator ρ)) <
          M (toNR (B.F.generator ρ)) := by
    refine (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)).and
      ((eventually_all_finite B.F.finite).mpr fun σ _ => ?_)
    by_cases hσ : B.F.IsMaximalCone σ
    · exact (key σ hσ).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hσ
  obtain ⟨ε, -, hall⟩ := hall.exists
  have hsupp : B.F.IsSupportFunction fun x => ψ x + ε * φ x := by
    intro σ' hσ'
    obtain ⟨τ', hτ', hle⟩ := hBG.1 σ' hσ'
    obtain ⟨a, ha⟩ := hψ.1 τ' hτ'
    obtain ⟨c, hc'⟩ := hφ.1 σ' hσ'
    refine ⟨a + ε • c, fun x hx => ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [ha x (hle hx), hc' x hx]
  refine Fan.isProjectiveFan_of_isSupportFunction hc hsupp fun σ hσ => ?_
  obtain ⟨M, hM, hlt⟩ := hall σ hσ.mem hσ
  refine ⟨M, hM, fun x _ hxσ => ?_⟩
  obtain ⟨σ', hσ', hxσ'⟩ := Fan.exists_mem_of_isComplete hc x
  obtain ⟨L, hL⟩ := hsupp σ' hσ'
  have hx : ψ x + ε * φ x = L x := hL x hxσ'
  rw [B.F.eq_hull_generator hσ', Fan.mem_hull_generator_iff] at hxσ'
  obtain ⟨b, hb0, hbP, hbx⟩ := hxσ'
  have hLu : ∀ ρ : B.F.Ray, b ρ ≠ 0 →
      L (toNR (B.F.generator ρ)) = ψ (toNR (B.F.generator ρ)) + ε * φ (toNR (B.F.generator ρ)) :=
    fun ρ hb => (hL _ ((not_not.mp (mt (hbP ρ) hb)) (B.F.toNR_generator_mem ρ))).symm
  have hex : ∃ ρ, b ρ ≠ 0 ∧ ¬ ρ.1 ≤ σ := by
    by_contra hno
    apply hxσ
    rw [B.F.eq_hull_generator hσ.mem, Fan.mem_hull_generator_iff]
    refine ⟨b, hb0, fun ρ hρ => ?_, hbx⟩
    by_contra hb
    exact hno ⟨ρ, hb, hρ⟩
  obtain ⟨ρ₀, hb₀, hρ₀⟩ := hex
  have hLx : L x = ∑ ρ, b ρ * L (toNR (B.F.generator ρ)) := by
    rw [← hbx, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hMx : M x = ∑ ρ, b ρ * M (toNR (B.F.generator ρ)) := by
    rw [← hbx, map_sum]
    simp only [map_smul, smul_eq_mul]
  show ψ x + ε * φ x < M x
  rw [hx, hLx, hMx]
  refine Finset.sum_lt_sum (fun ρ _ => ?_) ⟨ρ₀, Finset.mem_univ _, ?_⟩
  · by_cases hb : b ρ = 0
    · simp [hb]
    rw [hLu ρ hb]
    by_cases hρσ : ρ.1 ≤ σ
    · exact (congrArg (b ρ * ·) (hM _ (hρσ (B.F.toNR_generator_mem ρ)))).le
    · exact mul_le_mul_of_nonneg_left (hlt ρ hρσ).le (hb0 ρ)
  · rw [hLu ρ₀ hb₀]
    exact mul_lt_mul_of_pos_left (hlt ρ₀ hρ₀) (lt_of_le_of_ne (hb0 ρ₀) (Ne.symm hb₀))

/-- **Each model is projective.** In a toric program from a projective fan, the fan of each model is projective: the fan of `model 0` is projective, and each later model is the target of a step (`IsToricStep.isProjectiveFan`). -/
theorem isProjectiveFan_of_steps {model : ℕ → ToricModel n} (h0 : (model 0).F.IsProjectiveFan)
    {m : ℕ} (hsteps : ∀ i < m, IsToricStep (model i) (model (i + 1))) :
    (model m).F.IsProjectiveFan := by
  cases m with
  | zero => exact h0
  | succ k => exact (hsteps k (Nat.lt_succ_self k)).isProjectiveFan

end MinimalModel.Toric

namespace MinimalModel

open Toric

/-- **S39, the toric minimal model program.** The first conjunct is `toricMMP_not_exists_infinite`. For the second conjunct, the fan of the last model is projective (`isProjectiveFan_of_steps`), so it has an ample divisor, and `toricMMP_trichotomy` applies. -/
theorem toricMMP : ToricMMP := fun n F hs hP D hD =>
  ⟨toricMMP_not_exists_infinite n F hs hP D hD, fun m model h0 hsteps =>
    toricMMP_trichotomy hP.1 hs m model h0 hsteps
      ((isProjectiveFan_of_steps (by rw [h0]; exact hP) hsteps).2.imp fun _ h => h.2)⟩

end MinimalModel
