/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ToricBlowUpPlane
import MinimalModel.Toric.MMP

/-!
# Fidelity checks F2, F3 and F4 for the toric program

This file gives checks of spec 06.3 for the pinned statements `ToricTermination` of `MinimalModel/Statements/ToricFlip.lean` and `ToricMMP` of `MinimalModel/Statements/ToricMMP.lean`, and one check for `ToricFlipExists`. It uses the fan of `F₁`, the blow-up of `ℙ²` at a point, of `MinimalModel/Fidelity/ToricBlowUpPlane.lean`, with the divisor `D_E = Finsupp.single ray3 1` of the exceptional curve `E`. The model `(F₁, D_E)` is `BlowUpP2.modelE`.

* `Fan.exists_isToricStep_single`: on a complete simplicial fan with an ample divisor, a prime divisor `D_k` with negative degree on a wall has a toric step. The `D_k`-negative extremal ray of the cone of curves has the entry of `k` negative, so its contraction is a flip or a divisorial contraction, never a Mori fibre space.
* `IsToricStep.not_self`: no toric step goes from a complete model to itself. So the first part of the conclusion of `ToricFlipExists`, the step `IsToricStep ⟨F, D⟩ B` written out with its base `G`, is not met by `B = ⟨F, D⟩` (check F4).
* F2: the model `(F₁, D_E)` satisfies the hypotheses of `ToricTermination` and of `ToricMMP` (the fan is complete, simplicial and projective, and `D_E` is rational), and there is a toric step from it (`BlowUpP2.exists_isToricStep`). So the relation `IsToricStep` is not empty, `ToricTermination` says something about a sequence of steps that starts, and `ToricMMP` applies to a sequence of length one (`BlowUpP2.exists_steps_one`).
* F3: the variant `ToricNoStep` (no toric step starts at a complete model) is false, by `(F₁, D_E)`. The variant `ToricTerminationSome` (some sequence of models from `(F, D)` is not a sequence of steps) is true for a trivial reason, the constant sequence, so the quantifiers of `ToricTermination` matter. The variant `ToricMMPNef` (`D` is nef at the last model of each sequence of steps) is false: `D_E` is not nef, since its degree on the wall of `E` is `-1`, so the second part of `ToricMMP` needs its other two cases.
-/

namespace MinimalModel.Toric

variable {n : ℕ}

/-- A prime divisor `D_k` with negative degree on a wall of a complete simplicial fan with an ample divisor has a toric step. By the cone theorem there is a `D_k`-negative extremal ray `R` with a wall curve `C₀`. Since `D_k · C₀ < 0`, the entry of `k` in the class of `C₀` is negative, so the contraction of `R` is a flip (two negative entries) or a divisorial contraction (one negative entry). -/
theorem Fan.exists_isToricStep_single {F : Fan n} (hc : F.IsComplete) (hs : F.IsSimplicialFan)
    {H : F.TDivisor ℝ} (hH : F.IsAmple H) {σ σ' : PointedCone ℝ (NR n)} (hw : F.IsWallPair σ σ')
    (W : F.WallData σ σ') {k : F.Ray} (hk : W.degree (Finsupp.single k 1) < 0) :
    ∃ B, IsToricStep ⟨F, Finsupp.single k 1⟩ B := by
  obtain ⟨R, hR, σ₀, σ₀', hw₀, W₀, hW₀, hD⟩ :=
    Fan.exists_isExtremalRay_degree_neg hs hH ⟨σ, σ', hw, W, hk⟩
  have hk₀ : W₀.curveClass k < 0 := by rw [← W₀.degree_single]; exact hD
  by_cases h2 : ∃ k', W₀.curveClass k' < 0 ∧ k' ≠ k
  · obtain ⟨k', hk', hne⟩ := h2
    exact ⟨_, hR.flipExists hc hs hw₀ W₀ hW₀ hk₀ hk' (Ne.symm hne) hD⟩
  · refine ⟨_, hR.divisorialStep hc hs hw₀ W₀ hW₀ hk₀ (fun ρ hρ => ?_) hD⟩
    by_contra hne
    exact h2 ⟨ρ, hρ, hne⟩

/-- F4: no toric step goes from a complete model to itself. The divisor of a simplicial fan has a support function, and a toric step changes it (`IsToricStep.supportFunction_ne`). -/
theorem IsToricStep.not_self {A : ToricModel n} (hA : A.F.IsComplete) : ¬ IsToricStep A A :=
  fun h => by
    obtain ⟨φ, hφ⟩ := (h.isSimplicialFan.isRCartier A.D).exists_isSupportFunctionOf
    exact h.supportFunction_ne hA hφ hφ rfl

/-- A wrong variant of `ToricTermination`: no toric step starts at a complete model. -/
def ToricNoStep : Prop :=
  ∀ (n : ℕ) (F : Fan n), F.IsComplete → ∀ D : F.TDivisor ℝ, ¬ ∃ B, IsToricStep ⟨F, D⟩ B

/-- A wrong variant of `ToricTermination`, with the quantifiers moved: some sequence of models from `(F, D)` is not a sequence of toric steps. -/
def ToricTerminationSome : Prop :=
  ∀ (n : ℕ) (F : Fan n), F.IsComplete → ∀ D : F.TDivisor ℝ,
    ∃ model : ℕ → ToricModel n, model 0 = ⟨F, D⟩ ∧ ¬ ∀ i, IsToricStep (model i) (model (i + 1))

/-- A wrong variant of the second part of `ToricMMP`: the divisor is nef at the last model of each finite sequence of toric steps. -/
def ToricMMPNef : Prop :=
  ∀ (n : ℕ) (F : Fan n), F.IsSimplicialFan → F.IsProjectiveFan →
    ∀ D : F.TDivisor ℝ, (∀ ρ, D ρ ∈ Set.range ((↑) : ℚ → ℝ)) →
      ∀ (m : ℕ) (model : ℕ → ToricModel n), model 0 = ⟨F, D⟩ →
        (∀ i < m, IsToricStep (model i) (model (i + 1))) → (model m).F.IsNef (model m).D

/-- F3: the variant `ToricTerminationSome` holds for a trivial reason. The constant sequence at `(F, D)` is not a sequence of steps, since no step goes from a complete model to itself. -/
theorem toricTerminationSome : ToricTerminationSome := fun _ _ hc _ =>
  ⟨fun _ => ⟨_, _⟩, rfl, fun h => IsToricStep.not_self hc (h 0)⟩

namespace BlowUpP2

/-- The model `(F₁, D_E)`: the fan of the blow-up of `ℙ²` at a point and the divisor of the exceptional curve `E`. -/
noncomputable def modelE : ToricModel 2 := ⟨fan, Finsupp.single ray3 1⟩

/-- There is a toric step from `(F₁, D_E)`: the contraction of `E`. -/
theorem exists_isToricStep : ∃ B, IsToricStep modelE B :=
  fan.exists_isToricStep_single isComplete isSimplicialFan isAmple_neg_canonical
    isWallPair_c13_c32 wallData_c13_c32 (by rw [degree_single_ray3]; norm_num)

/-- The divisor `D_E` has rational coefficients. -/
theorem rational_modelE (ρ : fan.Ray) :
    (Finsupp.single ray3 1 : fan.TDivisor ℝ) ρ ∈ Set.range ((↑) : ℚ → ℝ) := by
  rw [Finsupp.single_apply]
  split_ifs
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩

/-- The divisor `D_E` is not nef: by the toric cone theorem, since its degree on the wall of `E` is `-1`. -/
theorem not_isNef_modelE : ¬ fan.IsNef (Finsupp.single ray3 1) := fun h => by
  have := (toricConeTheorem 2 fan isComplete isSimplicialFan _ (isSimplicialFan.isRCartier _)).mp
    h c13 c32 isWallPair_c13_c32 wallData_c13_c32
  rw [degree_single_ray3] at this
  norm_num at this

/-- F2: a sequence of one toric step starts at `(F₁, D_E)`. -/
theorem exists_steps_one : ∃ model : ℕ → ToricModel 2,
    model 0 = modelE ∧ ∀ i < 1, IsToricStep (model i) (model (i + 1)) := by
  obtain ⟨B, hB⟩ := exists_isToricStep
  refine ⟨fun i => if i = 0 then modelE else B, rfl, fun i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  simpa using hB

/-- F2: the fan of `F₁` and the divisor `D_E` satisfy the hypotheses of `ToricMMP`. -/
theorem toricMMP_hypotheses : fan.IsSimplicialFan ∧ fan.IsProjectiveFan ∧
    ∀ ρ, (Finsupp.single ray3 1 : fan.TDivisor ℝ) ρ ∈ Set.range ((↑) : ℚ → ℝ) :=
  ⟨isSimplicialFan, isProjectiveFan, rational_modelE⟩

/-- F2: `ToricTermination` applies to `(F₁, D_E)`, from which a toric step starts. -/
theorem not_exists_infinite_of_toricTermination (h : ToricTermination) :
    ¬ ∃ model : ℕ → ToricModel 2, model 0 = modelE ∧
      ∀ i, IsToricStep (model i) (model (i + 1)) :=
  h 2 fan isComplete _

/-- F2: `ToricMMP` applies to `(F₁, D_E)`. At the last model of each finite sequence of steps from it, the divisor is nef, or the model is a toric Mori fibre space, or one more step exists. -/
theorem trichotomy_of_toricMMP (h : ToricMMP) (m : ℕ) (model : ℕ → ToricModel 2)
    (h0 : model 0 = modelE) (hsteps : ∀ i < m, IsToricStep (model i) (model (i + 1))) :
    (model m).F.IsNef (model m).D ∨ IsToricMoriFibreSpace (model m) ∨
      ∃ B, IsToricStep (model m) B :=
  (h 2 fan isSimplicialFan isProjectiveFan _ rational_modelE).2 m model h0 hsteps

/-- F2: the pinned statements, proved in `MinimalModel/Toric/Termination.lean` and `MinimalModel/Toric/MMP.lean`, give these instances. -/
theorem instances : (¬ ∃ model : ℕ → ToricModel 2, model 0 = modelE ∧
      ∀ i, IsToricStep (model i) (model (i + 1))) ∧
    ∀ (m : ℕ) (model : ℕ → ToricModel 2), model 0 = modelE →
      (∀ i < m, IsToricStep (model i) (model (i + 1))) →
      (model m).F.IsNef (model m).D ∨ IsToricMoriFibreSpace (model m) ∨
        ∃ B, IsToricStep (model m) B :=
  ⟨not_exists_infinite_of_toricTermination toricTermination, trichotomy_of_toricMMP toricMMP⟩

end BlowUpP2

/-- F3: the variant `ToricNoStep` is false. A toric step starts at `(F₁, D_E)`. -/
theorem not_toricNoStep : ¬ ToricNoStep := fun h =>
  h 2 BlowUpP2.fan BlowUpP2.isComplete _ BlowUpP2.exists_isToricStep

/-- F3: the variant `ToricMMPNef` is false. At the first model `(F₁, D_E)` of the sequence of no steps, `D_E` is not nef. -/
theorem not_toricMMPNef : ¬ ToricMMPNef := fun h =>
  BlowUpP2.not_isNef_modelE (h 2 BlowUpP2.fan BlowUpP2.isSimplicialFan BlowUpP2.isProjectiveFan _
    BlowUpP2.rational_modelE 0 (fun _ => BlowUpP2.modelE) rfl fun i hi => absurd hi (Nat.not_lt_zero i))

end MinimalModel.Toric
