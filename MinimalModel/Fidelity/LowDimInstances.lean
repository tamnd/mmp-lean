/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.AbundanceLowDim
import MinimalModel.Fidelity.BasepointLowDim
import MinimalModel.Fidelity.BlowUpPlaneLcPair
import MinimalModel.Fidelity.BoundednessModels
import MinimalModel.Fidelity.ProjectiveSpaceNonVanishing
import MinimalModel.Fidelity.ProjectiveSpaceSections
import MinimalModel.Statements.Abundance
import MinimalModel.Statements.LowDim
import MinimalModel.Statements.Termination

/-!
# Fidelity: the check F2 of S18, S21 and S44

Check F2 of spec 06.3 for three statements of milestone S1: the program for lc 3-folds S18 (`ThreefoldLcMMP`), the termination of flips for pseudo-effective lc 4-folds S21 (`TerminationPseffLc4`) and the reduction of Liu and Xu S44 (`LiuXuReduction`). The checks F3 and F4 of these statements are in other files.

* No step of a program starts at the toric pair `(ℙⁿ⁺¹, H₀ + ... + Hₙ₊₁)`: `ℙⁿ⁺¹` has the Hartogs property, and a function with no pole near a curve that is a constant modulo the functions that vanish at the curve is a constant (`not_isMMPStep_spaceToricModel`). So there is no infinite sequence of flips from it (`spaceToricModel_not_hasInfiniteFlips`), and each program from it ends at the pair itself, a minimal model, since `K + Δ` is nef (`spaceToricModel_everyProgramEnds`).
* `K + Δ` of the toric pair is `ℝ`-linearly equivalent to `0`, so it is pseudo-effective (`spaceToricPair_isPseudoEffective`).
* F2 for S18: `(ℙ³, H₀ + ... + H₃)` is an lc pair of dimension 3, and each program from it ends (`spaceToricModel_threefoldLcMMP`).
* F2 for S21: `(ℙ⁴, H₀ + ... + H₄)` is an lc pair of dimension 4 with `K + Δ` pseudo-effective, and it has no infinite sequence of flips (`spaceToricModel_terminationPseffLc4`).
* F2 for S44: in dimension `0`, a variety has no prime divisor, so non-vanishing holds (`nonVanishing_zero`) and S44 holds (`liuXuReduction_zero`). The point `(Spec k, 0)` meets the hypotheses and the conclusion of S44 (`pointModel_liuXuReduction`).
-/

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace MinimalModel

/-! ## The toric pair `(ℙⁿ⁺¹, H₀ + ... + Hₙ₊₁)` -/

section Toric

variable {k : Type u} [Field k] {n : ℕ}

/-- `K + Δ` of the toric pair is `ℝ`-linearly equivalent to `0`, since it is principal. -/
theorem spaceToricPair_rLinEquiv_zero : RLinEquiv (spaceToricPair k n).KΔ 0 := by
  rw [RLinEquiv, sub_zero, spaceToricPair_KΔ]
  exact Submodule.subset_span ⟨_, spaceToricPair_isPrincipal, rfl⟩

/-- `K + Δ` of the toric pair is pseudo-effective: it is `ℝ`-linearly equivalent to `0`, and the hyperplane `H₀` is ample. -/
theorem spaceToricPair_isPseudoEffective : IsPseudoEffective (spaceToricPair k n).KΔ :=
  IsREffective.isPseudoEffective ⟨0, le_rfl, spaceToricPair_rLinEquiv_zero⟩
    (isAmple_single_hyperplane (k := k) (n := n) one_pos)

variable [IsAlgClosed k] [CharZero k]

/-- No step of a program starts at the toric pair. The variety is `ℙⁿ⁺¹`, which has the Hartogs property, and a function with no pole near a curve that is a constant modulo the functions that vanish at the curve is a constant. -/
theorem not_isMMPStep_spaceToricModel (B : PairModel k) : ¬ IsMMPStep (spaceToricModel k n) B :=
  not_isMMPStep_of_forall (A := spaceToricModel k n) (fun x => isHartogsAt_projectiveSpace x)
    (fun C _ hW hCW H _ hφ h => exists_eq_algebraMap_of_sub_mem_vanishAt (n := n) C hW hCW H hφ h) B

/-- There is no infinite sequence of flips from the toric pair, since there is no step. -/
theorem spaceToricModel_not_hasInfiniteFlips : ¬ HasInfiniteFlips (spaceToricModel k n) := by
  rintro ⟨model, h0, hs⟩
  have h := hs 0
  rw [h0] at h
  obtain ⟨s, -⟩ := h
  exact not_isMMPStep_spaceToricModel _ ⟨s⟩

/-- Each program from the toric pair ends: there is no step, so there is no infinite program, and a finite program has length zero and ends at the toric pair, which is a minimal model since `K + Δ` is nef. -/
theorem spaceToricModel_everyProgramEnds : EveryProgramEnds (spaceToricModel k n) := by
  refine ⟨?_, fun p m hm => ?_⟩
  · rintro ⟨model, h0, hs⟩
    have h := hs 0
    rw [h0] at h
    exact not_isMMPStep_spaceToricModel _ h
  · rcases m with _ | m
    · rw [p.start]
      exact Or.inl spaceToricModel_isNef
    · have h := p.step 0 (by rw [hm]; exact_mod_cast Nat.succ_pos m)
      rw [p.start] at h
      exact absurd h (not_isMMPStep_spaceToricModel _)

variable (k)

/-- F2 for S18: the pair `(ℙ³, H₀ + ... + H₃)` is an lc pair of dimension 3, and each program from it ends. -/
theorem spaceToricModel_threefoldLcMMP :
    (spaceToricModel k 2).X.dim = 3 ∧ IsLc (spaceToricModel k 2).P ∧
      EveryProgramEnds (spaceToricModel k 2) :=
  ⟨projectiveSpace_dim k 3, spaceToricPair_isLc, spaceToricModel_everyProgramEnds⟩

/-- F2 for S21: the pair `(ℙ⁴, H₀ + ... + H₄)` is an lc pair of dimension 4 with `K + Δ` pseudo-effective, and it has no infinite sequence of flips. -/
theorem spaceToricModel_terminationPseffLc4 :
    (spaceToricModel k 3).X.dim = 4 ∧ IsLc (spaceToricModel k 3).P ∧
      IsPseudoEffective (spaceToricModel k 3).P.KΔ ∧ ¬ HasInfiniteFlips (spaceToricModel k 3) :=
  ⟨projectiveSpace_dim k 4, spaceToricPair_isLc, spaceToricPair_isPseudoEffective,
    spaceToricModel_not_hasInfiniteFlips⟩

end Toric

/-! ## S44 in dimension zero -/

section LiuXu

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

/-- Non-vanishing holds in dimension `0`: a variety of dimension `0` has no prime divisor, so each divisor is `ℝ`-linearly equivalent to `0`. -/
theorem nonVanishing_zero : NonVanishing k 0 := by
  intro A hd _ _
  have := isEmpty_primeDivisor_of_dim_eq_zero hd
  exact ⟨0, le_rfl, rLinEquiv_of_isEmpty _ _⟩

/-- S44 holds in dimension `0`: on a variety with no prime divisor, `K + Δ` is `ℝ`-linearly equivalent to `0`, which is semiample. -/
theorem liuXuReduction_zero : LiuXuReduction k 0 := by
  intro _ A hd _ _ _
  have := isEmpty_primeDivisor_of_dim_eq_zero hd
  exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, rLinEquiv_of_isEmpty _ _⟩

/-- F2 for S44: the point `(Spec k, 0)` has dimension `0`, it is lc, `K + Δ` is nef with numerical dimension at most `1`, and `K + Δ` is semiample. -/
theorem pointModel_liuXuReduction :
    (pointModel k).X.dim = 0 ∧ IsLc (pointModel k).P ∧ IsNef (pointModel k).I (pointModel k).P.KΔ ∧
      numericalDim (pointModel k).P.KΔ ≤ 1 ∧ IsSemiample (pointModel k).P.KΔ := by
  obtain ⟨hlc, hnef, hnu, hsa⟩ := pointModel_abundanceNuZero k
  exact ⟨pointVariety_dim k, hlc, hnef, hnu.le.trans zero_le_one, hsa⟩

end LiuXu

end MinimalModel
