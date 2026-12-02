/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.BasepointLowDim
import MinimalModel.Fidelity.Milestone0
import MinimalModel.Fidelity.PositiveNegative
import MinimalModel.Fidelity.PointPairs
import MinimalModel.Statements.Termination

/-!
# Fidelity: the checks F2, F3 and F4 of S16, S18 and S19

Checks F2, F3 and F4 of spec 06.3 for the statements S16 (`ThreefoldTermination`), S18 (`ThreefoldLcMMP`) and S19 (`SpecialTermination`) of milestone S1. The models are the projective space `(ℙ³, 0)` over an algebraically closed field `k` of characteristic zero, which is `(ℙⁿ⁺¹, 0)` with `n = 2`, and the flop `(X, ¾ D₂ + ¾ D₄)` of `MinimalModel/Fidelity/FlopStep.lean`.

* F2 for S16: `ThreefoldTermination` is `Termination 3` (`threefoldTermination_iff`). The model `(ℙ³, 0)` has dimension 3, it is lc, and it has no infinite sequence of flips, because no step starts at it (`projectiveSpacePairModel_threefoldTermination`).
* F3 for S16 and S18: with "some program is finite" in place of "each sequence is finite", the statements hold with the program of length zero (`terminationSomeProgram` of `Milestone0.lean`). S18 implies S16, since a sequence of flips is a sequence of steps (`threefoldLcMMP_threefoldTermination`).
* F4 for S16 and S18: the flop is a flip from an lc pair of dimension 3 (`exists_isFlip_dim_three`), so the sequences of flips and of steps in dimension 3 are not empty for trivial reasons (`exists_isMMPStep_dim_three`).
* F2 for S18, partial: each program from `(ℙ³, 0)` ends if and only if `(ℙ³, 0)` is minimal or a Mori fibre space (`projectiveSpacePairModel_everyProgramEnds_iff`). The Mori fibre space structure of `ℙ³` over `Spec k` is not in Lean, so the check F2 of S18 is not done.
* F4 for S18: the point `Spec k` is not a Mori fibre space (`pointModel_not_isMoriFibreSpace`), so `IsMoriFibreSpace` does not hold for each model.
* F2 for S19, partial: special termination holds in dimension zero, because a model of dimension zero has no curves and no step (`specialTermination_zero`), and the hypothesis `T(m)` for each `m < 1` holds (`termination_lt_one`). An instance of all the hypotheses needs an infinite sequence of steps, which is not in Lean, so the check F2 of S19 is not done.
* F3 for S19: with "some program is finite" in place of `T(m)`, the hypothesis on the lower dimensions holds for free, so the variant is special termination with no hypothesis (`specialTerminationSomeProgram_iff`). A pair with a coefficient above `1` is not dlt (`not_isDlt_of_one_lt`).
* F4 for S19: a step is not an isomorphism near a curve that its contraction contracts (`MMPStepData.not_isIsoNear_of_isContracted`), so `IsIsoNear` does not hold for each set (`MMPStepData.not_isIsoNear_univ`). The flop is a `ℚ`-factorial dlt pair of dimension 3 with a step (`flopPairModelA_specialTermination_step`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## Steps that are not isomorphisms near a contracted curve -/

section Steps

/-- F4 for S19: let `s` be the step data of a program, and let `C` be a curve that the contraction `f` of `s` contracts. Then `s` is not an isomorphism near any set `S` that contains `C`. The contraction sends `C` and a point `p` of the closure of `C` to the same point, so it is not injective over any open set that contains this point. -/
theorem MMPStepData.not_isIsoNear_of_isContracted {A B : PairModel k} (s : MMPStepData A B)
    {C : Curve A.X} (hC : IsContracted s.f C) {S : Set A.X.toScheme} (hS : C.1 ∈ S) :
    ¬ s.IsIsoNear S := by
  rintro ⟨V, hV, hfV, -⟩
  have hzV : s.f.base C.1 ∈ V := hV (Set.mem_image_of_mem _ hS)
  -- a point of the closure of `C`
  have hmin : ¬ IsMin C.1 := by
    rw [← height_eq_zero, C.2]
    exact one_ne_zero
  obtain ⟨p, hp⟩ := not_isMin_iff.mp hmin
  have hpz : s.f.base p = s.f.base C.1 := by
    have h1 : s.f.base C.1 ⤳ s.f.base p := hp.le.map s.f.continuous
    rw [specializes_iff_mem_closure, hC.closure_eq] at h1
    exact h1
  have hpV : s.f.base p ∈ V := hpz ▸ hzV
  have h2 := (s.f ∣_ V).isOpenEmbedding.injective (a₁ := ⟨p, hpV⟩) (a₂ := ⟨C.1, hzV⟩)
    (Subtype.ext ((morphismRestrict_base_coe s.f V ⟨p, hpV⟩).trans
      (hpz.trans (morphismRestrict_base_coe s.f V ⟨C.1, hzV⟩).symm)))
  exact hp.ne (congrArg Subtype.val h2)

/-- F4 for S19: the step data of a program is not an isomorphism near the whole model. So the conclusion of S19 does not hold for each set in place of `⌊Δ⌋`. -/
theorem MMPStepData.not_isIsoNear_univ {A B : PairModel k} (s : MMPStepData A B) :
    ¬ s.IsIsoNear Set.univ :=
  let ⟨_, hC₀, _⟩ := s.extremal
  s.not_isIsoNear_of_isContracted hC₀ (Set.mem_univ _)

variable (k) in
/-- F4 for S18: the point `Spec k` is not a Mori fibre space, since no variety has a dimension below zero. So `IsMoriFibreSpace` does not hold for each model. -/
theorem pointModel_not_isMoriFibreSpace : ¬ IsMoriFibreSpace (pointModel k) := by
  rintro ⟨Z, f, -, -, hdim, -⟩
  have hdim' : Z.dim < (pointVariety k).dim := hdim
  rw [pointVariety_dim] at hdim'
  exact Nat.not_lt_zero _ hdim'

end Steps

/-! ## A flip of dimension three -/

section Flop

variable [CharZero k]

variable (k) in
/-- F4 for S16: let `k` have characteristic zero. The flop `(X, ¾ D₂ + ¾ D₄)` is an lc pair of dimension 3 with a flip. So the sequences of flips of S16 are not empty for trivial reasons. -/
theorem exists_isFlip_dim_three :
    ∃ A B : PairModel k, A.X.dim = 3 ∧ IsLc A.P ∧ IsFlip A B :=
  ⟨flopPairModelA k, flopPairModelB k, flopSpace_dim k, (flopPairA_isKlt (k := k)).isLc,
    isFlip_flopPairModelA (k := k)⟩

variable (k) in
/-- F4 for S18: let `k` have characteristic zero. An lc pair of dimension 3 has a step of a program, the flip of the flop. So the condition of S18 that no infinite program exists is not empty in dimension 3. -/
theorem exists_isMMPStep_dim_three :
    ∃ A B : PairModel k, A.X.dim = 3 ∧ IsLc A.P ∧ IsMMPStep A B :=
  let ⟨A, B, h1, h2, h3⟩ := exists_isFlip_dim_three k
  ⟨A, B, h1, h2, h3.isMMPStep⟩

variable (k) in
/-- F4 for S19: let `k` have characteristic zero. The flop `(X, ¾ D₂ + ¾ D₄)` has dimension 3, `X` is `ℚ`-factorial, the pair is dlt, and a step starts at it. So each hypothesis of S19 on the first model and on the first step has an instance. -/
theorem flopPairModelA_specialTermination_step :
    (flopPairModelA k).X.dim = 3 ∧ IsQFactorial (flopPairModelA k).X ∧
      IsDlt (flopPairModelA k).P ∧ IsMMPStep (flopPairModelA k) (flopPairModelB k) :=
  ⟨flopSpace_dim k, fun D => ⟨1, one_pos, isCartier_flopSpace _⟩,
    (flopPairA_isKlt (k := k)).isDlt, (isFlip_flopPairModelA (k := k)).isMMPStep⟩

end Flop

/-! ## S16 and S18: termination and the program in dimension three -/

section Threefold

variable [IsAlgClosed k] [CharZero k]

variable (k) in
/-- S16 is the statement `Termination 3` of family C. -/
theorem threefoldTermination_iff : ThreefoldTermination k ↔ Termination k 3 :=
  Iff.rfl

variable (k) in
/-- F2 for S16: let `k` be algebraically closed of characteristic zero. The model `(ℙ³, 0)` has dimension 3, it is lc, and it has no infinite sequence of flips, because no step starts at it. -/
theorem projectiveSpacePairModel_threefoldTermination :
    (projectiveSpacePairModel k 2).X.dim = 3 ∧ IsLc (projectiveSpacePairModel k 2).P ∧
      ¬ HasInfiniteFlips (projectiveSpacePairModel k 2) :=
  ⟨projectiveSpacePairModel_dim, projectiveSpacePair_isLc,
    fun h => not_hasInfiniteProgram_projectiveSpacePairModel h.hasInfiniteProgram⟩

variable (k) in
/-- F3 for S16 and S18: S18 implies S16, because a sequence of flips is a sequence of steps. -/
theorem threefoldLcMMP_threefoldTermination (h : ThreefoldLcMMP k) : ThreefoldTermination k :=
  fun A hA hlc hf => (h A hA hlc).1 hf.hasInfiniteProgram

/-- F2 for S18, partial: let `k` be algebraically closed of characteristic zero. Each program from `(ℙⁿ⁺¹, 0)` ends if and only if `(ℙⁿ⁺¹, 0)` is minimal or a Mori fibre space. No step starts at `(ℙⁿ⁺¹, 0)`, so each program from it has length zero. -/
theorem projectiveSpacePairModel_everyProgramEnds_iff {n : ℕ} :
    EveryProgramEnds (projectiveSpacePairModel k n) ↔
      IsMinimal (projectiveSpacePairModel k n) ∨ IsMoriFibreSpace (projectiveSpacePairModel k n) := by
  constructor
  · intro h
    rcases h.2 (Program.trivial _) 0 (by simp [Program.trivial]) with h1 | h1 | ⟨B, hB⟩
    · exact Or.inl h1
    · exact Or.inr h1
    · exact absurd hB (not_isMMPStep_projectiveSpacePairModel (k := k) (n := n) B)
  · intro h
    refine ⟨not_hasInfiniteProgram_projectiveSpacePairModel (k := k) (n := n), fun p m hm => ?_⟩
    rcases m with _ | m
    · rw [p.start]
      exact h.imp_right Or.inl
    · have h' := p.step 0 (by rw [hm]; exact_mod_cast Nat.succ_pos m)
      rw [p.start] at h'
      exact absurd h' (not_isMMPStep_projectiveSpacePairModel (k := k) (n := n) _)

end Threefold

/-! ## S19: special termination -/

section Special

variable [IsAlgClosed k] [CharZero k]

variable (k) in
/-- F2 for S19, partial: let `k` be algebraically closed of characteristic zero. Special termination holds in dimension zero: a model of dimension zero has no curves, so no step starts at it, and the hypotheses on the sequence of steps cannot hold. -/
theorem specialTermination_zero : SpecialTermination k 0 :=
  fun _ _ h0 _ _ hs => absurd (hs 0) (not_isMMPStep_of_isEmpty (isEmpty_curve_of_dim_eq_zero h0))

variable (k) in
/-- F2 for S19, partial: the hypothesis `T(m)` for each `m < n` of S19 holds for `n = 1`, by the termination in dimension zero. -/
theorem termination_lt_one : ∀ m < 1, Termination k m := by
  intro m hm
  obtain rfl := Nat.lt_one_iff.mp hm
  exact termination_zero k

variable (k) in
/-- S19 with "some program from `A` is finite" in place of `T(m)` in the hypothesis on the lower dimensions. -/
def SpecialTerminationSomeProgram (n : ℕ) : Prop :=
  (∀ m < n, TerminationSomeProgram k m) →
    ∀ model : ℕ → PairModel k, (model 0).X.dim = n → IsQFactorial (model 0).X →
      IsDlt (model 0).P → (∀ i, IsMMPStep (model i) (model (i + 1))) →
      ∃ N : ℕ, ∀ i, N ≤ i →
        ∃ s : MMPStepData (model i) (model (i + 1)), s.IsIsoNear (model i).P.reducedSupp

variable (k) in
/-- F3 for S19: with "some program is finite" in place of `T(m)`, the hypothesis on the lower dimensions holds with the programs of length zero. So the variant is special termination in dimension `n` with no hypothesis on the lower dimensions, which is not the statement of the source. -/
theorem specialTerminationSomeProgram_iff (n : ℕ) :
    SpecialTerminationSomeProgram k n ↔
      ∀ model : ℕ → PairModel k, (model 0).X.dim = n → IsQFactorial (model 0).X →
        IsDlt (model 0).P → (∀ i, IsMMPStep (model i) (model (i + 1))) →
        ∃ N : ℕ, ∀ i, N ≤ i →
          ∃ s : MMPStepData (model i) (model (i + 1)), s.IsIsoNear (model i).P.reducedSupp :=
  ⟨fun h => h fun m _ => terminationSomeProgram k m, fun h _ => h⟩

end Special

/-- F3 for S19: a pair with a coefficient of `Δ` above `1` is not lc, so it is not dlt. So the hypothesis `IsDlt` of S19 is not met by such pairs. -/
theorem not_isDlt_of_one_lt {X : NormalVariety k} {P : Pair X} {Q : PrimeDivisor X}
    (hQ : 1 < P.Δ Q) : ¬ IsDlt P :=
  fun h => not_isLc_of_one_lt hQ h.1

end MinimalModel
