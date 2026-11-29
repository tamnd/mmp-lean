/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.Surfaces
import MinimalModel.Statements.Termination
import MinimalModel.Statements.Models

/-!
# Fidelity checks F2 and F3 for S20, S22 and S33 on each model with no curves

Checks F2 and F3 of spec 06.3 for the statements of milestone S0 about programs and minimal models. The files `PointPairs.lean` and `Surfaces.lean` give the checks on the point `Spec k`. This file gives them for each model with no curves, and it states the wrong variants of S20 and S22 of spec 06.3 as definitions.

* F2 for S33: an lc model with `K + Δ` nef is a minimal model of itself (`isMinimalModel_self`). So each lc model with no curves has a minimal model, and the conclusion of S33 holds for it (`exists_isMinimalModel_of_isEmpty`).
* F2 for S04, S20 and S22: each model with no curves satisfies the conclusions of S04, S20 and S22 (`conclusions_of_isEmpty`).
* F3 for S20 and S22: with "some program is finite" in place of "each sequence of steps is finite", S20 and S22 hold in each dimension, with the program of length zero (`terminationSomeProgram` and `terminationLc4RationalSomeProgram`). This is the first wrong variant of spec 06.3 and risk 1 of spec 06.5.
* F3 for S20, S22 and S33: with a coefficient of `Δ` above `1`, no pair is lc (`not_isLc_of_one_lt` of `Basic.lean`), so the class of these statements is empty. `lc_hypotheses_of_one_lt` states it for the three statements.

A model with no curves has no step of a program, so these checks do not test the steps of a program. An instance in positive dimension needs a projective variety of positive dimension with its intersection numbers, which is not cheap.
-/

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-- F2 for S33: an lc model `A` with `K + Δ` nef is a minimal model of itself, with the identity of its function field. No prime divisor is contracted. -/
theorem isMinimalModel_self {A : PairModel k} (hlc : IsLc A.P) (hmin : IsMinimal A) :
    IsMinimalModel A A :=
  ⟨hlc, hmin, AlgEquiv.refl, fun Q => ⟨Q, sameDivisor_refl k Q, rfl⟩,
    fun P h => absurd (sameDivisor_refl k P) (h P)⟩

/-- F2 for S33: each lc model with no curves has a minimal model, itself. -/
theorem exists_isMinimalModel_of_isEmpty {A : PairModel k} (h : IsEmpty (Curve A.X))
    (hlc : IsLc A.P) : ∃ B, IsMinimalModel A B :=
  ⟨A, isMinimalModel_self hlc (isMinimal_of_isEmpty h)⟩

/-- F2 for S04, S20 and S22: the conclusions of the three statements hold for each model with no curves. -/
theorem conclusions_of_isEmpty {A : PairModel k} (h : IsEmpty (Curve A.X)) :
    ConeDecomposition A ∧ ¬ HasInfiniteFlips A ∧ ¬ HasInfiniteProgram A :=
  ⟨coneDecomposition_of_isEmpty h, not_hasInfiniteFlips_of_isEmpty h,
    not_hasInfiniteProgram_of_isEmpty h⟩

variable (k)

/-- S20 with "some program from `A` is finite" in place of "each sequence of flips from `A` is finite". -/
def TerminationSomeProgram (n : ℕ) : Prop :=
  ∀ A : PairModel k, A.X.dim = n → IsLc A.P → ∃ p : Program A, p.len ≠ ⊤

/-- F3 for S20: the variant with "some program" holds in each dimension, with the program of length zero. -/
theorem terminationSomeProgram (n : ℕ) : TerminationSomeProgram k n :=
  fun A _ _ => exists_finite_program A

/-- S22 with "some program from `A` is finite" in place of "each sequence of steps from `A` is finite". -/
def TerminationLc4RationalSomeProgram : Prop :=
  ∀ A : PairModel k, A.X.dim = 4 → IsLc A.P → A.P.IsRationalBoundary → ∃ p : Program A, p.len ≠ ⊤

/-- F3 for S22: the variant with "some program" holds, with the program of length zero. -/
theorem terminationLc4RationalSomeProgram : TerminationLc4RationalSomeProgram k :=
  fun A _ _ _ => exists_finite_program A

variable {k}

/-- F3 for S20, S22 and S33: a model with a coefficient of `Δ` above `1` is not lc, so it satisfies none of the hypotheses `IsLc A.P` of the three statements. -/
theorem lc_hypotheses_of_one_lt {A : PairModel k} {Q : PrimeDivisor A.X} (hQ : 1 < A.P.Δ Q) :
    ¬ IsLc A.P :=
  not_isLc_of_one_lt hQ

end MinimalModel

end
