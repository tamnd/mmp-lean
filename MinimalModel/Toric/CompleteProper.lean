/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.ProjIso

/-!
# A complete fan gives a proper toric variety

Step B1b of milestone S6. Let `k` be a field and `Σ` a fan in `N_ℝ = ℝⁿ`. The toric variety `X_Σ` is proper over `k` if and only if `Σ` is complete, that is, the cones of `Σ` cover `N_ℝ` (Cox, Little and Schenck, Theorem 3.4.6; Fulton, Section 2.4).

* Step B1 proves one direction: if `X_Σ → Spec k` is universally closed, then `Σ` is complete (`MinimalModel.Toric.Fan.isComplete_of_universallyClosed`).
* This file pins the other direction as a statement (`MinimalModel.Toric.CompleteToricProper`): for each field `k` and each complete fan `Σ`, the morphism `X_Σ → Spec k` is proper.
* Step B4b proves this direction for a projective fan, as `X_Σ ≅ Proj k[S_D]` for an integral ample divisor `D` (`MinimalModel.Toric.completeToricProper_of_isProjectiveFan`).
* For a fan that is not projective, the proof is cut (plan of milestone S6, phase B). The usual proof uses the valuative criterion with the one-parameter subgroups of the torus, or Sumihiro's theorem and a toric resolution. This package does not prove it.
-/

universe u

open AlgebraicGeometry

namespace MinimalModel.Toric

/-- **A complete fan gives a proper toric variety** (Cox, Little and Schenck, Theorem 3.4.6; Fulton, Section 2.4). For each field `k`, each `n` and each fan `Σ` in `ℝⁿ` whose cones cover `ℝⁿ`, the structure morphism `X_Σ → Spec k` of the toric variety is proper.

This is a definition of a proposition. This package proves it only for a projective fan (`MinimalModel.Toric.completeToricProper_of_isProjectiveFan`). For a fan that is not projective, the proof is cut. -/
def CompleteToricProper : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ) (F : Fan n), F.IsComplete → IsProper (F.toricVarietyHom k)

/-- **The statement `CompleteToricProper` holds for a projective fan** (Cox, Little and Schenck, Theorem 7.1.13 and Theorem 3.4.6). Let `k` be a field and `Σ` a complete fan that is also projective. Then `X_Σ → Spec k` is proper. The proof is step B4b: `X_Σ` is isomorphic to `Proj k[S_D]` over `k` for an integral ample divisor `D`, and `Proj k[S_D]` is proper over `k`. -/
theorem completeToricProper_of_isProjectiveFan :
    ∀ (k : Type u) [Field k] (n : ℕ) (F : Fan n), F.IsComplete → F.IsProjectiveFan →
      IsProper (F.toricVarietyHom k) :=
  fun k _ _ _ _ hP => hP.isProper_toricVarietyHom k

/-- **The statement `CompleteToricProper` reduces to the fans that are not projective.** If `X_Σ → Spec k` is proper for each complete fan `Σ` that is not projective, then `CompleteToricProper` holds, by `MinimalModel.Toric.completeToricProper_of_isProjectiveFan` for the projective fans. -/
theorem completeToricProper_of_not_isProjectiveFan
    (h : ∀ (k : Type u) [Field k] (n : ℕ) (F : Fan n), F.IsComplete → ¬ F.IsProjectiveFan →
      IsProper (F.toricVarietyHom k)) :
    CompleteToricProper.{u} := by
  intro k _ n F hF
  by_cases hP : F.IsProjectiveFan
  · exact completeToricProper_of_isProjectiveFan k n F hF hP
  · exact h k n F hF hP

end MinimalModel.Toric
