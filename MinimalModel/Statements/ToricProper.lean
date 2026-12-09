/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.ToricVarietyIntegral

/-!
# A complete fan gives a proper toric variety

The statement of step B1b of milestone S6. Let `k` be a field and `Σ` a fan in `N_ℝ = ℝⁿ`. The toric variety `X_Σ` is proper over `k` if and only if `Σ` is complete, that is, the cones of `Σ` cover `N_ℝ` (Cox, Little and Schenck, Theorem 3.4.6; Fulton, Section 2.4). Step B1 proves that a universally closed `X_Σ` has a complete fan (`MinimalModel.Toric.Fan.isComplete_of_universallyClosed`). This file pins the converse as a statement. It uses the fans of `MinimalModel/Toric/Fan.lean` and the structure morphism `X_Σ ⟶ Spec k` of `MinimalModel/Toric/ToricVarietyIntegral.lean`.
-/

universe u

open AlgebraicGeometry

namespace MinimalModel.Toric

/-- **A complete fan gives a proper toric variety** (Cox, Little and Schenck, Theorem 3.4.6; Fulton, Section 2.4). For each field `k`, each `n` and each fan `Σ` in `ℝⁿ` whose cones cover `ℝⁿ`, the structure morphism `X_Σ ⟶ Spec k` of the toric variety is proper.

This is a definition of a proposition. `MinimalModel/Toric/CompleteProper.lean` proves it for a projective fan (`MinimalModel.Toric.completeToricProper_of_isProjectiveFan`). For a fan that is not projective, the proof is cut (plan of milestone S6, phase B). -/
def CompleteToricProper : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ) (F : Fan n), F.IsComplete → IsProper (F.toricVarietyHom k)

end MinimalModel.Toric
