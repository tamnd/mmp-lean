/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.BoundednessModels
import MinimalModel.Fidelity.KollarIitaka

/-!
# Fidelity: the check F3 of S46

Check F3 of spec 06.3 asks for a wrong variant of each statement that fails on a model. This file gives a variant of S46 (`IitakaConj`) with the strict inequality `κ(F) + κ(Y) < κ(X)` in place of `κ(F) + κ(Y) ≤ κ(X)` (`IitakaConjStrict`). It is false for `n = m = 0` (`not_iitakaConjStrict`).

* The identity of the point `Spec k` is a contraction of smooth projective varieties of dimension `0`.
* The fibre of the identity over the point is the point (`exists_iso_fiber_of_field`).
* With the canonical divisor `0` of the point for `X`, `Y` and `F`, the variant asks `κ + κ < κ`, which is false for each `κ` in `WithBot ℕ` (`not_add_self_lt`).

So the variant fails on every nonempty open set `V` of the base, and the non-strict inequality protects S46. A false variant that involves a fibre with nontrivial geometry needs a fibration such as `ℙ¹ × ℙ¹ → ℙ¹`, which is not in Lean.
-/

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace MinimalModel

/-- No `κ` in `WithBot ℕ` satisfies `κ + κ < κ`. -/
theorem not_add_self_lt (x : WithBot ℕ) : ¬ x + x < x := by
  induction x using WithBot.recBotCoe with
  | bot => simp
  | coe c =>
    intro h
    have h' : c + c < c := by exact_mod_cast h
    omega

variable (k : Type u) [Field k]

/-- The identity of the point `Spec k` is a contraction: it is projective, since the point is projective over `k`, and it is an isomorphism on sections. -/
theorem isContraction_id_pointVariety :
    IsContraction (𝟙 (pointVariety k).toScheme : _ ⟶ (pointVariety k).toScheme) :=
  ⟨pointVariety_isProjective k, fun _ => inferInstance⟩

/-- A variant of S46: the statement S46 (`IitakaConj`) with the strict inequality `κ(F) + κ(Y) < κ(X)` in place of `κ(F) + κ(Y) ≤ κ(X)`. It is false for `n = m = 0` (`not_iitakaConjStrict`). -/
def IitakaConjStrict [IsAlgClosed k] [CharZero k] (n m : ℕ) : Prop :=
  ∀ (X Y : NormalVariety k) (f : X.toScheme ⟶ Y.toScheme), X.IsSmooth → Y.IsSmooth →
    IsProjective X → IsProjective Y → X.dim = n → Y.dim = m → f ≫ Y.str = X.str →
    IsContraction f →
    ∃ V : Y.toScheme.Opens, (V : Set Y.toScheme).Nonempty ∧
      ∀ y ∈ V, IsClosed ({y} : Set Y.toScheme) →
        ∀ (F : NormalVariety k) (e : F.toScheme ≅ f.fiber y), e.hom ≫ f.fiberι y ≫ X.str = F.str →
          ∀ (KX : CanonicalDivisor X) (KY : CanonicalDivisor Y) (KF : CanonicalDivisor F),
            kodairaDim KF + kodairaDim KY < kodairaDim KX

/-- F3 for S46: the variant with a strict inequality is false. The identity of the point is a contraction of smooth projective varieties of dimension `0`, and its fibre over the point is the point. With the canonical divisor `0` of the point for `X`, `Y` and `F`, the variant asks `κ + κ < κ`, which is false. So the non-strict inequality protects S46. -/
theorem not_iitakaConjStrict [IsAlgClosed k] [CharZero k] : ¬ IitakaConjStrict k 0 0 := fun h => by
  obtain ⟨V, ⟨y, hy⟩, hV⟩ := h (pointVariety k) (pointVariety k) (𝟙 _)
    (isSmooth_pointVariety k) (isSmooth_pointVariety k) (pointVariety_isProjective k)
    (pointVariety_isProjective k) (pointVariety_dim k) (pointVariety_dim k) (Category.id_comp _)
    (isContraction_id_pointVariety k)
  obtain ⟨e, he⟩ := exists_iso_fiber_of_field (K := k)
    (𝟙 (pointVariety k).toScheme : (pointVariety k).toScheme ⟶ Spec (CommRingCat.of k)) y
    (pointVariety k).str
  exact not_add_self_lt _ (hV y hy (pointVariety_isClosed_singleton k y) (pointVariety k) e he
    (pointCanonical k) (pointCanonical k) (pointCanonical k))

end MinimalModel

end
