/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# The residue field of a closed point over an algebraically closed field

Let `f : X ⟶ Spec R` be a morphism of schemes, and let `x` be a point of `X`. The map `R → Γ(X, ⊤) → 𝒪_{X,x} → κ(x)` gives the morphism `Spec κ(x) ⟶ X ⟶ Spec R` (`AlgebraicGeometry.SpecMap_residue_germ_appTop`). So when `R = K` is an algebraically closed field, `f` is locally of finite type and `x` is closed, this map is the inverse of the isomorphism `κ(x) ≅ K` of Mathlib, and it is onto (`AlgebraicGeometry.surjective_residue_germ_appTop`).

These are general facts that are not in Mathlib. They can go upstream.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- Let `f : X ⟶ Spec R` be a morphism of schemes, and let `x` be a point of `X`. The map `R → Γ(X, ⊤) → 𝒪_{X,x} → κ(x)` gives the morphism `Spec κ(x) ⟶ X ⟶ Spec R`. -/
theorem SpecMap_residue_germ_appTop {X : Scheme.{u}} {R : CommRingCat.{u}} (f : X ⟶ Spec R)
    (x : X) :
    Spec.map ((Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x trivial ≫ X.residue x) =
      X.fromSpecResidueField x ≫ f := by
  have h1 : f = X.toSpecΓ ≫ Spec.map f.appTop ≫ Spec.map (Scheme.ΓSpecIso R).inv := by
    rw [← Scheme.toSpecΓ_naturality_assoc, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
      Iso.inv_hom_id, Spec.map_id, Category.comp_id]
  conv_rhs => rw [h1, Scheme.fromSpecResidueField, Category.assoc,
    Scheme.fromSpecStalk_toSpecΓ_assoc]
  simp only [Spec.map_comp, Category.assoc]

/-- Let `K` be an algebraically closed field, let `f : X ⟶ Spec K` be locally of finite type, and let `x` be a closed point of `X`. Then the map `K → Γ(X, ⊤) → 𝒪_{X,x} → κ(x)` is onto. -/
theorem surjective_residue_germ_appTop {X : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K]
    (f : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f] (x : X) (hx : IsClosed {x}) :
    Function.Surjective ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop ≫
      X.presheaf.germ ⊤ x trivial ≫ X.residue x) := by
  have h : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x trivial ≫
      X.residue x = (residueFieldIsoBase f x hx).inv :=
    Spec.map_injective ((SpecMap_residue_germ_appTop f x).trans
      (SpecMap_residueFieldIsoBase_inv f x hx).symm)
  rw [h]
  exact (ConcreteCategory.bijective_of_isIso (residueFieldIsoBase f x hx).inv).2

end AlgebraicGeometry
