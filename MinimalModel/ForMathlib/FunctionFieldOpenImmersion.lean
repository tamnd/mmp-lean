/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.AlgebraicGeometry.ResidueField
import MinimalModel.ForMathlib.OpenImmersionStalk
import MinimalModel.ForMathlib.ValuationDVR

/-!
# Function fields along an open immersion

Let `f : Y ⟶ X` be an open immersion of irreducible schemes. Then `f` sends the generic point of `Y` to the generic point of `X`, so the map of stalks at the generic point is an isomorphism of function fields (`AlgebraicGeometry.functionFieldEquivOfIsOpenImmersion`). This file shows these facts:

* The isomorphism is compatible with the maps from the stalks to the function fields (`AlgebraicGeometry.functionFieldEquivOfIsOpenImmersion_algebraMap`).
* The isomorphism sends the germ of a section to the germ of its pull back (`AlgebraicGeometry.functionFieldEquivOfIsOpenImmersion_germ`).
* The isomorphism of a composition is the composition of the isomorphisms (`AlgebraicGeometry.functionFieldEquivOfIsOpenImmersion_comp`).
* The order of vanishing at a point of coheight one does not change along `f` when the stalks are discrete valuation rings (`AlgebraicGeometry.ord_isOpenImmersion`).

The file also gives the isomorphism of the function field of an integral scheme with the residue field at the generic point (`AlgebraicGeometry.functionFieldEquivResidueField`).

These are general facts that are not in Mathlib. They can go upstream.
-/

universe u

open CategoryTheory Order

namespace AlgebraicGeometry

section OpenImmersion

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] [IrreducibleSpace X]
  [IrreducibleSpace Y]

/-- The isomorphism of function fields given by an open immersion `f : Y ⟶ X` of irreducible schemes. It is the map of stalks at the generic point of `Y`. -/
noncomputable def functionFieldEquivOfIsOpenImmersion : X.functionField ≃+* Y.functionField :=
  (X.presheaf.stalkCongr
      (.of_eq (genericPoint_eq_of_isOpenImmersion f))).symm.commRingCatIsoToRingEquiv.trans
    (stalkRingEquivOfIsOpenImmersion f (genericPoint Y))

/-- The isomorphism `functionFieldEquivOfIsOpenImmersion f` is compatible with the maps from the stalks to the function fields. -/
theorem functionFieldEquivOfIsOpenImmersion_algebraMap (y : Y) (s : X.presheaf.stalk (f y)) :
    functionFieldEquivOfIsOpenImmersion f (algebraMap (X.presheaf.stalk (f y)) X.functionField s) =
      algebraMap (Y.presheaf.stalk y) Y.functionField (stalkRingEquivOfIsOpenImmersion f y s) := by
  have h3 : genericPoint Y ⤳ y := (genericPoint_spec Y).specializes trivial
  have h1 : f (genericPoint Y) ⤳ genericPoint X :=
    (Inseparable.of_eq (genericPoint_eq_of_isOpenImmersion f)).specializes
  have h2 : genericPoint X ⤳ f y := (genericPoint_spec X).specializes trivial
  change f.stalkMap (genericPoint Y) (X.presheaf.stalkSpecializes h1
      (X.presheaf.stalkSpecializes h2 s)) = Y.presheaf.stalkSpecializes h3 (f.stalkMap y s)
  rw [TopCat.Presheaf.stalkSpecializes_comp_apply]
  exact f.stalkSpecializes_stalkMap_apply (genericPoint Y) y h3 s

/-- The isomorphism `functionFieldEquivOfIsOpenImmersion f` sends the germ of a section `s` over `U` to the germ of the pull back of `s` by `f`. -/
theorem functionFieldEquivOfIsOpenImmersion_germ (U : X.Opens) (hU : genericPoint X ∈ U)
    (hU' : genericPoint Y ∈ f ⁻¹ᵁ U) (s : Γ(X, U)) :
    functionFieldEquivOfIsOpenImmersion f (X.presheaf.germ U (genericPoint X) hU s) =
      Y.presheaf.germ (f ⁻¹ᵁ U) (genericPoint Y) hU' (f.app U s) := by
  have h1 : f (genericPoint Y) ⤳ genericPoint X :=
    (Inseparable.of_eq (genericPoint_eq_of_isOpenImmersion f)).specializes
  change f.stalkMap (genericPoint Y) (X.presheaf.stalkSpecializes h1
      (X.presheaf.germ U (genericPoint X) hU s)) = _
  rw [TopCat.Presheaf.germ_stalkSpecializes_apply]
  exact f.germ_stalkMap_apply U (genericPoint Y) hU' s

/-- The isomorphism `functionFieldEquivOfIsOpenImmersion f` sends the germ of a global section `s` to the germ of the pull back of `s` by `f`. -/
theorem functionFieldEquivOfIsOpenImmersion_germ_top (s : Γ(X, ⊤)) :
    functionFieldEquivOfIsOpenImmersion f (X.presheaf.germ ⊤ (genericPoint X) trivial s) =
      Y.presheaf.germ ⊤ (genericPoint Y) trivial (f.appTop s) :=
  functionFieldEquivOfIsOpenImmersion_germ f ⊤ trivial trivial s

/-- Equal open immersions give the same isomorphism of function fields. -/
theorem functionFieldEquivOfIsOpenImmersion_congr {f' : Y ⟶ X} [IsOpenImmersion f'] (h : f = f')
    (a : X.functionField) :
    functionFieldEquivOfIsOpenImmersion f a = functionFieldEquivOfIsOpenImmersion f' a := by
  subst h
  rfl

/-- The isomorphism of function fields of a composition is the composition of the isomorphisms. -/
theorem functionFieldEquivOfIsOpenImmersion_comp {Z : Scheme.{u}} (g : Z ⟶ Y) [IsOpenImmersion g]
    [IrreducibleSpace Z] (a : X.functionField) :
    functionFieldEquivOfIsOpenImmersion (g ≫ f) a =
      functionFieldEquivOfIsOpenImmersion g (functionFieldEquivOfIsOpenImmersion f a) := by
  have hg : g (genericPoint Z) ⤳ genericPoint Y :=
    (Inseparable.of_eq (genericPoint_eq_of_isOpenImmersion g)).specializes
  have hf : f (genericPoint Y) ⤳ genericPoint X :=
    (Inseparable.of_eq (genericPoint_eq_of_isOpenImmersion f)).specializes
  have hgf : f (g (genericPoint Z)) ⤳ genericPoint X :=
    (Inseparable.of_eq (genericPoint_eq_of_isOpenImmersion (g ≫ f))).specializes
  change (g ≫ f).stalkMap (genericPoint Z) (X.presheaf.stalkSpecializes hgf a) =
    g.stalkMap (genericPoint Z) (Y.presheaf.stalkSpecializes hg
      (f.stalkMap (genericPoint Y) (X.presheaf.stalkSpecializes hf a)))
  rw [← f.stalkSpecializes_stalkMap_apply (g (genericPoint Z)) (genericPoint Y) hg,
    TopCat.Presheaf.stalkSpecializes_comp_apply, Scheme.Hom.stalkMap_comp]
  rfl

end OpenImmersion

attribute [local instance] specializationOrder in
/-- An open immersion keeps the coheight of a point. -/
theorem coheight_isOpenImmersion {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] (y : Y) :
    coheight (f y) = coheight y :=
  Topology.IsOpenEmbedding.coheight_eq (x := y) f f.isOpenEmbedding

section Order

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] [IsIntegral X] [IsIntegral Y]
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

/-- Let `f : Y ⟶ X` be an open immersion of integral locally noetherian schemes. Let `y` be a point of coheight one such that the stalks at `y` and at `f y` are discrete valuation rings. Then the order of vanishing of a rational function `φ` at `f y` is the order of vanishing of its image at `y`. -/
theorem ord_isOpenImmersion (y : Y) (hy : coheight y = 1)
    [IsDiscreteValuationRing (Y.presheaf.stalk y)]
    [IsDiscreteValuationRing (X.presheaf.stalk (f y))] (φ : X.functionField) :
    Scheme.ord φ (f y) = Scheme.ord (functionFieldEquivOfIsOpenImmersion f φ) y := by
  have hfy : coheight (f y) = 1 := (coheight_isOpenImmersion f y).trans hy
  rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hfy, Scheme.ord_eq_ordHom_of_coheight_eq_one hy]
  congr 2
  change Ring.ordFrac (X.presheaf.stalk (f y)) φ =
    Ring.ordFrac (Y.presheaf.stalk y) (functionFieldEquivOfIsOpenImmersion f φ)
  exact (IsDiscreteValuationRing.ordFrac_ringEquiv (stalkRingEquivOfIsOpenImmersion f y)
    (functionFieldEquivOfIsOpenImmersion f)
    (functionFieldEquivOfIsOpenImmersion_algebraMap f y) φ).symm

end Order

section Residue

variable (X : Scheme.{u}) [IsIntegral X]

/-- The function field of an integral scheme is isomorphic to the residue field at the generic point. The map is the residue map of the stalk. -/
noncomputable def functionFieldEquivResidueField :
    X.functionField ≃+* X.residueField (genericPoint X) :=
  RingEquiv.ofBijective (X.residue (genericPoint X)).hom
    ⟨(X.residue (genericPoint X)).hom.injective, X.residue_surjective (genericPoint X)⟩

@[simp]
theorem functionFieldEquivResidueField_apply (a : X.functionField) :
    functionFieldEquivResidueField X a = X.residue (genericPoint X) a :=
  rfl

end Residue

end AlgebraicGeometry
