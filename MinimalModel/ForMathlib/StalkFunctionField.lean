/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Stalks and the function field

Let `X` be an irreducible scheme, and let `x ⤳ y` be a specialization. This file shows that the map from the stalk at `y` to the stalk at `x` is compatible with the maps from the stalks to the function field (`AlgebraicGeometry.algebraMap_stalkSpecializes`). The map for `x ⤳ x` is the identity (`AlgebraicGeometry.stalkSpecializes_self_apply`). When `X` is integral, the map from a stalk to the function field is injective, so an element of a stalk is given by its image in the function field.

The file also shows that a monoid map to a group with zero sends the integer power of a unit to the integer power of its image (`map_units_val_zpow`).

These are general facts that are not in Mathlib. They can go upstream.
-/

universe u

open CategoryTheory

/-- A monoid map to a group with zero sends the integer power `u ^ n` of a unit to the power `f u ^ n`. -/
theorem map_units_val_zpow {R G F : Type*} [Monoid R] [GroupWithZero G] [FunLike F R G]
    [MonoidHomClass F R G] (f : F) (a : Rˣ) (n : ℤ) : f ↑(a ^ n) = f ↑a ^ n := by
  have h := congrArg Units.val (map_zpow (Units.map (f : R →* G)) a n)
  rwa [Units.val_zpow_eq_zpow_val, Units.coe_map, Units.coe_map] at h

namespace AlgebraicGeometry

/-- Let `x ⤳ y` be a specialization in an irreducible scheme `X`. Then the map from the stalk at `y` to the stalk at `x` is compatible with the maps from the stalks to the function field. -/
theorem algebraMap_stalkSpecializes {X : Scheme.{u}} [IrreducibleSpace X] {x y : X} (h : x ⤳ y)
    (s : X.presheaf.stalk y) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.stalkSpecializes h s) =
      algebraMap (X.presheaf.stalk y) X.functionField s := by
  change X.presheaf.stalkSpecializes _ (X.presheaf.stalkSpecializes h s) =
    X.presheaf.stalkSpecializes _ s
  rw [TopCat.Presheaf.stalkSpecializes_comp_apply]

/-- The map of stalks for the specialization `x ⤳ x` is the identity. -/
theorem stalkSpecializes_self_apply {X : Scheme.{u}} {x : X} (h : x ⤳ x) (s : X.presheaf.stalk x) :
    X.presheaf.stalkSpecializes h s = s := by
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

end AlgebraicGeometry
