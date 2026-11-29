/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Stalks along an open immersion

An open immersion `f : Y ⟶ X` gives an isomorphism of the stalk of `X` at `f y` with the stalk of `Y` at `y`. This file uses it to move the property "integrally closed" from the stalks of `Y` to the stalks of `X` (`AlgebraicGeometry.isIntegrallyClosed_stalk_of_isOpenImmersion`). With an open cover, this shows that a scheme is normal when the schemes of the cover are normal.

This is a general fact that is not in Mathlib. It can go upstream.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- The ring isomorphism from the stalk of `X` at `f y` to the stalk of `Y` at `y`, for an open immersion `f : Y ⟶ X`. -/
noncomputable def stalkRingEquivOfIsOpenImmersion {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    (y : Y) : X.presheaf.stalk (f y) ≃+* Y.presheaf.stalk y :=
  (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv

/-- Let `f : Y ⟶ X` be an open immersion. If the stalk of `Y` at `y` is integrally closed, then the stalk of `X` at `f y` is integrally closed. -/
theorem isIntegrallyClosed_stalk_of_isOpenImmersion {X Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] (y : Y) [IsIntegrallyClosed (Y.presheaf.stalk y)] :
    IsIntegrallyClosed (X.presheaf.stalk (f y)) :=
  IsIntegrallyClosed.of_equiv (stalkRingEquivOfIsOpenImmersion f y).symm

end AlgebraicGeometry
