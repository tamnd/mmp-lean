/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.AnalyticStalkNoetherian
import MinimalModel.Kahler.ComplexSpace

/-!
# The local rings of a reduced complex space are noetherian

The local ring of a local model `A ⊆ U ⊆ ℂⁿ` at a point `a` is the ring of germs at `a` of the functions on `A` that are locally restrictions of holomorphic functions. It is a quotient of the ring `ℂ{z₁, …, zₙ}` of convergent power series: a series `f` goes to the germ of `z ↦ ∑ a_m (z - a) ^ m` (`analyticRestrictionSheafCommRing.ofConvergent`). So it is noetherian by the Rückert basis theorem. A reduced complex space is locally isomorphic to local models, so its local rings are noetherian too (Grauert-Remmert, Coherent analytic sheaves, Chapter 2).

* `ComplexLocalModel.isNoetherianRing_stalk`: the local rings of a local model are noetherian.
* `ReducedComplexSpace.isNoetherianRing_stalk`: the local rings of a reduced complex space are noetherian.

It does not state S59 `KahlerThreefoldMMP` (Höring-Peternell).
-/

open TopologicalSpace CategoryTheory AlgebraicGeometry

noncomputable section

namespace MinimalModel

/-- The local rings of a local model are noetherian. -/
instance ComplexLocalModel.isNoetherianRing_stalk {n : ℕ} (M : ComplexLocalModel n)
    (x : M.toLocallyRingedSpace) : IsNoetherianRing (M.toLocallyRingedSpace.presheaf.stalk x) :=
  analyticRestrictionSheafCommRing.isNoetherianRing_stalk (σ := Fin n) (A := M.A) x

/-- The local rings of a reduced complex space are noetherian. -/
instance ReducedComplexSpace.isNoetherianRing_stalk (X : ReducedComplexSpace)
    (x : X.toLocallyRingedSpace) : IsNoetherianRing (X.toLocallyRingedSpace.presheaf.stalk x) := by
  obtain ⟨U, hxU, n, M, e, -⟩ := X.isLocallyModel x
  let y : X.toLocallyRingedSpace.restrict U.isOpenEmbedding := ⟨x, hxU⟩
  have h1 : IsNoetherianRing
      ((X.toLocallyRingedSpace.restrict U.isOpenEmbedding).presheaf.stalk y) :=
    isNoetherianRing_of_ringEquiv _ (asIso (e.hom.stalkMap y)).commRingCatIsoToRingEquiv
  exact isNoetherianRing_of_ringEquiv _
    (X.toLocallyRingedSpace.restrictStalkIso U.isOpenEmbedding y).commRingCatIsoToRingEquiv

end MinimalModel
