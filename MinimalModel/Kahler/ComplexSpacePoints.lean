/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.KrullDimension.Basic
import MinimalModel.Kahler.ComplexSpace

/-!
# Normal points, regular points and the dimension of a reduced complex space

This file is the fourth part of layer 1 (complex spaces) of the vocabulary of route R9 (the Kähler setting). It gives the local invariants of the reduced complex spaces of `MinimalModel/Kahler/ComplexSpace.lean`. It does not state S59 `KahlerThreefoldMMP` (Höring-Peternell). The models of S59 are normal complex spaces of dimension three, so S59 needs normal points and the dimension.

* `ReducedComplexSpace.IsNormalAt X x`: the point `x` is normal, that is, the local ring of `X` at `x` is an integrally closed domain (Grauert-Remmert, Coherent analytic sheaves, Chapter 6). `ReducedComplexSpace.IsNormal X`: each point is normal.
* `ReducedComplexSpace.IsRegularAt X x`: the point `x` is regular, that is, it has an open neighbourhood that is isomorphic over `ℂ` to an open set of `ℂⁿ` (Grauert-Remmert, Chapter 5). So near a regular point, `X` is a complex manifold. A point that is not regular is singular. `ComplexLocalModel.isRegularAt_ofOpen`: each point of an open set of `ℂⁿ` is regular.
* `ReducedComplexSpace.dimAt X x`: the dimension of `X` at `x`, the Krull dimension of the local ring at `x`. `ReducedComplexSpace.dim X`: the dimension of `X`, the supremum of the dimensions at the points.

Grauert and Remmert define the dimension at `x` by the analytic sets through `x`, and they show that it is the Krull dimension of the local ring (Chapter 5). This file uses the Krull dimension. The checks F2 are in `MinimalModel/Fidelity/ComplexSpacePoints.lean`: the complex line is normal and regular of dimension one, and the cusp is not normal at its singular point.
-/

open TopologicalSpace CategoryTheory AlgebraicGeometry

noncomputable section

namespace MinimalModel

namespace ReducedComplexSpace

variable (X : ReducedComplexSpace)

/-- The point `x` is normal: the local ring of `X` at `x` is an integrally closed domain. -/
def IsNormalAt (x : X.toLocallyRingedSpace) : Prop :=
  IsDomain (X.toLocallyRingedSpace.presheaf.stalk x) ∧
    IsIntegrallyClosed (X.toLocallyRingedSpace.presheaf.stalk x)

/-- The reduced complex space `X` is normal: each point is normal. -/
def IsNormal : Prop :=
  ∀ x, X.IsNormalAt x

/-- The point `x` is regular: it has an open neighbourhood that is isomorphic over `ℂ` to an open set of `ℂⁿ`. -/
def IsRegularAt (x : X.toLocallyRingedSpace) : Prop :=
  ∃ (U : Opens X.toLocallyRingedSpace) (_ : x ∈ U) (n : ℕ) (V : Set (Fin n → ℂ)) (hV : IsOpen V)
    (e : X.toLocallyRingedSpace.restrict U.isOpenEmbedding ≅
      (ComplexLocalModel.ofOpen hV).toLocallyRingedSpace),
    e.hom ≫ (ComplexLocalModel.ofOpen hV).structureMap =
      X.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding ≫ X.structureMap

/-- The dimension of `X` at `x`: the Krull dimension of the local ring of `X` at `x`. -/
def dimAt (x : X.toLocallyRingedSpace) : WithBot ℕ∞ :=
  ringKrullDim (X.toLocallyRingedSpace.presheaf.stalk x)

/-- The dimension of `X`: the supremum of the dimensions of `X` at its points. -/
def dim : WithBot ℕ∞ :=
  ⨆ x, X.dimAt x

end ReducedComplexSpace

namespace ComplexLocalModel

variable {n : ℕ} {V : Set (Fin n → ℂ)} (hV : IsOpen V)

/-- Each point of an open set of `ℂⁿ` is a regular point. -/
theorem isRegularAt_ofOpen (x : (ofOpen hV).toReducedComplexSpace.toLocallyRingedSpace) :
    (ofOpen hV).toReducedComplexSpace.IsRegularAt x :=
  ⟨⊤, trivial, n, V, hV, (ofOpen hV).toLocallyRingedSpace.restrictTopIso, rfl⟩

end ComplexLocalModel

end MinimalModel
