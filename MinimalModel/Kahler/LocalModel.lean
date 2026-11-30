/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import MinimalModel.ForMathlib.AnalyticRestrictionRing

/-!
# The local models of reduced complex spaces

This file is the first part of layer 1 (complex spaces) of the vocabulary of route R9 (the Kähler setting). It gives the local models of reduced complex spaces. It does not state S59 `KahlerThreefoldMMP` (Höring-Peternell), and it does not define complex spaces yet.

A local model of a reduced complex space is an analytic subset `A` of an open set `U` of `ℂⁿ`, with the sheaf of functions on `A` that are locally restrictions of holomorphic functions on open sets of `ℂⁿ` (Grauert-Remmert, Coherent analytic sheaves, Chapter 1). A reduced complex space is a ringed space over `ℂ` that is locally isomorphic to a local model. The complex spaces of Höring-Peternell (Invent. Math. 203 (2016), Section 2) are reduced, so they are of this form.

* `ComplexLocalModel n`: an open set `U` of `ℂⁿ` and an analytic subset `A` of `U` (`IsAnalyticSubset ℂ U A`, from `MinimalModel/ForMathlib/AnalyticSubset.lean`).
* `ComplexLocalModel.structureSheaf`: the sheaf on `A` of the functions that are locally restrictions of holomorphic functions, as a sheaf of types. `ComplexLocalModel.sectionsSubring` shows that its sections over an open set form a ring of functions.
* `ComplexLocalModel.isClosed`: the set `A` is closed in `U`.
* `ComplexLocalModel.ofZeroSet`: the common zero set of finitely many holomorphic functions on `U` is a local model. `ComplexLocalModel.ofOpen`: an open set of `ℂⁿ` is a local model.
* `ComplexLocalModel.structureSheafCommRing`: the structure sheaf as a sheaf of commutative rings (`MinimalModel/ForMathlib/AnalyticRestrictionRing.lean`).
* `ComplexLocalModel.toLocallyRingedSpace`: the local model as a locally ringed space. Its stalks are local rings, and a germ is a unit exactly when its value is not zero (`ComplexLocalModel.isUnit_germ_iff`).
* `ComplexLocalModel.map`: a map `φ : ℂⁿ → ℂᵐ` that is holomorphic on `U` and maps `A` into the set `A` of a second local model gives a map of locally ringed spaces. It pulls back a function `g` to `g ∘ φ`.

By the theorem of Oka and Cartan, the structure sheaf is `𝒪_U / ℐ_A`, where `ℐ_A` is the sheaf of holomorphic functions that vanish on `A`. This file does not prove this, and it does not use it. Each holomorphic map between local models is locally of the form `ComplexLocalModel.map`, but a global map need not extend to all of `U`. This file only gives the maps of this form. `MinimalModel/Kahler/ComplexSpace.lean` uses the local models to define reduced complex spaces: locally ringed spaces over `ℂ` that are locally isomorphic to local models.
-/

open Set TopologicalSpace CategoryTheory Opposite

noncomputable section

namespace MinimalModel

/-- A local model of a reduced complex space of embedding dimension `n`: an analytic subset `A` of an open set `U` of `ℂⁿ`. -/
structure ComplexLocalModel (n : ℕ) where
  /-- The open set of `ℂⁿ`. -/
  U : Set (Fin n → ℂ)
  isOpen : IsOpen U
  /-- The analytic subset of `U`. -/
  A : Set (Fin n → ℂ)
  isAnalyticSubset : IsAnalyticSubset ℂ U A

namespace ComplexLocalModel

variable {n : ℕ} (X : ComplexLocalModel n)

/-- The structure sheaf of the local model: the sheaf on `A` of the functions that are locally restrictions of holomorphic functions on open sets of `ℂⁿ`, as a sheaf of types. -/
def structureSheaf : TopCat.Sheaf (Type) (TopCat.of X.A) :=
  analyticRestrictionSheaf ℂ X.A

/-- The sections of the structure sheaf over an open set of `A` form a ring of functions. -/
def sectionsSubring (V : Opens (TopCat.of X.A)) : Subring (V → ℂ) :=
  analyticRestrictionSubring ℂ X.A V

/-- The set `A` of a local model is closed in `U`. -/
theorem isClosed : closure X.A ∩ X.U ⊆ X.A :=
  X.isAnalyticSubset.closure_inter_subset

/-- The common zero set of finitely many holomorphic functions on an open set `U` of `ℂⁿ` is a local model. -/
def ofZeroSet {U : Set (Fin n → ℂ)} (hU : IsOpen U) {ι : Type} [Finite ι] (f : ι → (Fin n → ℂ) → ℂ)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) : ComplexLocalModel n where
  U := U
  isOpen := hU
  A := {y ∈ U | ∀ i, f i y = 0}
  isAnalyticSubset := isAnalyticSubset_zeroSet hU hf

/-- A holomorphic function on `U` restricts to a section of the structure sheaf over each open set of `A`. -/
theorem restrict_mem_sectionsSubring {f : (Fin n → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f X.U)
    (V : Opens (TopCat.of X.A)) : (fun x : V => f x.1.1) ∈ X.sectionsSubring V :=
  analyticRestrictionLocal_restrict ℂ X.A X.isOpen X.isAnalyticSubset.subset hf V

/-- An open set `U` of `ℂⁿ` is a local model, with `A = U`. -/
def ofOpen {U : Set (Fin n → ℂ)} (hU : IsOpen U) : ComplexLocalModel n where
  U := U
  isOpen := hU
  A := U
  isAnalyticSubset := isAnalyticSubset_self hU

/-- The structure sheaf of the local model as a sheaf of commutative rings. -/
def structureSheafCommRing : TopCat.Sheaf CommRingCat (TopCat.of X.A) :=
  analyticRestrictionSheafCommRing ℂ X.A

/-- The local model as a locally ringed space: the set `A` with its structure sheaf. -/
def toLocallyRingedSpace : AlgebraicGeometry.LocallyRingedSpace :=
  analyticRestrictionLocallyRingedSpace ℂ X.A

/-- The germ at `x` of a section `f` of the structure sheaf is a unit exactly when `f x ≠ 0`. -/
theorem isUnit_germ_iff (V : Opens (TopCat.of X.A)) (x : X.A) (hx : x ∈ V)
    (f : X.toLocallyRingedSpace.presheaf.obj (op V)) :
    IsUnit (X.toLocallyRingedSpace.presheaf.germ V x hx f) ↔ f.1 ⟨x, hx⟩ ≠ 0 := by
  rw [← analyticRestrictionSheafCommRing.eval_germ (𝕜 := ℂ) (A := X.A) V x hx f]
  exact analyticRestrictionSheafCommRing.isUnit_stalk_iff _

/-- The map of locally ringed spaces between local models given by a map `φ : ℂⁿ → ℂᵐ` that is holomorphic on `U` and maps `A` to the set `A` of the target. It pulls back a function `g` to `g ∘ φ`. -/
def map {m : ℕ} (Y : ComplexLocalModel m) {φ : (Fin n → ℂ) → Fin m → ℂ}
    (hφ : AnalyticOnNhd ℂ φ X.U) (hmaps : MapsTo φ X.A Y.A) :
    X.toLocallyRingedSpace ⟶ Y.toLocallyRingedSpace :=
  analyticRestrictionMap X.isOpen hφ X.isAnalyticSubset.subset hmaps

/-- The map given by `φ` sends a point `a` of `A` to `φ a`. -/
@[simp]
theorem map_base_apply {m : ℕ} (Y : ComplexLocalModel m) {φ : (Fin n → ℂ) → Fin m → ℂ}
    (hφ : AnalyticOnNhd ℂ φ X.U) (hmaps : MapsTo φ X.A Y.A) (a : X.toLocallyRingedSpace) :
    ((X.map Y hφ hmaps).base a).1 = φ a.1 :=
  rfl

end ComplexLocalModel

end MinimalModel
