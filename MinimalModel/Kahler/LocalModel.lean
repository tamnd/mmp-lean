/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import MinimalModel.ForMathlib.AnalyticSubset

/-!
# The local models of reduced complex spaces

This file is the first part of layer 1 (complex spaces) of the vocabulary of route R9 (the Kähler setting). It gives the local models of reduced complex spaces. It does not state S59 `KahlerThreefoldMMP` (Höring-Peternell), and it does not define complex spaces yet.

A local model of a reduced complex space is an analytic subset `A` of an open set `U` of `ℂⁿ`, with the sheaf of functions on `A` that are locally restrictions of holomorphic functions on open sets of `ℂⁿ` (Grauert-Remmert, Coherent analytic sheaves, Chapter 1). A reduced complex space is a ringed space over `ℂ` that is locally isomorphic to a local model. The complex spaces of Höring-Peternell (Invent. Math. 203 (2016), Section 2) are reduced, so they are of this form.

* `ComplexLocalModel n`: an open set `U` of `ℂⁿ` and an analytic subset `A` of `U` (`IsAnalyticSubset ℂ U A`, from `MinimalModel/ForMathlib/AnalyticSubset.lean`).
* `ComplexLocalModel.structureSheaf`: the sheaf on `A` of the functions that are locally restrictions of holomorphic functions, as a sheaf of types. `ComplexLocalModel.sectionsSubring` shows that its sections over an open set form a ring of functions.
* `ComplexLocalModel.isClosed`: the set `A` is closed in `U`.
* `ComplexLocalModel.ofZeroSet`: the common zero set of finitely many holomorphic functions on `U` is a local model.

By the theorem of Oka and Cartan, the structure sheaf is `𝒪_U / ℐ_A`, where `ℐ_A` is the sheaf of holomorphic functions that vanish on `A`. This file does not prove this, and it does not use it. The next steps of layer 1 are the structure sheaf as a sheaf of rings, the isomorphisms of local models, and the gluing of local models to reduced complex spaces.
-/

open Set TopologicalSpace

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

end ComplexLocalModel

end MinimalModel
