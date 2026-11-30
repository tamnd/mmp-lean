/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.AnalyticSubsets
import MinimalModel.Kahler.ComplexSpace

/-!
# Fidelity: reduced complex spaces

Checks F2 and F3 of spec 06.3 for the reduced complex spaces in `MinimalModel/Kahler/ComplexSpace.lean`. This vocabulary does not state S59 `KahlerThreefoldMMP`, so these are checks of the vocabulary only.

* F2: the cusp `z₁² = z₀³` in `ℂ²` is a reduced complex space (`cuspComplexSpace`). It is singular at the origin.
* F2: in the cusp, the constant `c` of the `ℂ`-algebra of global sections is the constant function `c` (`cuspComplexSpace_algebraMap_apply`).
* F2: the normalization `t ↦ (t², t³)` of the cusp is a holomorphic map from the complex line to the cusp (`cuspNormalizationHom`).
* F3: complex conjugation gives a second map from a local model to `Spec ℂ` (`ComplexLocalModel.conjStructureMap`). It is not the structure map (`ComplexLocalModel.conjStructureMap_ne`), because it sends the constant `i` to the constant `-i`. So a map to `Spec ℂ` is extra data, and the definition of a reduced complex space must ask for it.
-/

open Set TopologicalSpace CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace MinimalModel

/-- The cusp `z₁² = z₀³` in `ℂ²`, as a reduced complex space. -/
def cuspComplexSpace : ReducedComplexSpace :=
  cuspLocalModel.toReducedComplexSpace

/-- The complex line `ℂ`, as a reduced complex space. -/
def complexLineComplexSpace : ReducedComplexSpace :=
  complexLineLocalModel.toReducedComplexSpace

/-- In the `ℂ`-algebra of global sections of the cusp, the constant `c` is the constant function `c`. -/
theorem cuspComplexSpace_algebraMap_apply (c : ℂ) (x : cuspLocalModel.A) :
    (algebraMap ℂ (cuspComplexSpace.toLocallyRingedSpace.presheaf.obj (op ⊤)) c).1 ⟨x, trivial⟩ =
      c := by
  have h := cuspLocalModel.algebraMap_toReducedComplexSpace ⊤
  exact congr(($h c).1 ⟨x, trivial⟩)

/-- The normalization `t ↦ (t², t³)` of the cusp, as a holomorphic map from the complex line to the cusp. -/
def cuspNormalizationHom : complexLineComplexSpace ⟶ cuspComplexSpace :=
  complexLineLocalModel.toReducedComplexSpaceHom cuspLocalModel (analyticOnNhd_cuspParam _)
    mapsTo_cuspParam

/-- The underlying map of locally ringed spaces of the holomorphic map `cuspNormalizationHom` is `cuspNormalization`. -/
theorem cuspNormalizationHom_toHom : cuspNormalizationHom.toHom = cuspNormalization :=
  rfl

namespace ComplexLocalModel

variable {n : ℕ} (X : ComplexLocalModel n)

/-- The structure map of a local model composed with complex conjugation on `Spec ℂ`. -/
def conjStructureMap : X.toLocallyRingedSpace ⟶ specComplex :=
  X.structureMap ≫ Spec.locallyRingedSpaceMap (CommRingCat.ofHom (starRingEnd ℂ))

/-- On a nonempty local model, the map to `Spec ℂ` given by complex conjugation is not the structure map. It sends the constant `i` to the constant `-i`. -/
theorem conjStructureMap_ne (x : X.A) : X.conjStructureMap ≠ X.structureMap := by
  intro h
  have h1 := congr(globalConstantsOver $h Complex.I)
  rw [conjStructureMap, globalConstantsOver_comp, X.globalConstantsOver_structureMap,
    X.globalConstantsOver_structureMap] at h1
  have h2 : (starRingEnd ℂ) Complex.I = Complex.I := congr($h1.1 ⟨x, trivial⟩)
  rw [Complex.conj_I, neg_eq_iff_add_eq_zero, ← two_mul, mul_eq_zero] at h2
  simp at h2

end ComplexLocalModel

end MinimalModel
