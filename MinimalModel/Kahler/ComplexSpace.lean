/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import MinimalModel.Kahler.LocalModel

/-!
# Reduced complex spaces

This file is the third part of layer 1 (complex spaces) of the vocabulary of route R9 (the Kähler setting). It defines reduced complex spaces as locally ringed spaces over `ℂ` that are locally isomorphic over `ℂ` to the local models of `MinimalModel/Kahler/LocalModel.lean`. This is how Mathlib defines schemes: locally ringed spaces that are locally isomorphic to affine schemes. It does not state S59 `KahlerThreefoldMMP` (Höring-Peternell).

A reduced complex space in the sense of Grauert-Remmert (Coherent analytic sheaves, Chapter 1) is a Hausdorff space with a sheaf of `ℂ`-algebras that is locally isomorphic, as a `ℂ`-ringed space, to a local model. The complex spaces of Höring-Peternell (Invent. Math. 203 (2016), Section 2) are reduced, so they are of this form.

The structure over `ℂ` is a map of locally ringed spaces to `Spec ℂ` (`ReducedComplexSpace.structureMap`). By the adjunction between global sections and `Spec` (`ΓSpec.locallyRingedSpaceAdjunction`), such a map is the same as a ring homomorphism from `ℂ` to the global sections. The structure over `ℂ` is needed: an isomorphism of locally ringed spaces need not respect the constants. For example, complex conjugation gives a second map to `Spec ℂ` on each local model (`MinimalModel/Fidelity/ComplexSpaces.lean`).

* `specComplex`: `Spec ℂ` as a locally ringed space.
* `constantsOver s U`: the constants on an open set `U` given by a map `s` to `Spec ℂ`.
* `ComplexLocalModel.structureMap`: the map of a local model to `Spec ℂ`. Its constants are the constant functions (`ComplexLocalModel.constantsOver_structureMap`).
* `ReducedComplexSpace`: a locally ringed space with a map to `Spec ℂ`, with a Hausdorff underlying space, such that each point has an open neighbourhood that is isomorphic over `ℂ` to a local model.
* The sections of the structure sheaf of a reduced complex space over each open set are a `ℂ`-algebra, and the restriction maps are maps of `ℂ`-algebras (`ReducedComplexSpace.resAlgHom`).
* `ReducedComplexSpace.Hom`: the holomorphic maps, that is, the maps of locally ringed spaces over `ℂ`. They make reduced complex spaces a category.
* `ComplexLocalModel.toReducedComplexSpace`: a local model is a reduced complex space. `ComplexLocalModel.toReducedComplexSpaceHom`: the map given by a holomorphic map of the ambient open sets is a holomorphic map.

The structure sheaf is not given as a sheaf with values in the category `CommAlgCat ℂ`, because Mathlib does not yet show that the forgetful functor of `CommAlgCat ℂ` preserves limits. The `ℂ`-algebra structures on the sections give the same information.

`MinimalModel/Kahler/ComplexSpacePoints.lean` gives the normal points, the regular points and the dimension of a reduced complex space.
-/

open Set TopologicalSpace CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace MinimalModel

/-- `Spec ℂ` as a locally ringed space. -/
abbrev specComplex : LocallyRingedSpace :=
  Spec.locallyRingedSpaceObj (CommRingCat.of ℂ)

/-- The constants on a locally ringed space `X` with a map `s` to `Spec ℂ`, as a ring homomorphism from `ℂ` to the global sections. -/
def globalConstantsOver {X : LocallyRingedSpace.{0}} (s : X ⟶ specComplex) :
    ℂ →+* X.presheaf.obj (op ⊤) :=
  (toSpecΓ (CommRingCat.of ℂ) ≫ s.c.app (op ⊤)).hom

/-- The constants on an open set `U` of a locally ringed space `X` with a map `s` to `Spec ℂ`. -/
def constantsOver {X : LocallyRingedSpace.{0}} (s : X ⟶ specComplex) (U : Opens X) :
    ℂ →+* X.presheaf.obj (op U) :=
  (X.presheaf.map (homOfLE le_top).op).hom.comp (globalConstantsOver s)

/-- Composing the map to `Spec ℂ` with the map given by a ring homomorphism `f : ℂ → ℂ` composes the constants with `f`. -/
theorem globalConstantsOver_comp {X : LocallyRingedSpace.{0}} (s : X ⟶ specComplex)
    (f : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ) (c : ℂ) :
    globalConstantsOver (s ≫ Spec.locallyRingedSpaceMap f) c = globalConstantsOver s (f c) := by
  have h := congr($(Spec_Γ_naturality f) c)
  simp only [globalConstantsOver]
  erw [LocallyRingedSpace.comp_c_app]
  rw [CommRingCat.comp_apply] at h
  change (s.c.app (op ⊤)).hom (((Spec.locallyRingedSpaceMap f).c.app (op ⊤)).hom
    ((toSpecΓ (CommRingCat.of ℂ)).hom c)) =
      (s.c.app (op ⊤)).hom ((toSpecΓ (CommRingCat.of ℂ)).hom (f c))
  exact congrArg (s.c.app (op ⊤)).hom h.symm

namespace ComplexLocalModel

variable {n : ℕ} (X : ComplexLocalModel n)

/-- The constant functions as sections of the structure sheaf of a local model. -/
def const (V : Opens (TopCat.of X.A)) : ℂ →+* X.toLocallyRingedSpace.presheaf.obj (op V) where
  toFun c := ⟨fun _ => c, fun _ =>
    ⟨univ, isOpen_univ, mem_univ _, fun _ => c, analyticOnNhd_const, fun _ _ => rfl⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The constant functions as a morphism of commutative rings to the global sections. -/
def constHom : CommRingCat.of ℂ ⟶ LocallyRingedSpace.Γ.obj (op X.toLocallyRingedSpace) :=
  ConcreteCategory.ofHom (C := CommRingCat) (X.const ⊤)

/-- The map of a local model to `Spec ℂ` given by the constant functions. -/
def structureMap : X.toLocallyRingedSpace ⟶ specComplex :=
  ΓSpec.locallyRingedSpaceAdjunction.homEquiv X.toLocallyRingedSpace (op (CommRingCat.of ℂ))
    (op X.constHom)

/-- The constants given by the structure map of a local model are the constant functions. -/
theorem constantsOver_structureMap (V : Opens (TopCat.of X.A)) :
    constantsOver X.structureMap V = X.const V := by
  have h := ΓSpec.toOpen_comp_locallyRingedSpaceAdjunction_homEquiv_app
    (X := X.toLocallyRingedSpace) (R := ℂ) (op X.constHom) (op ⊤)
  ext c
  have hg : globalConstantsOver X.structureMap c = X.const ⊤ c := congr($h c)
  change (X.toLocallyRingedSpace.presheaf.map (homOfLE le_top).op).hom
    (globalConstantsOver X.structureMap c) = _
  rw [hg]
  rfl

/-- The global constants given by the structure map of a local model are the constant functions. -/
theorem globalConstantsOver_structureMap (c : ℂ) :
    globalConstantsOver X.structureMap c = X.const ⊤ c :=
  congr($(ΓSpec.toOpen_comp_locallyRingedSpaceAdjunction_homEquiv_app
    (X := X.toLocallyRingedSpace) (R := ℂ) (op X.constHom) (op ⊤)) c)

end ComplexLocalModel

/-- A reduced complex space: a locally ringed space `X` with a map to `Spec ℂ`, with a Hausdorff underlying space, such that each point has an open neighbourhood `U` with an isomorphism over `ℂ` from `X` restricted to `U` to a local model. -/
structure ReducedComplexSpace where
  /-- The underlying locally ringed space. -/
  toLocallyRingedSpace : LocallyRingedSpace.{0}
  /-- The structure map to `Spec ℂ`. It gives the constants `ℂ` in the sections. -/
  structureMap : toLocallyRingedSpace ⟶ specComplex
  t2Space : T2Space toLocallyRingedSpace
  isLocallyModel : ∀ x : toLocallyRingedSpace, ∃ (U : Opens toLocallyRingedSpace) (_ : x ∈ U)
    (n : ℕ) (M : ComplexLocalModel n)
    (e : toLocallyRingedSpace.restrict U.isOpenEmbedding ≅ M.toLocallyRingedSpace),
    e.hom ≫ M.structureMap = toLocallyRingedSpace.ofRestrict U.isOpenEmbedding ≫ structureMap

namespace ReducedComplexSpace

variable (X : ReducedComplexSpace)

attribute [instance] ReducedComplexSpace.t2Space

/-- The sections of the structure sheaf of a reduced complex space over an open set form a `ℂ`-algebra. -/
instance (U : Opens X.toLocallyRingedSpace) :
    Algebra ℂ (X.toLocallyRingedSpace.presheaf.obj (op U)) :=
  (constantsOver X.structureMap U).toAlgebra

theorem algebraMap_eq (U : Opens X.toLocallyRingedSpace) :
    algebraMap ℂ (X.toLocallyRingedSpace.presheaf.obj (op U)) = constantsOver X.structureMap U :=
  rfl

/-- The restriction of sections as a homomorphism of `ℂ`-algebras. -/
def resAlgHom {U V : Opens X.toLocallyRingedSpace} (i : U ⟶ V) :
    X.toLocallyRingedSpace.presheaf.obj (op V) →ₐ[ℂ]
      X.toLocallyRingedSpace.presheaf.obj (op U) where
  toRingHom := (X.toLocallyRingedSpace.presheaf.map i.op).hom
  commutes' c := by
    have h : X.toLocallyRingedSpace.presheaf.map (homOfLE (le_top (a := V))).op ≫
        X.toLocallyRingedSpace.presheaf.map i.op =
        X.toLocallyRingedSpace.presheaf.map (homOfLE (le_top (a := U))).op := by
      rw [← Functor.map_comp]
      rfl
    change (X.toLocallyRingedSpace.presheaf.map i.op).hom
      ((constantsOver X.structureMap V) c) = (constantsOver X.structureMap U) c
    rw [constantsOver, constantsOver, RingHom.comp_apply, RingHom.comp_apply, ← h]
    rfl

/-- A holomorphic map of reduced complex spaces: a map of locally ringed spaces over `ℂ`. -/
@[ext]
structure Hom (X Y : ReducedComplexSpace) where
  /-- The map of locally ringed spaces. -/
  toHom : X.toLocallyRingedSpace ⟶ Y.toLocallyRingedSpace
  comp_structureMap : toHom ≫ Y.structureMap = X.structureMap

instance : Category ReducedComplexSpace where
  Hom := Hom
  id X := ⟨𝟙 _, Category.id_comp _⟩
  comp f g := ⟨f.toHom ≫ g.toHom, by
    rw [Category.assoc, g.comp_structureMap, f.comp_structureMap]⟩
  id_comp f := Hom.ext (Category.id_comp f.toHom)
  comp_id f := Hom.ext (Category.comp_id f.toHom)
  assoc f g h := Hom.ext (Category.assoc f.toHom g.toHom h.toHom)

end ReducedComplexSpace

namespace ComplexLocalModel

variable {n : ℕ} (X : ComplexLocalModel n)

/-- A local model is a reduced complex space. The open neighbourhood of each point is the whole space. -/
def toReducedComplexSpace : ReducedComplexSpace where
  toLocallyRingedSpace := X.toLocallyRingedSpace
  structureMap := X.structureMap
  t2Space := inferInstanceAs (T2Space X.A)
  isLocallyModel _ := ⟨⊤, trivial, n, X, X.toLocallyRingedSpace.restrictTopIso, rfl⟩

/-- In a local model as a reduced complex space, the `ℂ`-algebra structure on sections is given by the constant functions. -/
theorem algebraMap_toReducedComplexSpace
    (V : Opens X.toReducedComplexSpace.toLocallyRingedSpace) :
    algebraMap ℂ (X.toReducedComplexSpace.toLocallyRingedSpace.presheaf.obj (op V)) = X.const V :=
  X.constantsOver_structureMap V

/-- The map of locally ringed spaces given by a holomorphic map of the ambient open sets is a map over `ℂ`. -/
theorem map_comp_structureMap {m : ℕ} (Y : ComplexLocalModel m) {φ : (Fin n → ℂ) → Fin m → ℂ}
    (hφ : AnalyticOnNhd ℂ φ X.U) (hmaps : MapsTo φ X.A Y.A) :
    X.map Y hφ hmaps ≫ Y.structureMap = X.structureMap := by
  unfold structureMap
  refine (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_naturality_left _ _).symm.trans ?_
  congr 1

/-- The holomorphic map of reduced complex spaces given by a holomorphic map of the ambient open sets. -/
def toReducedComplexSpaceHom {m : ℕ} (Y : ComplexLocalModel m) {φ : (Fin n → ℂ) → Fin m → ℂ}
    (hφ : AnalyticOnNhd ℂ φ X.U) (hmaps : MapsTo φ X.A Y.A) :
    X.toReducedComplexSpace ⟶ Y.toReducedComplexSpace :=
  ⟨X.map Y hφ hmaps, X.map_comp_structureMap Y hφ hmaps⟩

end ComplexLocalModel

end MinimalModel
