/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import MinimalModel.Kahler.ComplexRegularStalk
import MinimalModel.Kahler.HolomorphicSheaf

/-!
# Complex manifolds are reduced complex spaces

A complex manifold of dimension `m` is a Hausdorff space `M` with an atlas of charts to `ℂᵐ` whose transition maps are holomorphic. In Mathlib this is `[ChartedSpace (Fin m → ℂ) M] [IsManifold 𝓘(ℂ, Fin m → ℂ) ω M]`. This file shows that such an `M`, with its sheaf of holomorphic functions (`MinimalModel/Kahler/HolomorphicSheaf.lean`), is a reduced complex space in the sense of `MinimalModel/Kahler/ComplexSpace.lean`. This is step P3b of the plan `docs/fidelity/S59-instance.md`.

* `contMDiffStructureMap IM n M`: the map to `Spec ℂ` of a manifold over `ℂ` with its sheaf of `C^n` functions, given by the constant functions. A `C^n` map of manifolds is a map over `ℂ` (`contMDiffLocallyRingedSpaceMap_comp_structureMap`).
* `contMDiff_iff_analyticRestrictionLocal`: on an open set `V` of `ℂᵐ`, a function is `C^ω` exactly when it is locally the restriction of a holomorphic function. So the open set `V` with its sheaf of `C^ω` functions is isomorphic over `ℂ` to the local model `ComplexLocalModel.ofOpen` (`openIso`, `openIso_hom_comp_structureMap`).
* `chartDiffeomorph x`: the chart at `x` is a `C^ω` diffeomorphism from its source to its target.
* `ComplexManifold.toReducedComplexSpace M`: the complex manifold `M` as a reduced complex space. Near each point it is isomorphic over `ℂ` to the local model given by the target of the chart at that point (`ComplexManifold.chartIso`).
* `ComplexManifold.isRegularAt`, `ComplexManifold.dimAt`, `ComplexManifold.isNormal`: so each point is regular, the dimension at each point is `m`, and `M` is normal with unique factorization local rings, by `MinimalModel/Kahler/ComplexRegularStalk.lean` (step P5 of the plan).

Step P3c applies this to the complex torus `ℂⁿ / ℤ[i]ⁿ` of `MinimalModel/Kahler/ComplexTorus.lean`.
-/

open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry

open scoped ContDiff Manifold

noncomputable section

-- As in `MinimalModel/Kahler/HolomorphicSheaf.lean`: the sections of the sheaves are
-- `C^n` maps only up to unfolding of the types.
set_option backward.isDefEq.respectTransparency.types false

namespace MinimalModel

section StructureMap

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℂ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℂ EM HM) (n : WithTop ℕ∞)
  (M : Type) [TopologicalSpace M] [ChartedSpace HM M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℂ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℂ EN HN}
  {N : Type} [TopologicalSpace N] [ChartedSpace HN N]

/-- The constant functions as sections of the sheaf of `C^n` functions over an open set. -/
def contMDiffConst (U : Opens M) :
    ℂ →+* (contMDiffLocallyRingedSpace IM n M).presheaf.obj (op U) where
  toFun c := (⟨fun _ => c, contMDiff_const⟩ : C^n⟮IM, U; 𝓘(ℂ), ℂ⟯)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The constant functions as a morphism of commutative rings to the global sections. -/
def contMDiffConstHom :
    CommRingCat.of ℂ ⟶ LocallyRingedSpace.Γ.obj (op (contMDiffLocallyRingedSpace IM n M)) :=
  ConcreteCategory.ofHom (C := CommRingCat) (contMDiffConst IM n M ⊤)

/-- The map to `Spec ℂ` of a manifold over `ℂ` with its sheaf of `C^n` functions, given by the constant functions. -/
def contMDiffStructureMap : contMDiffLocallyRingedSpace IM n M ⟶ specComplex :=
  ΓSpec.locallyRingedSpaceAdjunction.homEquiv (contMDiffLocallyRingedSpace IM n M)
    (op (CommRingCat.of ℂ)) (op (contMDiffConstHom IM n M))

variable {IM n M}

/-- The map of locally ringed spaces given by a `C^n` map of manifolds is a map over `ℂ`. -/
theorem contMDiffLocallyRingedSpaceMap_comp_structureMap (f : M → N) (hf : ContMDiff IM IN n f) :
    contMDiffLocallyRingedSpaceMap f hf ≫ contMDiffStructureMap IN n N =
      contMDiffStructureMap IM n M := by
  unfold contMDiffStructureMap
  refine (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_naturality_left _ _).symm.trans ?_
  congr 1

/-- The isomorphism of locally ringed spaces given by a `C^n` diffeomorphism is an isomorphism over `ℂ`. -/
theorem _root_.Diffeomorph.contMDiffLocallyRingedSpaceIso_hom_comp_structureMap
    (e : Diffeomorph IM IN M N n) :
    e.contMDiffLocallyRingedSpaceIso.hom ≫ contMDiffStructureMap IN n N =
      contMDiffStructureMap IM n M :=
  contMDiffLocallyRingedSpaceMap_comp_structureMap _ _

/-- The isomorphism `contMDiffRestrictIso` is an isomorphism over `ℂ`. -/
theorem contMDiffRestrictIso_hom_comp_structureMap (U : Opens M) :
    (contMDiffRestrictIso IM n U).hom ≫ contMDiffStructureMap IM n U =
      (contMDiffLocallyRingedSpace IM n M).ofRestrict U.isOpenEmbedding ≫
        contMDiffStructureMap IM n M := by
  rw [← contMDiffRestrictIso_hom_comp, Category.assoc,
    contMDiffLocallyRingedSpaceMap_comp_structureMap]

end StructureMap

section Open

variable {m : ℕ} (V : Opens (Fin m → ℂ))

/-- On an open set `V` of `ℂᵐ`, a function on an open set `W` of `V` is `C^ω` exactly when it is locally the restriction of a holomorphic function. -/
theorem contMDiff_iff_analyticRestrictionLocal (W : Opens (TopCat.of V)) (g : W → ℂ) :
    ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) ω g ↔ (analyticRestrictionLocal ℂ (V : Set (Fin m → ℂ))).pred g := by
  constructor
  · intro h x
    let ι : W → Fin m → ℂ := fun y => y.1.1
    have hι : Function.Injective ι := fun a b hab => Subtype.ext (Subtype.ext hab)
    let G : (Fin m → ℂ) → ℂ := Function.extend ι g 0
    have hg : ∀ y, g y = G (ι y) := fun y => (hι.extend_apply g 0 y).symm
    have h1 : ContMDiffAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) ω (fun y : W => (fun z : V => G z.1) y) x := by
      have : (fun y : W => (fun z : V => G z.1) y) = g := funext fun y => (hg y).symm
      rw [this]
      exact h x
    have h2 : ContMDiffAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) ω G x.1.1 :=
      (contMDiffAt_subtype_iff (U := V) (f := G)).1
        ((contMDiffAt_subtype_iff (U := W) (f := fun z : V => G z.1)).1 h1)
    have h3 : AnalyticAt ℂ G x.1.1 := (contMDiffAt_iff_contDiffAt.1 h2).analyticAt
    exact ⟨{y | AnalyticAt ℂ G y}, isOpen_analyticAt ℂ G, h3, G, fun y hy => hy,
      fun y _ => hg y⟩
  · intro h x
    obtain ⟨V', hV', hxV', f, hf, hgf⟩ := h x
    have h0 : ContMDiffAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) ω f x.1.1 :=
      contMDiffAt_iff_contDiffAt.2 (hf _ hxV').contDiffAt
    have h1 : ContMDiffAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) ω (fun y : W => (fun z : V => f z.1) y) x :=
      (contMDiffAt_subtype_iff (U := W) (f := fun z : V => f z.1)).2
        ((contMDiffAt_subtype_iff (U := V) (f := f)).2 h0)
    refine h1.congr_of_eventuallyEq ?_
    have hc : Continuous fun y : W => y.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    exact Filter.eventually_of_mem ((hV'.preimage hc).mem_nhds hxV') fun y hy => hgf y hy

/-- The sections of the sheaf of `C^ω` functions on an open set `V` of `ℂᵐ` are the sections of the structure sheaf of the local model `ComplexLocalModel.ofOpen`. -/
def openSectionsEquiv (W : Opens (TopCat.of V)) :
    (contMDiffLocallyRingedSpace 𝓘(ℂ, Fin m → ℂ) ω V).presheaf.obj (op W) ≃+*
      (ComplexLocalModel.ofOpen V.isOpen).toLocallyRingedSpace.presheaf.obj (op W) where
  toFun g := ⟨g.1, (contMDiff_iff_analyticRestrictionLocal V W g.1).1 g.2⟩
  invFun g := (⟨g.1, (contMDiff_iff_analyticRestrictionLocal V W g.1).2 g.2⟩ :
    C^ω⟮𝓘(ℂ, Fin m → ℂ), W; 𝓘(ℂ), ℂ⟯)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- An open set `V` of `ℂᵐ` with its sheaf of `C^ω` functions is isomorphic to the local model `ComplexLocalModel.ofOpen`. The map of spaces is the identity. -/
def openIso :
    contMDiffLocallyRingedSpace 𝓘(ℂ, Fin m → ℂ) ω V ≅
      (ComplexLocalModel.ofOpen V.isOpen).toLocallyRingedSpace :=
  LocallyRingedSpace.isoOfSheafedSpaceIso <| SheafedSpace.isoMk <|
    PresheafedSpace.isoOfComponents (Iso.refl _)
      (NatIso.ofComponents (fun W => (openSectionsEquiv V W.unop).toCommRingCatIso)
        fun _ => rfl)

/-- The isomorphism `openIso` is an isomorphism over `ℂ`. -/
theorem openIso_hom_comp_structureMap :
    (openIso V).hom ≫ (ComplexLocalModel.ofOpen V.isOpen).structureMap =
      contMDiffStructureMap 𝓘(ℂ, Fin m → ℂ) ω V := by
  unfold ComplexLocalModel.structureMap contMDiffStructureMap
  refine (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_naturality_left _ _).symm.trans ?_
  congr 1

end Open

section Chart

variable (M : Type) [TopologicalSpace M] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E M]

/-- The source of the chart at `x`, as an open set. -/
def chartSource (x : M) : Opens M :=
  ⟨(chartAt E x).source, (chartAt E x).open_source⟩

/-- The target of the chart at `x`, as an open set of the model space. -/
def chartTarget (x : M) : Opens E :=
  ⟨(chartAt E x).target, (chartAt E x).open_target⟩

variable {M} [IsManifold 𝓘(ℂ, E) ω M]

/-- The chart at `x` is a `C^ω` diffeomorphism from its source to its target. -/
def chartDiffeomorph (x : M) :
    Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ↥(chartSource (E := E) M x) ↥(chartTarget (E := E) M x)
      ω where
  toEquiv := (chartAt E x).toHomeomorphSourceTarget.toEquiv
  contMDiff_toFun := by
    refine (contMDiff_subtypeVal_comp_iff _ _).1 fun y => ?_
    have h : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (chartAt E x) y.1 :=
      (contMDiffOn_chart (I := 𝓘(ℂ, E)) (n := ω) (x := x)).contMDiffAt
        ((chartAt E x).open_source.mem_nhds y.2)
    exact (contMDiffAt_subtype_iff (U := chartSource (E := E) M x) (f := chartAt E x)).2 h
  contMDiff_invFun := by
    refine (contMDiff_subtypeVal_comp_iff _ _).1 fun y => ?_
    have h : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (chartAt E x).symm y.1 :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (n := ω) (x := x)).contMDiffAt
        ((chartAt E x).open_target.mem_nhds y.2)
    exact (contMDiffAt_subtype_iff (U := chartTarget (E := E) M x) (f := (chartAt E x).symm)).2 h

end Chart

section Manifold

variable {m : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (Fin m → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin m → ℂ) ω M]

/-- The chart at `x` as an isomorphism from the open submanifold given by its source to the local model given by its target. -/
def ComplexManifold.chartIso (x : M) :
    (contMDiffLocallyRingedSpace 𝓘(ℂ, Fin m → ℂ) ω M).restrict
        (chartSource (E := Fin m → ℂ) M x).isOpenEmbedding ≅
      (ComplexLocalModel.ofOpen (chartTarget (E := Fin m → ℂ) M x).isOpen).toLocallyRingedSpace :=
  contMDiffRestrictIso 𝓘(ℂ, Fin m → ℂ) ω (chartSource (E := Fin m → ℂ) M x) ≪≫
    (chartDiffeomorph (E := Fin m → ℂ) x).contMDiffLocallyRingedSpaceIso ≪≫
      openIso (chartTarget (E := Fin m → ℂ) M x)

/-- The isomorphism `ComplexManifold.chartIso M x` is an isomorphism over `ℂ`. -/
theorem ComplexManifold.chartIso_hom_comp_structureMap (x : M) :
    (ComplexManifold.chartIso M x).hom ≫
        (ComplexLocalModel.ofOpen (chartTarget (E := Fin m → ℂ) M x).isOpen).structureMap =
      (contMDiffLocallyRingedSpace 𝓘(ℂ, Fin m → ℂ) ω M).ofRestrict
          (chartSource (E := Fin m → ℂ) M x).isOpenEmbedding ≫
        contMDiffStructureMap 𝓘(ℂ, Fin m → ℂ) ω M := by
  simp only [ComplexManifold.chartIso, Iso.trans_hom, Category.assoc,
    openIso_hom_comp_structureMap,
    Diffeomorph.contMDiffLocallyRingedSpaceIso_hom_comp_structureMap,
    contMDiffRestrictIso_hom_comp_structureMap]

variable [T2Space M]

/-- A complex manifold, with its sheaf of holomorphic functions, is a reduced complex space. Near each point `x` it is isomorphic over `ℂ` to the local model given by the target of the chart at `x` (`ComplexManifold.chartIso`). Since `m` is not determined by `M` during elaboration, write `ComplexManifold.toReducedComplexSpace (m := m) M`. -/
def ComplexManifold.toReducedComplexSpace : ReducedComplexSpace where
  toLocallyRingedSpace := contMDiffLocallyRingedSpace 𝓘(ℂ, Fin m → ℂ) ω M
  structureMap := contMDiffStructureMap 𝓘(ℂ, Fin m → ℂ) ω M
  t2Space := inferInstanceAs (T2Space M)
  isLocallyModel (x : M) :=
    ⟨chartSource (E := Fin m → ℂ) M x, mem_chart_source (Fin m → ℂ) x, m,
      ComplexLocalModel.ofOpen (chartTarget (E := Fin m → ℂ) M x).isOpen,
      ComplexManifold.chartIso M x, ComplexManifold.chartIso_hom_comp_structureMap M x⟩

/-- The underlying locally ringed space of `ComplexManifold.toReducedComplexSpace M` is `M` with its sheaf of holomorphic functions. -/
theorem ComplexManifold.toReducedComplexSpace_toLocallyRingedSpace :
    (ComplexManifold.toReducedComplexSpace (m := m) M).toLocallyRingedSpace =
      contMDiffLocallyRingedSpace 𝓘(ℂ, Fin m → ℂ) ω M :=
  rfl

/-- Each point of a complex manifold of dimension `m` is a regular point: the chart at `x` is an isomorphism over `ℂ` from a neighbourhood of `x` to an open set of `ℂᵐ`. -/
theorem ComplexManifold.isRegularAt (x : M) :
    (ComplexManifold.toReducedComplexSpace (m := m) M).IsRegularAt x :=
  ⟨chartSource (E := Fin m → ℂ) M x, mem_chart_source (Fin m → ℂ) x, m, _,
    (chartTarget (E := Fin m → ℂ) M x).isOpen, ComplexManifold.chartIso M x,
    ComplexManifold.chartIso_hom_comp_structureMap M x⟩

/-- A complex manifold of dimension `m` has dimension `m` at each point. -/
theorem ComplexManifold.dimAt (x : M) :
    (ComplexManifold.toReducedComplexSpace (m := m) M).dimAt x = m :=
  ReducedComplexSpace.dimAt_eq_of_iso (X := ComplexManifold.toReducedComplexSpace (m := m) M)
    (U := chartSource (E := Fin m → ℂ) M x) (mem_chart_source (Fin m → ℂ) x) (chartTarget (E := Fin m → ℂ) M x).isOpen
    (ComplexManifold.chartIso M x)

/-- A complex manifold is normal: each local ring is an integrally closed domain. -/
theorem ComplexManifold.isNormal : (ComplexManifold.toReducedComplexSpace (m := m) M).IsNormal :=
  ReducedComplexSpace.isNormal_of_forall_isRegularAt (ComplexManifold.isRegularAt M)

/-- The local rings of a complex manifold are unique factorization domains. -/
theorem ComplexManifold.uniqueFactorizationMonoid_stalk (x : M) :
    UniqueFactorizationMonoid
      ((ComplexManifold.toReducedComplexSpace (m := m) M).toLocallyRingedSpace.presheaf.stalk x) :=
  (ComplexManifold.isRegularAt M x).uniqueFactorizationMonoid

end Manifold

end MinimalModel
