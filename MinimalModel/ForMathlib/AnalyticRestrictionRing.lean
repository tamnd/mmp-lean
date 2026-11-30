/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
import Mathlib.Topology.Sheaves.Functors
import MinimalModel.ForMathlib.AnalyticSubset

/-!
# The sheaf of rings of locally analytic functions on a set

Let `𝕜` be a nontrivially normed field, let `E` be a normed space over `𝕜`, and let `A` be a set in `E`. The file `MinimalModel/ForMathlib/AnalyticSubset.lean` gives the sheaf of types `analyticRestrictionSheaf 𝕜 A` of the functions on `A` that are locally restrictions of analytic functions on open sets of `E`. This file makes it a sheaf of commutative rings, shows that its stalks are local rings, and makes `A` a locally ringed space. It follows the smooth case in Mathlib (`Mathlib/Geometry/Manifold/Sheaf/LocallyRingedSpace.lean`).

* `analyticRestrictionSheafCommRing 𝕜 A`: the sheaf of commutative rings. Its underlying sheaf of types is `analyticRestrictionSheaf 𝕜 A` (`analyticRestrictionSheafCommRing_forget`).
* `analyticRestrictionSheafCommRing.eval`: evaluation at `x` on the stalk at `x`, as a ring homomorphism to `𝕜`. `eval_germ` computes it on a germ.
* `analyticRestrictionSheafCommRing.isUnit_stalk_iff`: a germ at `x` is a unit exactly when its value at `x` is not zero. So the stalks are local rings (`isLocalRing_stalk`), and the maximal ideal is the kernel of `eval`.
* `analyticRestrictionSheafCommRing.germ_eq_of_forall` and `analyticRestrictionSheafCommRing.exists_forall_of_germ_eq`: two sections have the same germ at `x` exactly when they agree on an open neighbourhood of `x`.
* `analyticRestrictionLocallyRingedSpace 𝕜 A`: the set `A` with this sheaf, as a locally ringed space.
* `analyticRestrictionMap`: a map `φ : E → F` that is analytic on an open set `V ⊇ A` and maps `A` to a set `B` in `F` gives a map of locally ringed spaces from `A` to `B`. It pulls back a function `g` on `B` to `g ∘ φ`. Its stalk maps commute with evaluation (`analyticRestrictionPresheafedMap_stalkMap_eval`).

The field `𝕜` and the space `E` are in the same universe, because `CommRingCat` has one universe. For `𝕜 = ℂ` and `E = ℂⁿ` both are in `Type`.

These are general facts that are not in Mathlib. They can go upstream.
-/

open Set Filter Topology TopologicalSpace CategoryTheory Opposite

noncomputable section

universe u

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

variable (𝕜) (A : Set E)

/-- The sections of `analyticRestrictionSheaf 𝕜 A` over an open set form a commutative ring. -/
instance analyticRestrictionSheaf.instCommRing (U : (Opens (TopCat.of A))ᵒᵖ) :
    CommRing ((analyticRestrictionSheaf 𝕜 A).presheaf.obj U) :=
  (analyticRestrictionSubring 𝕜 A U.unop).toCommRing

/-- The restriction of sections as a ring homomorphism. -/
def analyticRestrictionSheaf.resRingHom {U V : (Opens (TopCat.of A))ᵒᵖ} (h : U ⟶ V) :
    (analyticRestrictionSheaf 𝕜 A).presheaf.obj U →+*
      (analyticRestrictionSheaf 𝕜 A).presheaf.obj V where
  toFun := (analyticRestrictionSheaf 𝕜 A).presheaf.map h
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The presheaf of commutative rings of locally analytic functions on `A`. -/
def analyticRestrictionPresheafCommRing : TopCat.Presheaf CommRingCat.{u} (TopCat.of A) where
  obj U := CommRingCat.of ((analyticRestrictionSheaf 𝕜 A).presheaf.obj U)
  map h := CommRingCat.ofHom (analyticRestrictionSheaf.resRingHom 𝕜 A h)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The sheaf of commutative rings of locally analytic functions on `A`. -/
def analyticRestrictionSheafCommRing : TopCat.Sheaf CommRingCat.{u} (TopCat.of A) where
  obj := analyticRestrictionPresheafCommRing 𝕜 A
  property := by
    rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat)]
    exact (analyticRestrictionSheaf 𝕜 A).property

/-- The underlying sheaf of types of `analyticRestrictionSheafCommRing 𝕜 A` is `analyticRestrictionSheaf 𝕜 A`. -/
theorem analyticRestrictionSheafCommRing_forget :
    (sheafCompose _ (forget CommRingCat.{u})).obj (analyticRestrictionSheafCommRing 𝕜 A) =
      analyticRestrictionSheaf 𝕜 A :=
  rfl

open CategoryTheory.Limits

namespace analyticRestrictionSheafCommRing

/-- Evaluation at a point of an open neighbourhood, as a ring homomorphism. -/
def evalAt (x : TopCat.of A) (U : OpenNhds x) :
    (analyticRestrictionPresheafCommRing 𝕜 A).obj (op U.1) ⟶ CommRingCat.of 𝕜 :=
  CommRingCat.ofHom
    { toFun := fun g => g.1 ⟨x, U.2⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }

/-- Evaluation at `x` on the stalk at `x`. -/
def evalHom (x : TopCat.of A) :
    (analyticRestrictionPresheafCommRing 𝕜 A).stalk x ⟶ CommRingCat.of 𝕜 := by
  refine colimit.desc _ ⟨_, ⟨fun U => evalAt 𝕜 A x U.unop, ?_⟩⟩
  intro U V i
  rfl

/-- Evaluation at `x` on the stalk at `x`, as a ring homomorphism. -/
def eval (x : TopCat.of A) : (analyticRestrictionPresheafCommRing 𝕜 A).stalk x →+* 𝕜 :=
  (evalHom 𝕜 A x).hom

variable {𝕜 A}

/-- The value at `x` of the germ at `x` of a section is the value of the section at `x`. -/
@[simp]
theorem eval_germ (U : Opens (TopCat.of A)) (x : TopCat.of A) (hx : x ∈ U)
    (f : (analyticRestrictionPresheafCommRing 𝕜 A).obj (op U)) :
    eval 𝕜 A x ((analyticRestrictionPresheafCommRing 𝕜 A).germ U x hx f) = f.1 ⟨x, hx⟩ := by
  show ((analyticRestrictionPresheafCommRing 𝕜 A).germ U x hx ≫ evalHom 𝕜 A x) f = _
  rw [TopCat.Presheaf.germ, evalHom]
  erw [colimit.ι_desc]
  rfl

/-- Evaluation at `x` on the stalk at `x` is surjective: the germ of a constant function takes its value. -/
theorem eval_surjective (x : TopCat.of A) : Function.Surjective (eval 𝕜 A x) := by
  intro c
  let s : (analyticRestrictionPresheafCommRing 𝕜 A).obj (op ⊤) :=
    ⟨fun _ => c, fun _ =>
      ⟨univ, isOpen_univ, mem_univ _, fun _ => c, analyticOnNhd_const, fun _ _ => rfl⟩⟩
  exact ⟨(analyticRestrictionPresheafCommRing 𝕜 A).germ ⊤ x trivial s, eval_germ _ _ _ _⟩

/-- The stalks are not the zero ring. -/
instance (x : TopCat.of A) : Nontrivial ((analyticRestrictionPresheafCommRing 𝕜 A).stalk x) :=
  (eval_surjective x).nontrivial

/-- A germ at `x` is a unit exactly when its value at `x` is not zero. -/
theorem isUnit_stalk_iff {x : TopCat.of A}
    (f : (analyticRestrictionPresheafCommRing 𝕜 A).stalk x) :
    IsUnit f ↔ eval 𝕜 A x f ≠ 0 := by
  constructor
  · intro hf
    exact (hf.map (eval 𝕜 A x)).ne_zero
  · intro hf
    let S := analyticRestrictionPresheafCommRing 𝕜 A
    obtain ⟨U, hxU, f, rfl⟩ := S.exists_germ_eq f
    rw [eval_germ] at hf
    obtain ⟨V, hV, hxV, F, hF, hfF⟩ := f.2 ⟨x, hxU⟩
    have hFx : F x.1 ≠ 0 := by rwa [← hfF ⟨x, hxU⟩ hxV]
    have hV' : IsOpen (V ∩ F ⁻¹' {0}ᶜ) :=
      hF.continuousOn.isOpen_inter_preimage hV isOpen_compl_singleton
    let W : Opens (TopCat.of A) :=
      U ⊓ ⟨Subtype.val ⁻¹' (V ∩ F ⁻¹' {0}ᶜ), isOpen_induced hV'⟩
    have hWU : W ≤ U := inf_le_left
    have hxW : x ∈ W := ⟨hxU, hxV, hFx⟩
    let g : S.obj (op W) := ⟨fun y => (F y.1.1)⁻¹, fun y =>
      ⟨V ∩ F ⁻¹' {0}ᶜ, hV', y.2.2, fun z => (F z)⁻¹, fun z hz => (hF z hz.1).inv hz.2,
        fun z _ => rfl⟩⟩
    have hfg : S.map (homOfLE hWU).op f * g = 1 := by
      apply Subtype.ext
      funext y
      show f.1 ⟨y.1, hWU y.2⟩ * (F y.1.1)⁻¹ = 1
      rw [hfF ⟨y.1, hWU y.2⟩ y.2.2.1]
      exact mul_inv_cancel₀ y.2.2.2
    rw [← S.germ_res_apply (homOfLE hWU) x hxW f]
    exact IsUnit.of_mul_eq_one (S.germ W x hxW g) (by rw [← map_mul, hfg, map_one])

/-- The stalks of the sheaf of locally analytic functions are local rings. -/
instance isLocalRing_stalk (x : TopCat.of A) :
    IsLocalRing ((analyticRestrictionPresheafCommRing 𝕜 A).stalk x) := by
  apply IsLocalRing.of_nonunits_add
  intro f g hf hg
  rw [mem_nonunits_iff, isUnit_stalk_iff, not_not] at hf hg ⊢
  rw [map_add, hf, hg, add_zero]

/-- Two sections have the same germ at `x` when they agree on an open neighbourhood `W` of `x`. -/
theorem germ_eq_of_forall {U U' W : Opens (TopCat.of A)} (hWU : W ≤ U) (hWU' : W ≤ U')
    {x : TopCat.of A} (hx : x ∈ W) (f : (analyticRestrictionPresheafCommRing 𝕜 A).obj (op U))
    (g : (analyticRestrictionPresheafCommRing 𝕜 A).obj (op U'))
    (h : ∀ y : W, f.1 ⟨y.1, hWU y.2⟩ = g.1 ⟨y.1, hWU' y.2⟩) :
    (analyticRestrictionPresheafCommRing 𝕜 A).germ U x (hWU hx) f =
      (analyticRestrictionPresheafCommRing 𝕜 A).germ U' x (hWU' hx) g :=
  TopCat.Presheaf.germ_ext _ W hx (homOfLE hWU) (homOfLE hWU') (Subtype.ext (funext h))

/-- Two sections with the same germ at `x` agree on an open neighbourhood of `x`. -/
theorem exists_forall_of_germ_eq {U U' : Opens (TopCat.of A)} {x : TopCat.of A} (hx : x ∈ U)
    (hx' : x ∈ U') (f : (analyticRestrictionPresheafCommRing 𝕜 A).obj (op U))
    (g : (analyticRestrictionPresheafCommRing 𝕜 A).obj (op U'))
    (h : (analyticRestrictionPresheafCommRing 𝕜 A).germ U x hx f =
      (analyticRestrictionPresheafCommRing 𝕜 A).germ U' x hx' g) :
    ∃ (W : Opens (TopCat.of A)) (_ : x ∈ W) (hWU : W ≤ U) (hWU' : W ≤ U'),
      ∀ y : W, f.1 ⟨y.1, hWU y.2⟩ = g.1 ⟨y.1, hWU' y.2⟩ := by
  obtain ⟨W, hxW, iU, iU', e⟩ := TopCat.Presheaf.germ_eq _ x hx hx' f g h
  exact ⟨W, hxW, iU.le, iU'.le, fun y => congr_fun (congrArg Subtype.val e) y⟩

end analyticRestrictionSheafCommRing

/-- The set `A` with the sheaf of locally analytic functions, as a locally ringed space. -/
def analyticRestrictionLocallyRingedSpace : AlgebraicGeometry.LocallyRingedSpace where
  carrier := TopCat.of A
  presheaf := analyticRestrictionPresheafCommRing 𝕜 A
  IsSheaf := (analyticRestrictionSheafCommRing 𝕜 A).property
  isLocalRing x := analyticRestrictionSheafCommRing.isLocalRing_stalk x

section Map

open AlgebraicGeometry

variable {𝕜 A} {F : Type u} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {B : Set F}
  {V : Set E} {φ : E → F}

/-- The continuous map `A → B` given by a map `φ` that is analytic on an open set `V ⊇ A` and maps `A` to `B`. -/
def analyticRestrictionBase (hφ : AnalyticOnNhd 𝕜 φ V) (hAV : A ⊆ V) (hmaps : MapsTo φ A B) :
    TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom
    ⟨fun a => ⟨φ a.1, hmaps a.2⟩, ((hφ.continuousOn.mono hAV).domRestrict).subtype_mk _⟩

/-- The pullback of locally analytic functions along `φ`. -/
def analyticRestrictionPullback (hV : IsOpen V) (hφ : AnalyticOnNhd 𝕜 φ V) (hAV : A ⊆ V)
    (hmaps : MapsTo φ A B) :
    analyticRestrictionPresheafCommRing 𝕜 B ⟶
      (analyticRestrictionBase hφ hAV hmaps) _* (analyticRestrictionPresheafCommRing 𝕜 A) where
  app W := CommRingCat.ofHom
    { toFun := fun g => ⟨fun y => g.1 ⟨analyticRestrictionBase hφ hAV hmaps y.1, y.2⟩,
        fun y => by
          obtain ⟨V', hV', hyV', G, hG, hgG⟩ :=
            g.2 ⟨analyticRestrictionBase hφ hAV hmaps y.1, y.2⟩
          refine ⟨V ∩ φ ⁻¹' V', hφ.continuousOn.isOpen_inter_preimage hV hV',
            ⟨hAV y.1.2, hyV'⟩, G ∘ φ, fun z hz => (hG (φ z) hz.2).comp (hφ z hz.1),
            fun z hz => ?_⟩
          exact hgG ⟨analyticRestrictionBase hφ hAV hmaps z.1, z.2⟩ hz.2⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }
  naturality _ _ _ := rfl

/-- The map of presheafed spaces given by `φ`. -/
def analyticRestrictionPresheafedMap (hV : IsOpen V) (hφ : AnalyticOnNhd 𝕜 φ V) (hAV : A ⊆ V)
    (hmaps : MapsTo φ A B) :
    (analyticRestrictionLocallyRingedSpace 𝕜 A).toPresheafedSpace ⟶
      (analyticRestrictionLocallyRingedSpace 𝕜 B).toPresheafedSpace where
  base := analyticRestrictionBase hφ hAV hmaps
  c := analyticRestrictionPullback hV hφ hAV hmaps

/-- The stalk maps of the map given by `φ` commute with evaluation. -/
theorem analyticRestrictionPresheafedMap_stalkMap_eval (hV : IsOpen V)
    (hφ : AnalyticOnNhd 𝕜 φ V) (hAV : A ⊆ V) (hmaps : MapsTo φ A B) (x : analyticRestrictionLocallyRingedSpace 𝕜 A) :
    (analyticRestrictionPresheafedMap hV hφ hAV hmaps).stalkMap x ≫
      analyticRestrictionSheafCommRing.evalHom 𝕜 A x =
      analyticRestrictionSheafCommRing.evalHom 𝕜 B
        (analyticRestrictionBase hφ hAV hmaps x) := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hxU
  erw [PresheafedSpace.stalkMap_germ_assoc]
  ext a
  refine Eq.trans ?_ (analyticRestrictionSheafCommRing.eval_germ (𝕜 := 𝕜) U _ hxU a).symm
  exact analyticRestrictionSheafCommRing.eval_germ _ _ _ _

/-- The map of locally ringed spaces `A ⟶ B` given by a map `φ` that is analytic on an open set `V ⊇ A` and maps `A` to `B`. -/
def analyticRestrictionMap (hV : IsOpen V) (hφ : AnalyticOnNhd 𝕜 φ V) (hAV : A ⊆ V)
    (hmaps : MapsTo φ A B) :
    analyticRestrictionLocallyRingedSpace 𝕜 A ⟶ analyticRestrictionLocallyRingedSpace 𝕜 B where
  __ := analyticRestrictionPresheafedMap hV hφ hAV hmaps
  prop x := by
    refine ⟨fun a ha => ?_⟩
    refine (analyticRestrictionSheafCommRing.isUnit_stalk_iff (𝕜 := 𝕜) (A := B) _).mpr ?_
    have h := (analyticRestrictionSheafCommRing.isUnit_stalk_iff (𝕜 := 𝕜) (A := A) _).mp ha
    have e :=
      congr($(analyticRestrictionPresheafedMap_stalkMap_eval hV hφ hAV hmaps x) a)
    exact e ▸ h

/-- The map of locally ringed spaces given by `φ` sends a point `a` of `A` to `φ a`. -/
@[simp]
theorem analyticRestrictionMap_base_apply (hV : IsOpen V) (hφ : AnalyticOnNhd 𝕜 φ V)
    (hAV : A ⊆ V) (hmaps : MapsTo φ A B) (a : analyticRestrictionLocallyRingedSpace 𝕜 A) :
    ((analyticRestrictionMap hV hφ hAV hmaps).base a).1 = φ a.1 :=
  rfl

end Map
