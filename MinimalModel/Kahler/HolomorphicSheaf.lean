/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Geometry.RingedSpace.OpenImmersion
import Mathlib.Topology.Sheaves.Functors

/-!
# The sheaf of holomorphic functions on a complex manifold

Mathlib makes a manifold a locally ringed space with the sheaf of `C^∞` functions (`Mathlib/Geometry/Manifold/Sheaf/Smooth.lean` and `Mathlib/Geometry/Manifold/Sheaf/LocallyRingedSpace.lean`). This file does the same for the sheaf of `C^n` functions, for any smoothness `n : WithTop ℕ∞`. For `n = ω` over `ℂ` the `C^ω` functions are the holomorphic functions: a function on an open set of `ℂᵐ` is `C^ω` there exactly when it is analytic there (`contDiffOn_omega_iff_analyticOn`). So with `n = ω` a complex manifold (a charted space on `ℂᵐ` with `IsManifold 𝓘(ℂ, ℂᵐ) ω M`, whose transition maps are holomorphic) becomes a locally ringed space with the sheaf of holomorphic functions. This is step P3a of the plan `docs/fidelity/S59-instance.md`.

* `contMDiffSheaf IM n M`: the sheaf of types of the `C^n` functions from open sets of `M` to `𝕜`.
* `contMDiffSheafCommRing IM n M`: the same sheaf as a sheaf of commutative rings.
* `contMDiffSheafCommRing.eval`: evaluation at `x` on the stalk at `x`, as a ring homomorphism to `𝕜`. `eval_germ` computes it on a germ.
* `contMDiffSheafCommRing.isUnit_stalk_iff`: a germ at `x` is a unit exactly when its value at `x` is not zero. So the stalks are local rings (`isLocalRing_stalk`).
* `contMDiffLocallyRingedSpace IM n M`: the manifold `M` with this sheaf, as a locally ringed space.
* `contMDiffLocallyRingedSpaceMap f hf`: a `C^n` map of manifolds gives a map of locally ringed spaces. It respects identities and compositions, and its stalk maps commute with evaluation.
* `Diffeomorph.contMDiffLocallyRingedSpaceIso`: a `C^n` diffeomorphism gives an isomorphism of locally ringed spaces.
* `contMDiffRestrictIso IM n U`: the restriction of `contMDiffLocallyRingedSpace IM n M` to an open set `U` is the locally ringed space of the manifold `U`.

The manifold `M` and the field `𝕜` are in the same universe, because `CommRingCat` has one universe. For `𝕜 = ℂ` both are in `Type`, as for the reduced complex spaces of `MinimalModel/Kahler/ComplexSpace.lean`.
-/

open Set Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry

open scoped ContDiff Manifold

noncomputable section

-- As in Mathlib's `Mathlib/Geometry/Manifold/Sheaf/Smooth.lean`: the sections of the sheaf are
-- `C^n` maps only up to unfolding of the types.
set_option backward.isDefEq.respectTransparency.types false

universe u

namespace MinimalModel

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners 𝕜 EM HM) (n : WithTop ℕ∞)
  (M : Type u) [TopologicalSpace M] [ChartedSpace HM M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN]
  {HN : Type*} [TopologicalSpace HN] (IN : ModelWithCorners 𝕜 EN HN)
  {N : Type u} [TopologicalSpace N] [ChartedSpace HN N]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  {HP : Type*} [TopologicalSpace HP] (IP : ModelWithCorners 𝕜 EP HP)
  {P : Type u} [TopologicalSpace P] [ChartedSpace HP P]

variable {IM IN n M} in
/-- A map to an open set `U` is `C^n` exactly when its composition with the inclusion of `U` is. Mathlib has this for `n = ∞` (`ContMDiff.subtypeVal_comp_iff`). -/
theorem contMDiff_subtypeVal_comp_iff {M' : Type*} [TopologicalSpace M'] [ChartedSpace HN M']
    (U : Opens M') (f : M → U) :
    ContMDiff IM IN n (Subtype.val ∘ f) ↔ ContMDiff IM IN n f :=
  forall_congr' fun x => ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff f univ x

section TypeCat

/-- The sheaf of `C^n` functions from open sets of `M` to `𝕜`, as a sheaf of types. -/
def contMDiffSheaf : TopCat.Sheaf (Type u) (TopCat.of M) :=
  (contDiffWithinAt_localInvariantProp (I := IM) (I' := 𝓘(𝕜)) n).sheaf M 𝕜

/-- The sections of `contMDiffSheaf IM n M` over `U` are the `C^n` maps from `U` to `𝕜`. -/
theorem contMDiffSheaf.obj_eq (U : (Opens (TopCat.of M))ᵒᵖ) :
    (contMDiffSheaf IM n M).presheaf.obj U = C^n⟮IM, (unop U : Opens M); 𝓘(𝕜), 𝕜⟯ :=
  rfl

variable {IM n M}

/-- A section of `contMDiffSheaf IM n M` is a `C^n` map. -/
theorem contMDiffSheaf.contMDiff_section {U : (Opens (TopCat.of M))ᵒᵖ}
    (f : (contMDiffSheaf IM n M).presheaf.obj U) : ContMDiff IM 𝓘(𝕜) n f.1 :=
  (contDiffWithinAt_localInvariantProp n).section_spec _ _ _ _

/-- A `C^n` map `f : M → P` gives a map of sheaves of types `𝒪_P ⟶ f_* 𝒪_M`, by composition with `f`. -/
def contMDiffSheafHom (f : M → P) (hf : ContMDiff IM IP n f) :
    contMDiffSheaf IP n P ⟶ (TopCat.Sheaf.pushforward _ (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
      (contMDiffSheaf IM n M) where
  hom.app U := TypeCat.ofHom fun g ↦ ⟨g.1 ∘ Set.restrictPreimage _ f, by
    apply ContMDiff.comp (I' := IP) (contMDiffSheaf.contMDiff_section g)
    rw [← contMDiff_subtypeVal_comp_iff]
    exact hf.comp contMDiff_subtype_val⟩

end TypeCat

section CommRing

/-- The sections of `contMDiffSheaf IM n M` over an open set form a commutative ring. -/
instance contMDiffSheaf.instCommRing (U : (Opens (TopCat.of M))ᵒᵖ) :
    CommRing ((contMDiffSheaf IM n M).presheaf.obj U) :=
  inferInstanceAs <| CommRing C^n⟮IM, (unop U : Opens M); 𝓘(𝕜), 𝕜⟯

/-- The presheaf of commutative rings of `C^n` functions from open sets of `M` to `𝕜`. -/
def contMDiffPresheafCommRing : TopCat.Presheaf CommRingCat.{u} (TopCat.of M) where
  obj U := CommRingCat.of ((contMDiffSheaf IM n M).presheaf.obj U)
  map h := CommRingCat.ofHom <|
    ContMDiffMap.restrictRingHom IM 𝓘(𝕜) 𝕜 <| CategoryTheory.leOfHom h.unop
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The sheaf of commutative rings of `C^n` functions from open sets of `M` to `𝕜`. -/
@[implicit_reducible]
def contMDiffSheafCommRing : TopCat.Sheaf CommRingCat.{u} (TopCat.of M) where
  obj := contMDiffPresheafCommRing IM n M
  property := by
    rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat)]
    exact (contMDiffSheaf IM n M).property

/-- The underlying sheaf of types of `contMDiffSheafCommRing IM n M` is `contMDiffSheaf IM n M`. -/
theorem contMDiffSheafCommRing_forget :
    (sheafCompose _ (forget CommRingCat.{u})).obj (contMDiffSheafCommRing IM n M) =
      contMDiffSheaf IM n M :=
  rfl

open CategoryTheory.Limits

namespace contMDiffSheafCommRing

/-- Evaluation at a point of an open neighbourhood, as a ring homomorphism. -/
def evalAt (x : TopCat.of M) (U : OpenNhds x) :
    (contMDiffSheafCommRing IM n M).presheaf.obj (op U.1) ⟶ CommRingCat.of 𝕜 :=
  CommRingCat.ofHom (ContMDiffMap.evalRingHom ⟨x, U.2⟩)

/-- Evaluation at `x` on the stalk at `x`, as a morphism of commutative rings. -/
def evalHom (x : TopCat.of M) :
    (contMDiffSheafCommRing IM n M).presheaf.stalk x ⟶ CommRingCat.of 𝕜 := by
  refine colimit.desc _ ⟨_, ⟨fun U ↦ ?_, ?_⟩⟩
  · exact evalAt IM n M x U.unop
  · intro U V i
    rfl

/-- Evaluation at `x` on the stalk at `x`, as a ring homomorphism. -/
def eval (x : M) : (contMDiffSheafCommRing IM n M).presheaf.stalk x →+* 𝕜 :=
  (evalHom IM n M x).hom

theorem ι_evalHom (x : TopCat.of M) (U) :
    colimit.ι ((OpenNhds.inclusion x).op ⋙ (contMDiffSheafCommRing IM n M).presheaf) U ≫
      evalHom IM n M x = evalAt IM n M x U.unop :=
  colimit.ι_desc _ _

variable {IM n M}

@[simp]
theorem evalHom_germ (U : Opens (TopCat.of M)) (x : M) (hx : x ∈ U)
    (f : (contMDiffSheafCommRing IM n M).presheaf.obj (op U)) :
    evalHom IM n M (x : TopCat.of M) ((contMDiffSheafCommRing IM n M).presheaf.germ U x hx f) =
      f.1 ⟨x, hx⟩ :=
  congr_arg (fun a ↦ a f) <| ι_evalHom IM n M x (op ⟨U, hx⟩)

@[simp]
theorem eval_germ (U : Opens (TopCat.of M)) (x : M) (hx : x ∈ U)
    (f : (contMDiffSheafCommRing IM n M).presheaf.obj (op U)) :
    eval IM n M x ((contMDiffSheafCommRing IM n M).presheaf.germ U x hx f) = f.1 ⟨x, hx⟩ :=
  evalHom_germ U x hx f

/-- A germ at `x` of a `C^n` function is a unit exactly when its value at `x` is not zero. -/
theorem isUnit_stalk_iff {x : M} (f : (contMDiffSheafCommRing IM n M).presheaf.stalk x) :
    IsUnit f ↔ f ∉ RingHom.ker (eval IM n M x) := by
  constructor
  · rintro ⟨⟨f, g, hf, hg⟩, rfl⟩ (h' : eval IM n M x f = 0)
    simpa [h'] using congr(eval IM n M x $hf)
  · let S := (contMDiffSheafCommRing IM n M).presheaf
    rintro (hf : _ ≠ 0)
    obtain ⟨U : Opens M, hxU, f : C^n⟮IM, U; 𝓘(𝕜), 𝕜⟯, rfl⟩ := S.exists_germ_eq f
    have hf' : f ⟨x, hxU⟩ ≠ 0 := by
      convert hf
      exact (eval_germ U x hxU f).symm
    have H : ∀ᶠ (z : U) in 𝓝 ⟨x, hxU⟩, f z ≠ 0 := f.2.continuous.continuousAt.eventually_ne hf'
    rw [eventually_nhds_iff] at H
    obtain ⟨V₀, hV₀f, hV₀, hxV₀⟩ := H
    let V : Opens M := ⟨Subtype.val '' V₀, U.2.isOpenMap_subtype_val V₀ hV₀⟩
    have hUV : V ≤ U := Subtype.coe_image_subset (U : Set M) V₀
    have hxV : x ∈ (V : Set M) := ⟨⟨x, hxU⟩, hxV₀, rfl⟩
    have hVf : ∀ y : V, f (Set.inclusion hUV y) ≠ 0 := by
      intro y
      obtain ⟨z, hz, hzy⟩ := y.2
      have : Set.inclusion hUV y = z := Subtype.ext hzy.symm
      rw [this]
      exact hV₀f z hz
    let g : C^n⟮IM, V; 𝓘(𝕜), 𝕜⟯ := ⟨(f ∘ Set.inclusion hUV)⁻¹, fun y ↦
      (((contDiffAt_inv _ (hVf y)).contMDiffAt).comp y
        (f.contMDiff.comp (contMDiff_inclusion hUV)).contMDiffAt :)⟩
    refine ⟨⟨S.germ _ x hxV (ContMDiffMap.restrictRingHom IM 𝓘(𝕜) 𝕜 hUV f), S.germ _ x hxV g,
      ?_, ?_⟩, S.germ_res_apply hUV.hom x hxV f⟩
    · rw [← map_mul]
      convert RingHom.map_one _
      apply Subtype.ext
      ext y
      apply mul_inv_cancel₀
      exact hVf y
    · rw [← map_mul]
      convert RingHom.map_one _
      apply Subtype.ext
      ext y
      apply inv_mul_cancel₀
      exact hVf y

/-- The non-units of the stalk at `x` are the germs that vanish at `x`. -/
theorem nonunits_stalk (x : M) :
    nonunits ((contMDiffSheafCommRing IM n M).presheaf.stalk x) = RingHom.ker (eval IM n M x) := by
  ext1 f
  rw [mem_nonunits_iff, not_iff_comm, Iff.comm]
  exact isUnit_stalk_iff f

/-- The stalks of the sheaf of `C^n` functions are not zero, since evaluation maps them onto `𝕜`. -/
instance nontrivial_stalk (x : M) :
    Nontrivial ((contMDiffSheafCommRing IM n M).presheaf.stalk x) :=
  (eval IM n M x).domain_nontrivial

/-- The stalks of the sheaf of `C^n` functions are local rings. -/
instance isLocalRing_stalk (x : M) :
    IsLocalRing ((contMDiffSheafCommRing IM n M).presheaf.stalk x) := by
  apply IsLocalRing.of_nonunits_add
  rw [nonunits_stalk]
  intro f g
  exact Ideal.add_mem _

end contMDiffSheafCommRing

/-- A `C^n` map `f : M → P` gives a map of sheaves of commutative rings `𝒪_P ⟶ f_* 𝒪_M`, by composition with `f`. -/
def contMDiffSheafCommRingHom (f : M → P) (hf : ContMDiff IM IP n f) :
    contMDiffSheafCommRing IP n P ⟶
      (TopCat.Sheaf.pushforward _ (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        (contMDiffSheafCommRing IM n M) where
  hom.app U := CommRingCat.ofHom
    { toFun := (contMDiffSheafHom IP f hf).hom.app U
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }

end CommRing

section LocallyRingedSpace

/-- A manifold with the sheaf of `C^n` functions to `𝕜`, as a locally ringed space. For `n = ω` and `𝕜 = ℂ` this is a complex manifold with its sheaf of holomorphic functions. -/
@[implicit_reducible]
def contMDiffLocallyRingedSpace : LocallyRingedSpace.{u} where
  carrier := TopCat.of M
  presheaf := contMDiffPresheafCommRing IM n M
  IsSheaf := (contMDiffSheafCommRing IM n M).property
  isLocalRing x := contMDiffSheafCommRing.isLocalRing_stalk x

variable {IM IN IP n M}

/-- The map of presheafed spaces of a `C^n` map. Use `contMDiffLocallyRingedSpaceMap`. -/
def contMDiffLocallyRingedSpaceMapAux (f : M → N) (hf : ContMDiff IM IN n f) :
    (contMDiffLocallyRingedSpace IM n M).toPresheafedSpace ⟶
      (contMDiffLocallyRingedSpace IN n N).toPresheafedSpace where
  base := TopCat.ofHom ⟨f, hf.continuous⟩
  c := (contMDiffSheafCommRingHom IM n M IN f hf).hom

theorem contMDiffLocallyRingedSpaceMapAux_stalkMap (f : M → N) (hf : ContMDiff IM IN n f)
    (x : M) :
    (contMDiffLocallyRingedSpaceMapAux f hf).stalkMap x ≫
      contMDiffSheafCommRing.evalHom IM n M x =
      contMDiffSheafCommRing.evalHom IN n N (f x) := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hxU
  rw [PresheafedSpace.stalkMap_germ_assoc]
  ext a
  refine Eq.trans ?_ (contMDiffSheafCommRing.evalHom_germ (M := N) U (f x) hxU a).symm
  exact contMDiffSheafCommRing.evalHom_germ (M := M) _ x _ _

/-- A `C^n` map of manifolds gives a map of locally ringed spaces. -/
def contMDiffLocallyRingedSpaceMap (f : M → N) (hf : ContMDiff IM IN n f) :
    contMDiffLocallyRingedSpace IM n M ⟶ contMDiffLocallyRingedSpace IN n N where
  __ := contMDiffLocallyRingedSpaceMapAux f hf
  prop x := by
    refine ⟨fun a ha ↦ ?_⟩
    rw [contMDiffSheafCommRing.isUnit_stalk_iff, RingHom.mem_ker] at ha ⊢
    convert ha
    exact (congr($(contMDiffLocallyRingedSpaceMapAux_stalkMap f hf x) a)).symm

@[simp]
theorem contMDiffLocallyRingedSpaceMap_base (f : M → N) (hf : ContMDiff IM IN n f) (x : M) :
    (contMDiffLocallyRingedSpaceMap f hf).base x = f x :=
  rfl

/-- The stalk maps of `contMDiffLocallyRingedSpaceMap f hf` commute with evaluation. -/
@[reassoc]
theorem contMDiffLocallyRingedSpaceMap_stalkMap (f : M → N) (hf : ContMDiff IM IN n f) (x : M) :
    (contMDiffLocallyRingedSpaceMap f hf).stalkMap x ≫ contMDiffSheafCommRing.evalHom IM n M x =
      contMDiffSheafCommRing.evalHom IN n N (f x) :=
  contMDiffLocallyRingedSpaceMapAux_stalkMap f hf x

variable (IM n M) in
theorem contMDiffLocallyRingedSpaceMap_id :
    contMDiffLocallyRingedSpaceMap (IM := IM) (IN := IM) (M := M) (n := n) id contMDiff_id =
      𝟙 _ :=
  rfl

theorem contMDiffLocallyRingedSpaceMap_comp {f : M → N} (hf : ContMDiff IM IN n f)
    {g : N → P} (hg : ContMDiff IN IP n g) :
    contMDiffLocallyRingedSpaceMap (g ∘ f) (hg.comp hf) =
      contMDiffLocallyRingedSpaceMap f hf ≫ contMDiffLocallyRingedSpaceMap g hg :=
  rfl

theorem contMDiffLocallyRingedSpaceMap_congr {f g : M → N} (hf : ContMDiff IM IN n f)
    (h : f = g) :
    contMDiffLocallyRingedSpaceMap f hf = contMDiffLocallyRingedSpaceMap g (h ▸ hf) := by
  subst h
  rfl

/-- A `C^n` diffeomorphism of manifolds gives an isomorphism of locally ringed spaces. -/
def _root_.Diffeomorph.contMDiffLocallyRingedSpaceIso (e : Diffeomorph IM IN M N n) :
    contMDiffLocallyRingedSpace IM n M ≅ contMDiffLocallyRingedSpace IN n N where
  hom := contMDiffLocallyRingedSpaceMap e e.contMDiff
  inv := contMDiffLocallyRingedSpaceMap e.symm e.symm.contMDiff
  hom_inv_id := by
    rw [← contMDiffLocallyRingedSpaceMap_comp,
      contMDiffLocallyRingedSpaceMap_congr _
        (show ⇑e.symm ∘ ⇑e = id from funext e.symm_apply_apply)]
    rfl
  inv_hom_id := by
    rw [← contMDiffLocallyRingedSpaceMap_comp,
      contMDiffLocallyRingedSpaceMap_congr _
        (show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply)]
    rfl

@[simp]
theorem _root_.Diffeomorph.contMDiffLocallyRingedSpaceIso_hom_base
    (e : Diffeomorph IM IN M N n) (x : M) :
    e.contMDiffLocallyRingedSpaceIso.hom.base x = e x :=
  rfl

/-- The inclusion of an open set is an open immersion of locally ringed spaces. -/
instance (U : Opens M) :
    LocallyRingedSpace.IsOpenImmersion
      (contMDiffLocallyRingedSpaceMap _ (contMDiff_subtype_val (I := IM) (n := n) (U := U))) where
  base_open := U.isOpenEmbedding'
  c_iso V := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun a b hab ↦ Subtype.ext ?_, fun ⟨g, hg⟩ ↦ ?_⟩
    · ext ⟨x, y, hy, rfl⟩
      congrm $(hab).1 ⟨y, ⟨y, hy, rfl⟩⟩
    · let a : TopCat.of U ⟶ TopCat.of M := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      have ha : IsOpenEmbedding a.hom := U.isOpenEmbedding'
      let V' : Opens U := (Opens.map a).obj (ha.isOpenMap.functor.obj V)
      let b : V' ≃ₜ ha.isOpenMap.functor.obj V :=
        U.isOpenEmbedding'.homeomorphOfSubsetRange <| Set.image_subset_range _ V.1
      refine ⟨⟨g ∘ b.symm, ContMDiff.comp hg ?_⟩, Subtype.ext <| funext fun _ ↦ ?_⟩
      · refine (contMDiff_subtypeVal_comp_iff V' _).mp ?_
        rw [← contMDiff_subtypeVal_comp_iff]
        convert contMDiff_subtype_val
        ext x
        congrm $(b.apply_symm_apply x).1
      · change g _ = _
        congr
        apply b.symm_apply_apply

variable (IM n) in
/-- The restriction of `contMDiffLocallyRingedSpace IM n M` to an open set `U` is the locally ringed space of the manifold `U`. -/
def contMDiffRestrictIso (U : Opens M) :
    (contMDiffLocallyRingedSpace IM n M).restrict U.isOpenEmbedding ≅
      contMDiffLocallyRingedSpace IM n U where
  hom := LocallyRingedSpace.IsOpenImmersion.lift
    (contMDiffLocallyRingedSpaceMap _ contMDiff_subtype_val)
    (LocallyRingedSpace.ofRestrict _ _) (by rfl)
  inv := LocallyRingedSpace.IsOpenImmersion.lift
    ((contMDiffLocallyRingedSpace IM n M).ofRestrict U.isOpenEmbedding)
    (contMDiffLocallyRingedSpaceMap _ contMDiff_subtype_val) (by rfl)
  hom_inv_id := by
    rw [← cancel_mono ((contMDiffLocallyRingedSpace IM n M).ofRestrict U.isOpenEmbedding),
      Category.assoc, LocallyRingedSpace.IsOpenImmersion.lift_fac,
      LocallyRingedSpace.IsOpenImmersion.lift_fac, Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (contMDiffLocallyRingedSpaceMap _ (contMDiff_subtype_val (I := IM) (n := n)
      (U := U))), Category.assoc, LocallyRingedSpace.IsOpenImmersion.lift_fac,
      LocallyRingedSpace.IsOpenImmersion.lift_fac, Category.id_comp]

/-- `contMDiffRestrictIso` commutes with the maps to `M`. -/
@[reassoc]
theorem contMDiffRestrictIso_hom_comp (U : Opens M) :
    (contMDiffRestrictIso IM n U).hom ≫
        contMDiffLocallyRingedSpaceMap _ (contMDiff_subtype_val (I := IM) (n := n) (U := U)) =
      (contMDiffLocallyRingedSpace IM n M).ofRestrict U.isOpenEmbedding :=
  LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ (by rfl)

end LocallyRingedSpace

end MinimalModel
