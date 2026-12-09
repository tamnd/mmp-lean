/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# Minkowski's theorem and extremal rays of a closed salient cone

This file is step R8 of the plan `docs/reductions/S11-surface-cone.md`.

Minkowski's theorem says that in a finite dimensional real space, a compact convex set is the
convex hull of its extreme points (`MinimalModel.subset_convexHull_extremePoints` and
`MinimalModel.convexHull_extremePoints_eq`). Mathlib has the Krein-Milman theorem, which only
gives the closure of the convex hull.

The proof is by induction on the dimension. We first work in a normed space. If the set `K` has
empty interior, it lies in a translate of a proper subspace, and we use the induction hypothesis
there. Otherwise, a point of `K` that is not an interior point lies in an exposed face
`K ∩ {f = max f}` given by a supporting hyperplane. That face lies in a translate of the proper
subspace `ker f`, and the extreme points of the face are extreme points of `K`. Any point of `K`
lies on a segment between two points of `K` that are not interior points. A general finite
dimensional Hausdorff real topological vector space is then handled through a continuous linear
equivalence with `Fin n → ℝ`.

We then study a closed cone `C`, closed under addition and under multiplication by nonnegative
reals, with a continuous linear functional `ℓ` that is positive on `C \ {0}`. The base
`C ∩ {ℓ = 1}` is compact and convex (`MinimalModel.isCompact_base`), and its extreme points span
extremal rays of `C` (`MinimalModel.isExtremalRayGen_of_mem_extremePoints`). Minkowski's theorem
for the base then shows that `C` has an extremal ray when `C ≠ {0}`
(`MinimalModel.exists_isExtremalRayGen`), and that every point of `C` is a finite sum of
generators of extremal rays (`MinimalModel.exists_sum_isExtremalRayGen`). We also state both
results for a `PointedCone`. Finally, compactness of the base shows that a continuous linear
functional positive on `C \ {0}` is at least `δ * ℓ` on `C` for some `δ > 0`
(`MinimalModel.exists_pos_mul_le`).
-/

open Set Module Topology Filter

namespace MinimalModel

section Affine

variable {G F : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup F] [Module ℝ F]

/-- An injective affine map sends the extreme points of `S` to extreme points of the image. -/
theorem image_extremePoints_subset_of_injective (g : G →ᵃ[ℝ] F) (hg : Function.Injective g)
    (S : Set G) : g '' S.extremePoints ℝ ⊆ (g '' S).extremePoints ℝ := by
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_extremePoints] at hu ⊢
  refine ⟨mem_image_of_mem g hu.1, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  rw [← image_openSegment] at hab
  obtain ⟨c, hc, hcu⟩ := hab
  rw [hg hcu] at hc
  obtain ⟨h1, h2⟩ := hu.2 a ha b hb hc
  exact ⟨congrArg g h1, congrArg g h2⟩

/-- Minkowski's inclusion transfers along an injective affine map: if `K` lies in the range of
`g` and the preimage of `K` lies in the convex hull of its extreme points, so does `K`. -/
theorem subset_convexHull_extremePoints_of_affine (g : G →ᵃ[ℝ] F) (hg : Function.Injective g)
    {K : Set F} (hK : K ⊆ range g)
    (h : g ⁻¹' K ⊆ convexHull ℝ ((g ⁻¹' K).extremePoints ℝ)) :
    K ⊆ convexHull ℝ (K.extremePoints ℝ) := by
  intro y hy
  obtain ⟨w, rfl⟩ := hK hy
  have hw := mem_image_of_mem g (h (show w ∈ g ⁻¹' K from hy))
  rw [AffineMap.image_convexHull] at hw
  refine convexHull_mono ?_ hw
  calc g '' (g ⁻¹' K).extremePoints ℝ ⊆ (g '' (g ⁻¹' K)).extremePoints ℝ :=
        image_extremePoints_subset_of_injective g hg _
    _ = K.extremePoints ℝ := by rw [image_preimage_eq_of_subset hK]

end Affine

/-- Minkowski's property of a space: every compact convex set lies in the convex hull of its
extreme points. -/
def MinkowskiProp (G : Type*) [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] : Prop :=
  ∀ L : Set G, IsCompact L → Convex ℝ L → L ⊆ convexHull ℝ (L.extremePoints ℝ)

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- If Minkowski's property holds in a subspace `W`, it holds for each compact convex set `K`
contained in a translate `p + W`. -/
theorem subset_convexHull_of_translate (W : Submodule ℝ F) (p : F) (hW : MinkowskiProp W)
    {K : Set F} (hK : IsCompact K) (hKc : Convex ℝ K) (hsub : ∀ y ∈ K, y - p ∈ W) :
    K ⊆ convexHull ℝ (K.extremePoints ℝ) := by
  let g : W →ᵃ[ℝ] F := ⟨fun w => (w : F) + p, W.subtype, fun w v => by simp [add_assoc]⟩
  have hgapp : ∀ w : W, g w = (w : F) + p := fun _ => rfl
  have hg : Function.Injective g := fun a b hab => by
    rw [hgapp, hgapp] at hab
    exact Subtype.ext (add_right_cancel hab)
  have hemb : IsClosedEmbedding g :=
    (Homeomorph.addRight p).isClosedEmbedding.comp
      W.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal
  refine subset_convexHull_extremePoints_of_affine g hg
    (fun y hy => ⟨⟨y - p, hsub y hy⟩, ?_⟩)
    (hW _ (hemb.isCompact_preimage hK) (hKc.affine_preimage g))
  rw [hgapp]
  exact sub_add_cancel y p

/-- A point of a compact convex set `K` with nonempty interior that is not an interior point lies
in the convex hull of the extreme points, if Minkowski's property holds in proper subspaces. -/
theorem mem_convexHull_of_not_mem_interior
    (IH : ∀ W : Submodule ℝ F, W ≠ ⊤ → MinkowskiProp W)
    {K : Set F} (hK : IsCompact K) (hKc : Convex ℝ K) (hint : (interior K).Nonempty)
    {p : F} (hp : p ∈ K) (hpi : p ∉ interior K) : p ∈ convexHull ℝ (K.extremePoints ℝ) := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hKc.interior isOpen_interior hpi
  have hle : ∀ z ∈ K, f z ≤ f p := by
    have hcl : closure (interior K) ⊆ {y | f y ≤ f p} :=
      closure_minimal (fun a ha => (hf a ha).le) (isClosed_le f.continuous continuous_const)
    rw [hKc.closure_interior_eq_closure_of_nonempty_interior hint] at hcl
    exact fun z hz => hcl (subset_closure hz)
  have hexp : IsExposed ℝ K {y ∈ K | ∀ z ∈ K, f z ≤ f y} := fun _ => ⟨f, rfl⟩
  have hker : LinearMap.ker (f : F →ₗ[ℝ] ℝ) ≠ ⊤ := by
    obtain ⟨a, ha⟩ := hint
    intro h
    have h1 : a ∈ LinearMap.ker (f : F →ₗ[ℝ] ℝ) := h ▸ Submodule.mem_top
    have h2 : p ∈ LinearMap.ker (f : F →ₗ[ℝ] ℝ) := h ▸ Submodule.mem_top
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at h1 h2
    linarith [hf a ha]
  have hface := subset_convexHull_of_translate _ p (IH _ hker) (hexp.isCompact hK)
    (hexp.convex hKc) (fun y hy => by
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]
      exact le_antisymm (hle y hy.1) (hy.2 p hp))
  exact convexHull_mono hexp.isExtreme.extremePoints_subset_extremePoints (hface ⟨hp, hle⟩)

omit [FiniteDimensional ℝ F] in
/-- In a nontrivial space, each point of a compact set `K` lies on a segment between two points
of `K` that are not interior points of `K`. -/
theorem exists_segment_not_mem_interior [Nontrivial F] {K : Set F} (hK : IsCompact K) {x : F}
    (hx : x ∈ K) : ∃ p ∈ K, ∃ q ∈ K, p ∉ interior K ∧ q ∉ interior K ∧ x ∈ segment ℝ p q := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  let L : ℝ → F := fun t => t • v + x
  have hLc : Continuous L := by fun_prop
  have hemb : IsClosedEmbedding L :=
    (Homeomorph.addRight x).isClosedEmbedding.comp (isClosedEmbedding_smul_left hv)
  have hT : IsCompact (L ⁻¹' K) := hemb.isCompact_preimage hK
  have h0 : (0 : ℝ) ∈ L ⁻¹' K := by simpa [L] using hx
  obtain ⟨a, ha, hamin⟩ := hT.exists_isLeast ⟨0, h0⟩
  obtain ⟨b, hb, hbmax⟩ := hT.exists_isGreatest ⟨0, h0⟩
  have hU : ∀ t, L t ∈ interior K → L ⁻¹' K ∈ 𝓝 t := fun t ht =>
    mem_of_superset ((isOpen_interior.preimage hLc).mem_nhds ht) (preimage_mono interior_subset)
  refine ⟨L a, ha, L b, hb, fun hai => ?_, fun hbi => ?_, ?_⟩
  · obtain ⟨t, htT, hta⟩ := Filter.nonempty_of_mem
      (inter_mem (nhdsWithin_le_nhds (hU a hai)) (self_mem_nhdsWithin : Iio a ∈ 𝓝[<] a))
    exact (hamin htT).not_gt hta
  · obtain ⟨t, htT, htb⟩ := Filter.nonempty_of_mem
      (inter_mem (nhdsWithin_le_nhds (hU b hbi)) (self_mem_nhdsWithin : Ioi b ∈ 𝓝[>] b))
    exact (hbmax htT).not_gt htb
  · obtain ⟨θ₁, θ₂, h₁, h₂, hs, hc⟩ : (0 : ℝ) ∈ segment ℝ a b := by
      rw [segment_eq_Icc ((hamin h0).trans (hbmax h0))]
      exact ⟨hamin h0, hbmax h0⟩
    refine ⟨θ₁, θ₂, h₁, h₂, hs, ?_⟩
    simp only [smul_eq_mul] at hc
    simp only [L]
    linear_combination (norm := module) hs • x + hc • v

/-- The inductive step of Minkowski's theorem: if Minkowski's property holds in every proper
subspace of `F`, it holds in `F`. -/
theorem minkowskiProp_step (IH : ∀ W : Submodule ℝ F, W ≠ ⊤ → MinkowskiProp W) :
    MinkowskiProp F := by
  intro K hK hKc x hx
  rcases subsingleton_or_nontrivial F with hF | hF
  · exact subset_convexHull ℝ _ (mem_extremePoints.2
      ⟨hx, fun _ _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩)
  by_cases hint : (interior K).Nonempty
  · obtain ⟨p, hp, q, hq, hpi, hqi, hxpq⟩ := exists_segment_not_mem_interior hK hx
    exact (convex_convexHull ℝ _).segment_subset
      (mem_convexHull_of_not_mem_interior IH hK hKc hint hp hpi)
      (mem_convexHull_of_not_mem_interior IH hK hKc hint hq hqi) hxpq
  · have hspan : vectorSpan ℝ K ≠ ⊤ := by
      rwa [hKc.interior_nonempty_iff_affineSpan_eq_top,
        AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ F F ⟨x, hx⟩] at hint
    exact subset_convexHull_of_translate _ x (IH _ hspan) hK hKc
      (fun y hy => vsub_mem_vectorSpan ℝ hy hx) hx

end Normed

/-- Minkowski's theorem for finite dimensional real normed spaces in `Type`, by induction on the
dimension. -/
theorem minkowskiProp_of_finrank_le (n : ℕ) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
      finrank ℝ F ≤ n → MinkowskiProp F := by
  induction n with
  | zero =>
    intro F _ _ _ hF
    exact minkowskiProp_step fun W hW => absurd (Submodule.finrank_lt hW) (by omega)
  | succ n ih =>
    intro F _ _ _ hF
    exact minkowskiProp_step fun W hW => ih W (by have := Submodule.finrank_lt hW; omega)

section TVS

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

variable (E) in
/-- A continuous linear equivalence between `E` and `Fin (finrank ℝ E) → ℝ`. -/
noncomputable def equivPi : E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ) :=
  (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv

/-- **Minkowski's theorem.** In a finite dimensional Hausdorff real topological vector space, a
compact convex set lies in the convex hull of its extreme points. -/
theorem subset_convexHull_extremePoints {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) :
    K ⊆ convexHull ℝ (K.extremePoints ℝ) := by
  let e := equivPi E
  let g : (Fin (finrank ℝ E) → ℝ) →ᵃ[ℝ] E := e.symm.toLinearEquiv.toLinearMap.toAffineMap
  have hcpt : IsCompact (g ⁻¹' K) := e.symm.toHomeomorph.isCompact_preimage.2 hK
  exact subset_convexHull_extremePoints_of_affine g e.symm.injective
    (fun y _ => ⟨e y, by simp [g, e]⟩)
    (minkowskiProp_of_finrank_le _ _ le_rfl _ hcpt (hKc.affine_preimage g))

/-- **Minkowski's theorem**, as an equality: in a finite dimensional Hausdorff real topological
vector space, a compact convex set is the convex hull of its extreme points. -/
theorem convexHull_extremePoints_eq {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) :
    convexHull ℝ (K.extremePoints ℝ) = K :=
  (convexHull_min extremePoints_subset hKc).antisymm (subset_convexHull_extremePoints hK hKc)

end TVS

/-! ### Extremal rays of a cone -/

section Ray

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `x` spans an extremal ray of `C`: `x ∈ C`, `x ≠ 0`, and whenever `a + b` is a nonnegative
multiple of `x` with `a b ∈ C`, both `a` and `b` are nonnegative multiples of `x`. -/
def IsExtremalRayGen (C : Set E) (x : E) : Prop :=
  x ∈ C ∧ x ≠ 0 ∧ ∀ a ∈ C, ∀ b ∈ C, (∃ t : ℝ, 0 ≤ t ∧ a + b = t • x) →
    (∃ t : ℝ, 0 ≤ t ∧ a = t • x) ∧ ∃ t : ℝ, 0 ≤ t ∧ b = t • x

/-- A positive multiple of a generator of an extremal ray is again a generator. -/
theorem IsExtremalRayGen.smul {C : Set E} (hsmul : ∀ t : ℝ, 0 ≤ t → ∀ a ∈ C, t • a ∈ C)
    {x : E} (h : IsExtremalRayGen C x) {c : ℝ} (hc : 0 < c) : IsExtremalRayGen C (c • x) := by
  refine ⟨hsmul c hc.le x h.1, smul_ne_zero hc.ne' h.2.1, fun a ha b hb ⟨t, ht, hab⟩ => ?_⟩
  obtain ⟨⟨s, hs, rfl⟩, ⟨r, hr, rfl⟩⟩ :=
    h.2.2 a ha b hb ⟨t * c, mul_nonneg ht hc.le, by rw [hab, smul_smul]⟩
  exact ⟨⟨s / c, div_nonneg hs hc.le, by rw [smul_smul, div_mul_cancel₀ _ hc.ne']⟩,
    ⟨r / c, div_nonneg hr hc.le, by rw [smul_smul, div_mul_cancel₀ _ hc.ne']⟩⟩

/-- A set closed under addition and under multiplication by nonnegative reals is convex. -/
theorem convex_of_add_smul {C : Set E} (hadd : ∀ a ∈ C, ∀ b ∈ C, a + b ∈ C)
    (hsmul : ∀ t : ℝ, 0 ≤ t → ∀ a ∈ C, t • a ∈ C) : Convex ℝ C :=
  fun a ha b hb s t hs ht _ => hadd _ (hsmul s hs a ha) _ (hsmul t ht b hb)

end Ray

section Cone

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] {C : Set E}

/-- In a finite dimensional normed space, the base `C ∩ {ℓ = 1}` of a closed cone `C` on which
`ℓ` is positive away from `0` is compact. -/
theorem isCompact_base_of_normed {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {C : Set G} (hC : IsClosed C)
    (hsmul : ∀ t : ℝ, 0 ≤ t → ∀ a ∈ C, t • a ∈ C) (ℓ : G →L[ℝ] ℝ)
    (hpos : ∀ x ∈ C, x ≠ 0 → 0 < ℓ x) : IsCompact (C ∩ {x | ℓ x = 1}) := by
  have hS : IsCompact (C ∩ Metric.sphere 0 1) := (isCompact_sphere 0 1).inter_left hC
  have hcont : ContinuousOn (fun u => (ℓ u)⁻¹) (C ∩ Metric.sphere 0 1) := by
    refine ℓ.continuous.continuousOn.inv₀ fun u hu => (hpos u hu.1 ?_).ne'
    rintro rfl
    simpa using hu.2
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hcont
  refine (isCompact_closedBall (0 : G) M).of_isClosed_subset
    (hC.inter (isClosed_eq ℓ.continuous continuous_const)) ?_
  rintro y ⟨hyC, hy1⟩
  have hy1' : ℓ y = 1 := hy1
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy1'
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hu : ‖y‖⁻¹ • y ∈ C ∩ Metric.sphere 0 1 := by
    refine ⟨hsmul _ (inv_nonneg.2 hn.le) y hyC, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hn.ne']
  have := hM _ hu
  simp only [map_smul, smul_eq_mul, hy1', mul_one, inv_inv, Real.norm_eq_abs, abs_norm] at this
  simpa using this

/-- The base `C ∩ {ℓ = 1}` of a closed cone `C`, with `ℓ` positive on `C` away from `0`, is
compact. -/
theorem isCompact_base (hC : IsClosed C) (hsmul : ∀ t : ℝ, 0 ≤ t → ∀ a ∈ C, t • a ∈ C)
    (ℓ : E →L[ℝ] ℝ) (hpos : ∀ x ∈ C, x ≠ 0 → 0 < ℓ x) : IsCompact (C ∩ {x | ℓ x = 1}) := by
  let e := equivPi E
  have h := isCompact_base_of_normed (C := e.symm ⁻¹' C) (hC.preimage e.symm.continuous)
    (fun t ht a ha => by simp only [mem_preimage, map_smul]; exact hsmul t ht _ ha)
    (ℓ.comp (e.symm : (Fin (finrank ℝ E) → ℝ) →L[ℝ] E))
    (fun x hx hx0 => hpos _ hx (by simpa using hx0))
  have h2 := h.image e.symm.continuous
  have h3 : e.symm ⁻¹' C ∩ {x | ℓ.comp (e.symm : (Fin (finrank ℝ E) → ℝ) →L[ℝ] E) x = 1} =
      e.symm ⁻¹' (C ∩ {x | ℓ x = 1}) := rfl
  rwa [h3, image_preimage_eq _ e.symm.surjective] at h2

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] in
/-- The base `C ∩ {ℓ = 1}` of a cone is convex. -/
theorem convex_base (hadd : ∀ a ∈ C, ∀ b ∈ C, a + b ∈ C)
    (hsmul : ∀ t : ℝ, 0 ≤ t → ∀ a ∈ C, t • a ∈ C) (ℓ : E →L[ℝ] ℝ) :
    Convex ℝ (C ∩ {x | ℓ x = 1}) := by
  intro a ha b hb s t hs ht hst
  have ha1 : ℓ a = 1 := ha.2
  have hb1 : ℓ b = 1 := hb.2
  refine ⟨convex_of_add_smul hadd hsmul ha.1 hb.1 hs ht hst, ?_⟩
  simp [ha1, hb1, hst]

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] in
/-- An extreme point of the base `C ∩ {ℓ = 1}` spans an extremal ray of `C`. -/
theorem isExtremalRayGen_of_mem_extremePoints
    (hsmul : ∀ t : ℝ, 0 ≤ t → ∀ a ∈ C, t • a ∈ C) (ℓ : E →L[ℝ] ℝ)
    (hpos : ∀ x ∈ C, x ≠ 0 → 0 < ℓ x) {y : E}
    (hy : y ∈ (C ∩ {x | ℓ x = 1}).extremePoints ℝ) : IsExtremalRayGen C y := by
  rw [mem_extremePoints] at hy
  obtain ⟨⟨hyC, hy1⟩, hext⟩ := hy
  have hy1' : ℓ y = 1 := hy1
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy1'
  have key : ∀ a ∈ C, ∀ b ∈ C, ∀ t : ℝ, 0 ≤ t → a + b = t • y → ∃ s : ℝ, 0 ≤ s ∧ a = s • y := by
    intro a ha b hb t ht hab
    by_cases ha0 : a = 0
    · exact ⟨0, le_rfl, by simp [ha0]⟩
    by_cases hb0 : b = 0
    · exact ⟨t, ht, by simpa [hb0] using hab⟩
    have hla := hpos a ha ha0
    have hlb := hpos b hb hb0
    have hsum : ℓ a + ℓ b = t := by simpa [hy1'] using congrArg ℓ hab
    have ht0 : 0 < t := hsum ▸ add_pos hla hlb
    have ha' : (ℓ a)⁻¹ • a ∈ C ∩ {x | ℓ x = 1} :=
      ⟨hsmul _ (inv_nonneg.2 hla.le) a ha, by simp [hla.ne']⟩
    have hb' : (ℓ b)⁻¹ • b ∈ C ∩ {x | ℓ x = 1} :=
      ⟨hsmul _ (inv_nonneg.2 hlb.le) b hb, by simp [hlb.ne']⟩
    have hseg : y ∈ openSegment ℝ ((ℓ a)⁻¹ • a) ((ℓ b)⁻¹ • b) := by
      refine ⟨ℓ a / t, ℓ b / t, div_pos hla ht0, div_pos hlb ht0, by
        rw [← add_div, hsum, div_self ht0.ne'], ?_⟩
      have e1 : ℓ a / t * (ℓ a)⁻¹ = t⁻¹ := by field_simp
      have e2 : ℓ b / t * (ℓ b)⁻¹ = t⁻¹ := by field_simp
      rw [smul_smul, smul_smul, e1, e2, ← smul_add, hab, smul_smul, inv_mul_cancel₀ ht0.ne',
        one_smul]
    obtain ⟨h1, -⟩ := hext _ ha' _ hb' hseg
    exact ⟨ℓ a, hla.le, by rw [← h1, smul_smul, mul_inv_cancel₀ hla.ne', one_smul]⟩
  refine ⟨hyC, hy0, fun a ha b hb ⟨t, ht, hab⟩ => ⟨key a ha b hb t ht hab, ?_⟩⟩
  exact key b hb a ha t ht (by rwa [add_comm])

/-- **Existence of an extremal ray.** A closed cone `C ≠ {0}`, with a continuous linear
functional `ℓ` positive on `C` away from `0`, has an extremal ray. -/
theorem exists_isExtremalRayGen (hC : IsClosed C) (hadd : ∀ a ∈ C, ∀ b ∈ C, a + b ∈ C)
    (hsmul : ∀ t : ℝ, 0 ≤ t → ∀ a ∈ C, t • a ∈ C) (ℓ : E →L[ℝ] ℝ)
    (hpos : ∀ x ∈ C, x ≠ 0 → 0 < ℓ x) (hne : ∃ x ∈ C, x ≠ 0) :
    ∃ x, IsExtremalRayGen C x := by
  obtain ⟨x, hx, hx0⟩ := hne
  have hl := hpos x hx hx0
  have hB : (ℓ x)⁻¹ • x ∈ C ∩ {x | ℓ x = 1} :=
    ⟨hsmul _ (inv_nonneg.2 hl.le) x hx, by simp [hl.ne']⟩
  have hmem := subset_convexHull_extremePoints (isCompact_base hC hsmul ℓ hpos)
    (convex_base hadd hsmul ℓ) hB
  obtain ⟨y, hy⟩ : ((C ∩ {x | ℓ x = 1}).extremePoints ℝ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, convexHull_empty] at hmem
    exact hmem
  exact ⟨y, isExtremalRayGen_of_mem_extremePoints hsmul ℓ hpos hy⟩

/-- **Decomposition into extremal rays.** Every point of a closed cone `C`, with a continuous
linear functional `ℓ` positive on `C` away from `0`, is a finite sum of generators of extremal
rays of `C`. -/
theorem exists_sum_isExtremalRayGen (hC : IsClosed C) (hadd : ∀ a ∈ C, ∀ b ∈ C, a + b ∈ C)
    (hsmul : ∀ t : ℝ, 0 ≤ t → ∀ a ∈ C, t • a ∈ C) (ℓ : E →L[ℝ] ℝ)
    (hpos : ∀ x ∈ C, x ≠ 0 → 0 < ℓ x) {z : E} (hz : z ∈ C) :
    ∃ (n : ℕ) (v : Fin n → E), (∀ i, IsExtremalRayGen C (v i)) ∧ ∑ i, v i = z := by
  by_cases hz0 : z = 0
  · exact ⟨0, Fin.elim0, fun i => i.elim0, by simp [hz0]⟩
  have hl := hpos z hz hz0
  have hB : (ℓ z)⁻¹ • z ∈ C ∩ {x | ℓ x = 1} :=
    ⟨hsmul _ (inv_nonneg.2 hl.le) z hz, by simp [hl.ne']⟩
  have hmem := subset_convexHull_extremePoints (isCompact_base hC hsmul ℓ hpos)
    (convex_base hadd hsmul ℓ) hB
  obtain ⟨ι, _, y, w, hy, -, hw, -, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => (ℓ z * w (e.symm i)) • y (e.symm i), fun i =>
    (isExtremalRayGen_of_mem_extremePoints hsmul ℓ hpos (hy ⟨_, rfl⟩)).smul hsmul
      (mul_pos hl (hw _)), ?_⟩
  rw [Equiv.sum_comp e.symm (fun j => (ℓ z * w j) • y j)]
  simp_rw [mul_smul]
  rw [← Finset.smul_sum, hsum, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]

/-- **Comparison with `ℓ`.** If a continuous linear functional `m` is positive on `C` away from
`0`, then `m ≥ δ * ℓ` on `C` for some `δ > 0`. This uses the compactness of the base. -/
theorem exists_pos_mul_le (hC : IsClosed C) (hsmul : ∀ t : ℝ, 0 ≤ t → ∀ a ∈ C, t • a ∈ C)
    (ℓ : E →L[ℝ] ℝ) (hpos : ∀ x ∈ C, x ≠ 0 → 0 < ℓ x) (m : E →L[ℝ] ℝ)
    (hm : ∀ x ∈ C, x ≠ 0 → 0 < m x) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ C, δ * ℓ x ≤ m x := by
  have hne : ∀ u ∈ C ∩ {x | ℓ x = 1}, u ≠ 0 := by
    rintro u ⟨-, hu⟩ rfl
    simp at hu
  have hcont : ContinuousOn (fun u => (m u)⁻¹) (C ∩ {x | ℓ x = 1}) :=
    m.continuous.continuousOn.inv₀ fun u hu => (hm u hu.1 (hne u hu)).ne'
  obtain ⟨M, hM⟩ := (isCompact_base hC hsmul ℓ hpos).exists_bound_of_continuousOn hcont
  have hM1 : 0 < max M 1 := lt_max_of_lt_right one_pos
  refine ⟨(max M 1)⁻¹, inv_pos.2 hM1, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  have hl := hpos x hx hx0
  have hmx := hm x hx hx0
  have hu : (ℓ x)⁻¹ • x ∈ C ∩ {x | ℓ x = 1} :=
    ⟨hsmul _ (inv_nonneg.2 hl.le) x hx, by simp [hl.ne']⟩
  have h1 := hM _ hu
  have h2 : ‖(m ((ℓ x)⁻¹ • x))⁻¹‖ = ℓ x / m x := by
    rw [map_smul, smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (mul_pos (inv_pos.2 hl) hmx))]
    field_simp
  rw [h2, div_le_iff₀ hmx] at h1
  rw [inv_mul_le_iff₀ hM1]
  nlinarith [le_max_left M 1]

/-- Existence of an extremal ray, for a closed `PointedCone`. -/
theorem exists_isExtremalRayGen_of_pointedCone (C : PointedCone ℝ E) (hC : IsClosed (C : Set E))
    (ℓ : E →L[ℝ] ℝ) (hpos : ∀ x ∈ C, x ≠ 0 → 0 < ℓ x) (hne : ∃ x ∈ C, x ≠ 0) :
    ∃ x, IsExtremalRayGen (C : Set E) x :=
  exists_isExtremalRayGen hC (fun _ ha _ hb => C.add_mem ha hb)
    (fun _ ht _ ha => C.smul_mem ht ha) ℓ hpos hne

/-- Decomposition into extremal rays, for a closed `PointedCone`. -/
theorem exists_sum_isExtremalRayGen_of_pointedCone (C : PointedCone ℝ E)
    (hC : IsClosed (C : Set E)) (ℓ : E →L[ℝ] ℝ) (hpos : ∀ x ∈ C, x ≠ 0 → 0 < ℓ x) {z : E}
    (hz : z ∈ C) : ∃ (n : ℕ) (v : Fin n → E),
      (∀ i, IsExtremalRayGen (C : Set E) (v i)) ∧ ∑ i, v i = z :=
  exists_sum_isExtremalRayGen hC (fun _ ha _ hb => C.add_mem ha hb)
    (fun _ ht _ ha => C.smul_mem ht ha) ℓ hpos hz

end Cone

end MinimalModel
