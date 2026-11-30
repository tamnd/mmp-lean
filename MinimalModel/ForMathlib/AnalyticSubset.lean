/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Basic.Finite.Sum
import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# Analytic subsets and the functions on them

Let `𝕜` be a nontrivially normed field, let `E` be a normed space over `𝕜`, and let `U` be a set in `E`. This file gives the analytic subsets of `U` and the sheaf of functions on a set that are locally restrictions of analytic functions. Mathlib has no analytic subsets yet. For `𝕜 = ℂ` and `E = ℂⁿ` these are the local models of reduced complex spaces.

* `IsAnalyticSubset 𝕜 U A`: the set `A` is in `U`, and each point of `U` has an open neighbourhood `V` in `U` on which `A` is the common zero set of finitely many functions that are analytic on `V`.
* `isAnalyticSubset_zeroSet`: on an open set `U`, the common zero set of finitely many analytic functions is an analytic subset. So are `U` (`isAnalyticSubset_self`) and `∅` (`isAnalyticSubset_empty`).
* `IsAnalyticSubset.union`, `IsAnalyticSubset.inter`: a union and an intersection of two analytic subsets are analytic subsets.
* `IsAnalyticSubset.closure_inter_subset`: an analytic subset of `U` is closed in `U`.
* `IsAnalyticSubset.preimage`: the preimage of an analytic subset under an analytic map is an analytic subset.
* `analyticRestrictionLocal 𝕜 A` is the local predicate on the open sets of `A` of the functions that are locally restrictions of analytic functions on open sets of `E`. `analyticRestrictionSheaf 𝕜 A` is the sheaf of these functions, as a sheaf of types on `A`. `analyticRestrictionSubring` shows that its sections over an open set form a subring of all functions.

These are general facts that are not in Mathlib. They can go upstream.
-/

open Set Filter Topology TopologicalSpace

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

variable (𝕜) in
/-- The set `A` is an analytic subset of `U`: it is in `U`, and each point of `U` has an open neighbourhood `V` in `U` on which `A` is the common zero set of finitely many functions that are analytic on `V`. -/
def IsAnalyticSubset (U A : Set E) : Prop :=
  A ⊆ U ∧ ∀ x ∈ U, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∃ (ι : Type) (_ : Finite ι)
    (f : ι → E → 𝕜), (∀ i, AnalyticOnNhd 𝕜 (f i) V) ∧ A ∩ V = {y ∈ V | ∀ i, f i y = 0}

namespace IsAnalyticSubset

variable {U A B : Set E}

theorem subset (h : IsAnalyticSubset 𝕜 U A) : A ⊆ U := h.1

/-- An analytic subset of `U` is closed in `U`. -/
theorem closure_inter_subset (h : IsAnalyticSubset 𝕜 U A) : closure A ∩ U ⊆ A := by
  rintro x ⟨hxA, hxU⟩
  obtain ⟨V, hV, hxV, -, ι, -, f, hf, hAV⟩ := h.2 x hxU
  have hx : x ∈ closure (A ∩ V) := by
    rw [inter_comm]
    exact hV.inter_closure ⟨hxV, hxA⟩
  have hzero : ∀ i, f i x = 0 := fun i => by
    have himage := mem_closure_image (hf i x hxV).continuousAt hx
    have hsub : f i '' (A ∩ V) ⊆ {0} := by
      rintro _ ⟨y, hy, rfl⟩
      rw [hAV] at hy
      exact hy.2 i
    simpa using closure_mono hsub himage
  have : x ∈ A ∩ V := by
    rw [hAV]
    exact ⟨hxV, hzero⟩
  exact this.1

/-- An analytic subset of an open set `U` is closed in `U`, as a set of the subspace `U`. -/
theorem isClosed_preimage_val (h : IsAnalyticSubset 𝕜 U A) : IsClosed ((↑) ⁻¹' A : Set U) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have hx' : (x : E) ∈ closure A := by
    have := mem_closure_image (continuous_subtype_val.continuousAt (x := x)) hx
    exact closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact hy) this
  exact h.closure_inter_subset ⟨hx', x.2⟩

/-- A union of two analytic subsets of `U` is an analytic subset of `U`. Near a point, the union is the zero set of the products `fᵢ gⱼ`. -/
theorem union (hA : IsAnalyticSubset 𝕜 U A) (hB : IsAnalyticSubset 𝕜 U B) :
    IsAnalyticSubset 𝕜 U (A ∪ B) := by
  refine ⟨union_subset hA.1 hB.1, fun x hx => ?_⟩
  obtain ⟨V, hV, hxV, hVU, ι, hι, f, hf, hAV⟩ := hA.2 x hx
  obtain ⟨W, hW, hxW, -, κ, hκ, g, hg, hBW⟩ := hB.2 x hx
  refine ⟨V ∩ W, hV.inter hW, ⟨hxV, hxW⟩, inter_subset_left.trans hVU, ι × κ, inferInstance,
    fun p y => f p.1 y * g p.2 y, fun p y hy => (hf p.1 y hy.1).mul (hg p.2 y hy.2), ?_⟩
  ext y
  constructor
  · rintro ⟨hy | hy, hyV, hyW⟩
    · have hy' : y ∈ A ∩ V := ⟨hy, hyV⟩
      rw [hAV] at hy'
      exact ⟨⟨hyV, hyW⟩, fun p => by simp [hy'.2 p.1]⟩
    · have hy' : y ∈ B ∩ W := ⟨hy, hyW⟩
      rw [hBW] at hy'
      exact ⟨⟨hyV, hyW⟩, fun p => by simp [hy'.2 p.2]⟩
  · rintro ⟨⟨hyV, hyW⟩, h⟩
    by_cases hfy : ∀ i, f i y = 0
    · have hy' : y ∈ {y ∈ V | ∀ i, f i y = 0} := ⟨hyV, hfy⟩
      rw [← hAV] at hy'
      exact ⟨Or.inl hy'.1, hyV, hyW⟩
    · push Not at hfy
      obtain ⟨i, hi⟩ := hfy
      have hy' : y ∈ {y ∈ W | ∀ j, g j y = 0} :=
        ⟨hyW, fun j => (mul_eq_zero.1 (h (i, j))).resolve_left hi⟩
      rw [← hBW] at hy'
      exact ⟨Or.inr hy'.1, hyV, hyW⟩

/-- An intersection of two analytic subsets of `U` is an analytic subset of `U`. Near a point, the intersection is the zero set of the functions `fᵢ` and `gⱼ` together. -/
theorem inter (hA : IsAnalyticSubset 𝕜 U A) (hB : IsAnalyticSubset 𝕜 U B) :
    IsAnalyticSubset 𝕜 U (A ∩ B) := by
  refine ⟨inter_subset_left.trans hA.1, fun x hx => ?_⟩
  obtain ⟨V, hV, hxV, hVU, ι, hι, f, hf, hAV⟩ := hA.2 x hx
  obtain ⟨W, hW, hxW, -, κ, hκ, g, hg, hBW⟩ := hB.2 x hx
  refine ⟨V ∩ W, hV.inter hW, ⟨hxV, hxW⟩, inter_subset_left.trans hVU, ι ⊕ κ, inferInstance,
    Sum.elim f g, ?_, ?_⟩
  · rintro (i | j) y hy
    · exact hf i y hy.1
    · exact hg j y hy.2
  ext y
  have h1 := Set.ext_iff.1 hAV y
  have h2 := Set.ext_iff.1 hBW y
  simp only [mem_inter_iff, mem_ofPred_eq] at h1 h2 ⊢
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr]
  tauto

/-- The preimage of an analytic subset of `U` under a map `φ` that is analytic on an open set `U'` and maps `U'` to `U` is an analytic subset of `U'`. -/
theorem preimage (h : IsAnalyticSubset 𝕜 U A) {U' : Set F} (hU' : IsOpen U') {φ : F → E}
    (hφ : AnalyticOnNhd 𝕜 φ U') (hmaps : MapsTo φ U' U) :
    IsAnalyticSubset 𝕜 U' (U' ∩ φ ⁻¹' A) := by
  refine ⟨inter_subset_left, fun x hx => ?_⟩
  obtain ⟨V, hV, hxV, -, ι, hι, f, hf, hAV⟩ := h.2 (φ x) (hmaps hx)
  refine ⟨U' ∩ φ ⁻¹' V, hφ.continuousOn.isOpen_inter_preimage hU' hV, ⟨hx, hxV⟩,
    inter_subset_left, ι, hι, fun i => f i ∘ φ, fun i y hy => (hf i (φ y) hy.2).comp (hφ y hy.1), ?_⟩
  ext y
  have h1 := Set.ext_iff.1 hAV (φ y)
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, Function.comp_apply] at h1 ⊢
  tauto

end IsAnalyticSubset

/-- On an open set `U`, the common zero set of finitely many analytic functions is an analytic subset of `U`. -/
theorem isAnalyticSubset_zeroSet {U : Set E} (hU : IsOpen U) {ι : Type} [Finite ι] {f : ι → E → 𝕜}
    (hf : ∀ i, AnalyticOnNhd 𝕜 (f i) U) : IsAnalyticSubset 𝕜 U {y ∈ U | ∀ i, f i y = 0} := by
  refine ⟨sep_subset _ _, fun x hx => ⟨U, hU, hx, subset_rfl, ι, inferInstance, f, hf, ?_⟩⟩
  ext y
  simp only [mem_inter_iff, mem_ofPred_eq]
  tauto

/-- An open set is an analytic subset of itself. -/
theorem isAnalyticSubset_self {U : Set E} (hU : IsOpen U) : IsAnalyticSubset 𝕜 U U := by
  simpa using isAnalyticSubset_zeroSet (𝕜 := 𝕜) hU (f := (Empty.elim : Empty → E → 𝕜))
    (fun i => i.elim)

/-- The empty set is an analytic subset of each open set. -/
theorem isAnalyticSubset_empty {U : Set E} (hU : IsOpen U) : IsAnalyticSubset 𝕜 U ∅ := by
  simpa using isAnalyticSubset_zeroSet (𝕜 := 𝕜) hU (f := fun (_ : Unit) (_ : E) => (1 : 𝕜))
    (fun _ => analyticOnNhd_const)

section Sheaf

variable (𝕜) (A : Set E)

/-- The functions on open sets of `A` that are locally restrictions of analytic functions: near each point, the function is the restriction of a function that is analytic on an open set of `E`. -/
def analyticRestrictionLocal : TopCat.LocalPredicate (X := TopCat.of A) fun _ => 𝕜 where
  pred {U} g := ∀ x : U, ∃ V : Set E, IsOpen V ∧ x.1.1 ∈ V ∧ ∃ f : E → 𝕜,
    AnalyticOnNhd 𝕜 f V ∧ ∀ y : U, y.1.1 ∈ V → g y = f y.1.1
  res {U W} i g h x := by
    obtain ⟨V, hV, hxV, f, hf, hg⟩ := h ⟨x.1, i.le x.2⟩
    exact ⟨V, hV, hxV, f, hf, fun y hy => hg ⟨y.1, i.le y.2⟩ hy⟩
  locality {U} g w x := by
    obtain ⟨W, hxW, i, hW⟩ := w x
    obtain ⟨V, hV, hxV, f, hf, hg⟩ := hW ⟨x, hxW⟩
    obtain ⟨W', hW', hWW'⟩ := isOpen_induced_iff.1 W.isOpen
    refine ⟨V ∩ W', hV.inter hW', ⟨hxV, ?_⟩, f, fun y hy => hf y hy.1, fun y hy => ?_⟩
    · have : x.1 ∈ (W : Set (TopCat.of A)) := hxW
      rw [← hWW'] at this
      exact this
    · have hyW : y.1 ∈ (W : Set (TopCat.of A)) := by
        rw [← hWW']
        exact hy.2
      exact hg ⟨y.1, hyW⟩ hy.1

/-- The sheaf on `A` of the functions that are locally restrictions of analytic functions on open sets of `E`, as a sheaf of types. -/
def analyticRestrictionSheaf : TopCat.Sheaf (Type _) (TopCat.of A) :=
  TopCat.subsheafToTypes (analyticRestrictionLocal 𝕜 A)

/-- The sections of `analyticRestrictionSheaf 𝕜 A` over an open set `U` of `A` form a subring of the ring of all functions `U → 𝕜`. -/
def analyticRestrictionSubring (U : Opens (TopCat.of A)) : Subring (U → 𝕜) where
  carrier := {g | (analyticRestrictionLocal 𝕜 A).pred g}
  one_mem' x := ⟨univ, isOpen_univ, mem_univ _, fun _ => 1, analyticOnNhd_const, fun _ _ => rfl⟩
  zero_mem' x := ⟨univ, isOpen_univ, mem_univ _, fun _ => 0, analyticOnNhd_const, fun _ _ => rfl⟩
  mul_mem' {g₁ g₂} h₁ h₂ x := by
    obtain ⟨V₁, hV₁, hx₁, f₁, hf₁, hg₁⟩ := h₁ x
    obtain ⟨V₂, hV₂, hx₂, f₂, hf₂, hg₂⟩ := h₂ x
    exact ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨hx₁, hx₂⟩, f₁ * f₂,
      fun y hy => (hf₁ y hy.1).mul (hf₂ y hy.2),
      fun y hy => by simp [hg₁ y hy.1, hg₂ y hy.2]⟩
  add_mem' {g₁ g₂} h₁ h₂ x := by
    obtain ⟨V₁, hV₁, hx₁, f₁, hf₁, hg₁⟩ := h₁ x
    obtain ⟨V₂, hV₂, hx₂, f₂, hf₂, hg₂⟩ := h₂ x
    exact ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨hx₁, hx₂⟩, f₁ + f₂,
      fun y hy => (hf₁ y hy.1).add (hf₂ y hy.2),
      fun y hy => by simp [hg₁ y hy.1, hg₂ y hy.2]⟩
  neg_mem' {g} h x := by
    obtain ⟨V, hV, hx, f, hf, hg⟩ := h x
    exact ⟨V, hV, hx, -f, fun y hy => (hf y hy).neg, fun y hy => by simp [hg y hy]⟩

/-- The restriction to `A` of a function that is analytic on an open set `V` of `E` that contains `A` is a section of `analyticRestrictionSheaf 𝕜 A` over each open set of `A`. -/
theorem analyticRestrictionLocal_restrict {V : Set E} (hV : IsOpen V) (hAV : A ⊆ V) {f : E → 𝕜}
    (hf : AnalyticOnNhd 𝕜 f V) (U : Opens (TopCat.of A)) :
    (analyticRestrictionLocal 𝕜 A).pred (fun x : U => f x.1.1) :=
  fun x => ⟨V, hV, hAV x.1.2, f, hf, fun _ _ => rfl⟩

end Sheaf
