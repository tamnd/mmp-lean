/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectiveSpaceSections
import MinimalModel.ForMathlib.ClosedPointResidueField
import MinimalModel.ForMathlib.FunctionFieldSections
import MinimalModel.Statements.Termination

/-!
# Fidelity: the check F2 of S22 on the projective space

Check F2 of spec 06.3 asks for an instance of the hypotheses of each statement. This file is the last part of the check F2 of S22 (`TerminationLc4Rational`) on `ℙ⁴`. Let `k` be algebraically closed of characteristic zero. The model `(ℙ⁴, 0)` is an lc pair of dimension 4 with a rational boundary, and it has no infinite program, because it has no step of a program.

* Let `f : X ⟶ Z` be a morphism over `k` that gives an isomorphism of the sections over an open set `V` of `Z`. Let `x` be a point of `X` such that `z = f x` is a closed point of `V`. Then each function on `X` that is regular on `f⁻¹ V` is a constant modulo the functions that vanish at `x` (`MinimalModel.exists_sub_mem_vanishAt_of_isIso_app`). The function is a section `t` on `f⁻¹ V`, and `t` comes from a section `t'` on `V`. The residue field at `z` is `k`, so the germ of `t'` at `z` is a constant `c` modulo the maximal ideal. The map of stalks at `x` is local, so `t - c` vanishes at `x`.
* Let `s` be a step of a program from `(ℙⁿ⁺¹, 0)`. Its contraction `f` contracts a curve `C` to a closed point `z`. Let `V` be an affine open set that contains `z`. By the Hartogs property and the first item, each function with no pole on `f⁻¹ V` is a constant modulo the functions that vanish at `C`. So each function with no pole on `f⁻¹ V` is a constant (`MinimalModel.exists_eq_algebraMap_of_sub_mem_vanishAt`), and the sections on `V` are the constants. Then `V` is the point `z`. The contraction is an isomorphism over a nonempty open set `U`, and `U` contains `z` because `Z` is irreducible. But `f` sends `C` and a point of the closure of `C` to `z`, which is a contradiction (`MinimalModel.not_isMMPStep_projectiveSpacePairModel`).
* F2 for S22: the model `(ℙ⁴, 0)` has dimension 4, it is lc, its boundary is rational, and it has no infinite program (`MinimalModel.projectiveSpacePairModel_terminates`).

The general facts are in `MinimalModel/ForMathlib/FunctionFieldSections.lean` (a rational function that is regular on an open set is a section) and `MinimalModel/ForMathlib/ClosedPointResidueField.lean` (the residue field at a closed point).
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## Functions near a contracted point -/

section Contraction

variable {X Z : NormalVariety k}

/-- Let `k` be algebraically closed. At a closed point `z` of `Z`, the map from `k` to the residue field is onto. -/
theorem NormalVariety.toResidueField_surjective [IsAlgClosed k] (Z : NormalVariety k)
    {z : Z.toScheme} (hz : IsClosed {z}) : Function.Surjective (Z.toResidueField z) :=
  surjective_residue_germ_appTop Z.str z hz

/-- A morphism over `k` sends the constant `c` on `Z` to the constant `c` on `X`. -/
theorem appTop_toΓ {f : X.toScheme ⟶ Z.toScheme} (hf : f ≫ Z.str = X.str) (c : k) :
    f.appTop (Z.toΓ c) = X.toΓ c := by
  change (Z.str.appTop ≫ f.appTop) _ = X.str.appTop _
  rw [← Scheme.Hom.comp_appTop, hf]

/-- Let `f : X ⟶ Z` be a morphism over `k`, with `k` algebraically closed, such that `f` gives an isomorphism of the sections over the open set `V` of `Z`. Let `x` be a point of `X` such that `f x` is a closed point of `V`. Then each function on `X` that is regular on `f⁻¹ V` is a constant modulo the functions that vanish at `x`. -/
theorem exists_sub_mem_vanishAt_of_isIso_app [IsAlgClosed k] {f : X.toScheme ⟶ Z.toScheme}
    (hf : f ≫ Z.str = X.str) {V : Z.toScheme.Opens} (hV : IsIso (f.app V)) {x : X.toScheme}
    (hx : IsClosed {f.base x}) (hxV : f.base x ∈ V) {φ : FF X}
    (h : ∀ w ∈ f ⁻¹ᵁ V, φ ∈ stalkSubring w) : ∃ c : k, φ - algebraMap k (FF X) c ∈ vanishAt x := by
  have : Nonempty (f ⁻¹ᵁ V) := ⟨⟨x, hxV⟩⟩
  obtain ⟨t, ht⟩ := Scheme.exists_germToFunctionField_eq (f ⁻¹ᵁ V) φ fun w hw =>
    RingHom.mem_range.mp (h w hw)
  obtain ⟨t', rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.app V)).2 t
  obtain ⟨c, hc⟩ := Z.toResidueField_surjective hx
    (Z.toScheme.residue _ (Z.toScheme.presheaf.germ V _ hxV t'))
  have hm : Z.toScheme.presheaf.germ V _ hxV t' - Z.toScheme.presheaf.germ ⊤ _ trivial (Z.toΓ c) ∈
      IsLocalRing.maximalIdeal (Z.toScheme.presheaf.stalk (f.base x)) := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hc.symm
  refine ⟨c, f.stalkMap x (Z.toScheme.presheaf.germ V _ hxV t' -
    Z.toScheme.presheaf.germ ⊤ _ trivial (Z.toΓ c)), ?_, ?_⟩
  · exact (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
      (IsLocalRing.mem_maximalIdeal _).mp hm (isUnit_of_map_unit _ _ hu)
  · have : Nonempty (f ⁻¹ᵁ ⊤) := ⟨⟨x, trivial⟩⟩
    rw [map_sub, map_sub, Scheme.Hom.germ_stalkMap_apply f V x hxV,
      Scheme.Hom.germ_stalkMap_apply f ⊤ x trivial]
    refine congrArg₂ (· - ·) ((Scheme.algebraMap_germ_eq_germToFunctionField (X := X.toScheme)
      (U := f ⁻¹ᵁ V) hxV _).trans ht) ?_
    exact (congrArg (fun a => algebraMap _ (FF X) (X.toScheme.presheaf.germ (f ⁻¹ᵁ ⊤) x trivial a))
      (appTop_toΓ hf c)).trans
      (Scheme.algebraMap_germ_eq_germToFunctionField (X := X.toScheme) (U := f ⁻¹ᵁ ⊤) trivial _)

end Contraction

/-! ## No step of a program from the projective space -/

section Step

variable {n : ℕ}

/-- Let `k` be algebraically closed of characteristic zero. No step of a program starts at `(ℙⁿ⁺¹, 0)`. The contraction `f` of a step contracts a curve `C` to a closed point `z`. Let `V` be an affine open set that contains `z`. Each function with no pole on `f⁻¹ V` is a constant, so the sections on `V` are the constants and `V` is the point `z`. The contraction is an isomorphism over a nonempty open set, which contains `z`. But `f` sends `C` and a point of the closure of `C` to `z`. -/
theorem not_isMMPStep_projectiveSpacePairModel [IsAlgClosed k] [CharZero k] (B : PairModel k) :
    ¬ IsMMPStep (projectiveSpacePairModel k n) B := by
  rintro ⟨s⟩
  obtain ⟨C₀, hC₀, -⟩ := s.extremal
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, -⟩ := s.Z.toScheme.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (s.f.base C₀.1)) isOpen_univ
  have hVi : IsIso (s.f.app V) := s.contraction_f.2 V
  have : Nonempty (s.f ⁻¹ᵁ V) := ⟨⟨C₀.1, hzV⟩⟩
  have : Nonempty V := ⟨⟨_, hzV⟩⟩
  -- each function with no pole on `f⁻¹ V` is a constant modulo the functions that vanish at `C`
  have hH : ∀ φ : FF (projectiveSpace k (n + 1)), φ ≠ 0 →
      (∀ P : PrimeDivisor (projectiveSpace k (n + 1)), P.1 ∈ s.f ⁻¹ᵁ V → 0 ≤ ordAt φ P) →
      ∃ c : k, φ - algebraMap k _ c ∈ vanishAt C₀.1 := fun φ hφ h =>
    exists_sub_mem_vanishAt_of_isIso_app s.over_f hVi hC₀ hzV fun w hw =>
      isHartogsAt_projectiveSpace w φ hφ fun Q hQ => h Q (hQ.mem_open (s.f ⁻¹ᵁ V).isOpen hw)
  -- so each section on `f⁻¹ V` is a constant
  have hconst : ∀ t : Γ((projectiveSpacePairModel k n).X.toScheme, s.f ⁻¹ᵁ V), ∃ c : k,
      (projectiveSpacePairModel k n).X.toScheme.germToFunctionField (s.f ⁻¹ᵁ V) t =
        algebraMap k _ c := by
    intro t
    by_cases ht : (projectiveSpacePairModel k n).X.toScheme.germToFunctionField (s.f ⁻¹ᵁ V) t = 0
    · exact ⟨0, by rw [ht, map_zero]⟩
    · exact exists_eq_algebraMap_of_sub_mem_vanishAt C₀ (s.f ⁻¹ᵁ V).isOpen hzV hH ht fun P hP =>
        (mem_stalkSubring_iff P ht).mp
          ⟨_, Scheme.algebraMap_germ_eq_germToFunctionField _ hP t⟩
  -- so the sections on `V` are the constants
  let ψ : k →+* Γ(s.Z.toScheme, V) :=
    (s.Z.toScheme.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom.comp s.Z.toΓ
  have hψ : ∀ c, (projectiveSpacePairModel k n).X.toScheme.germToFunctionField (s.f ⁻¹ᵁ V)
      (s.f.app V (ψ c)) = algebraMap k _ c := by
    intro c
    change (projectiveSpacePairModel k n).X.toScheme.germToFunctionField (s.f ⁻¹ᵁ V)
      ((s.Z.toScheme.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ s.f.app V) (s.Z.toΓ c)) = _
    rw [Scheme.Hom.naturality, ConcreteCategory.comp_apply, TopCat.Presheaf.germ_res_apply]
    change (projectiveSpacePairModel k n).X.toScheme.presheaf.germ ⊤ _ _ (s.f.appTop (s.Z.toΓ c)) = _
    rw [appTop_toΓ s.over_f]
    rfl
  have hsurj : Function.Surjective ψ := by
    intro t'
    obtain ⟨c, hc⟩ := hconst (s.f.app V t')
    refine ⟨c, (ConcreteCategory.bijective_of_isIso (s.f.app V)).1 ?_⟩
    exact Scheme.germToFunctionField_injective _ _ ((hψ c).trans hc.symm)
  have hfield : IsField Γ(s.Z.toScheme, V) :=
    MulEquiv.isField (Field.toIsField k) (RingEquiv.ofBijective ψ ⟨ψ.injective, hsurj⟩).symm
  have : Subsingleton (PrimeSpectrum Γ(s.Z.toScheme, V)) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr hfield
  -- so `V` is the point `z`
  have hVz : ∀ w ∈ V, w = s.f.base C₀.1 := by
    intro w hw
    have hw' : w ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hw
    have hz' : s.f.base C₀.1 ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hzV
    obtain ⟨p, rfl⟩ := hw'
    obtain ⟨q, hq⟩ := hz'
    rw [← hq, Subsingleton.elim (α := PrimeSpectrum Γ(s.Z.toScheme, V)) p q]
  -- the contraction is an isomorphism over an open set that contains `z`
  obtain ⟨U, hU, hUi⟩ := s.birational_f
  obtain ⟨w, hwU, hwV⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen hU ⟨_, hzV⟩
  have hzU : s.f.base C₀.1 ∈ U := hVz w hwV ▸ hwU
  -- a point of the closure of `C`
  have hmin : ¬ IsMin C₀.1 := by
    rw [← height_eq_zero, C₀.2]
    exact one_ne_zero
  obtain ⟨p, hp⟩ := not_isMin_iff.mp hmin
  have hpz : s.f.base p = s.f.base C₀.1 := by
    have h1 : s.f.base C₀.1 ⤳ s.f.base p := hp.le.map s.f.continuous
    rw [specializes_iff_mem_closure, hC₀.closure_eq] at h1
    exact h1
  have hpU : s.f.base p ∈ U := hpz ▸ hzU
  have h2 := (s.f ∣_ U).isOpenEmbedding.injective (a₁ := ⟨p, hpU⟩) (a₂ := ⟨C₀.1, hzU⟩)
    (Subtype.ext ((morphismRestrict_base_coe s.f U ⟨p, hpU⟩).trans
      (hpz.trans (morphismRestrict_base_coe s.f U ⟨C₀.1, hzU⟩).symm)))
  exact hp.ne (congrArg Subtype.val h2)

/-- Let `k` be algebraically closed of characteristic zero. The model `(ℙⁿ⁺¹, 0)` has no infinite program, because no step starts at it. -/
theorem not_hasInfiniteProgram_projectiveSpacePairModel [IsAlgClosed k] [CharZero k] :
    ¬ HasInfiniteProgram (projectiveSpacePairModel k n) := by
  rintro ⟨model, h0, hs⟩
  have h := hs 0
  rw [h0] at h
  exact not_isMMPStep_projectiveSpacePairModel _ h

/-- The boundary of `(ℙⁿ⁺¹, 0)` is rational. -/
theorem projectiveSpacePair_isRationalBoundary :
    (projectiveSpacePair k n).IsRationalBoundary := fun _ => ⟨0, by simp [projectiveSpacePair]⟩

variable (k) in
/-- F2 for S22: let `k` be algebraically closed of characteristic zero. The model `(ℙ⁴, 0)` has dimension 4, it is lc, its boundary is rational, and it has no infinite program. -/
theorem projectiveSpacePairModel_terminates [IsAlgClosed k] [CharZero k] :
    (projectiveSpacePairModel k 3).X.dim = 4 ∧ IsLc (projectiveSpacePairModel k 3).P ∧
      (projectiveSpacePairModel k 3).P.IsRationalBoundary ∧
      ¬ HasInfiniteProgram (projectiveSpacePairModel k 3) :=
  ⟨projectiveSpacePairModel_dim, projectiveSpacePair_isLc, projectiveSpacePair_isRationalBoundary,
    not_hasInfiniteProgram_projectiveSpacePairModel⟩

end Step

end MinimalModel
