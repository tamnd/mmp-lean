/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectivePlaneDivisors
import MinimalModel.ForMathlib.FinitePoles
import MinimalModel.ForMathlib.OpenImmersionStalk
import MinimalModel.ForMathlib.ValuativeCentre

/-!
# Places of curves on the projective plane

This file studies the places of the curves of the projective plane `ℙ²` over a field `k`.

* Centres: let `X` be universally closed over `k`, for example proper. Then each place of a curve of `X` has a centre on the curve (`MinimalModel.Place.exists_isPlaceCentre`). The proof uses the valuative criterion (`AlgebraicGeometry.Scheme.exists_specializes_valuation_le_one`). So each place of a curve of `ℙ²` has a centre (`MinimalModel.Place.exists_isPlaceCentre_projectivePlane`).
* The residue field at a curve `C` of `ℙ²`: a chart `𝔸² ⟶ ℙ²` contains `C`, and the residue field is the quotient field of `k[T₀, T₁]` modulo a nonzero prime (`MinimalModel.exists_planeRingHom_residueField`). The prime is not zero because the generic point of `ℙ²` has height two (`MinimalModel.height_genericPoint_projectivePlane`). So the residue field is essentially of finite type over `k`, and its transcendence degree is at most one (`MinimalModel.essFiniteType_and_trdeg_residueField`).
* Poles: let `k` have characteristic zero. A nonzero function on a curve of `ℙ²` has finitely many zeros and finitely many poles (`MinimalModel.Place.finite_lt_one_projectivePlane`, `MinimalModel.Place.finite_one_lt_projectivePlane`). The general part of the proof is in `MinimalModel/ForMathlib/FinitePoles.lean`: it uses the integral closure of `k[t]` in the function field, which is a Dedekind domain.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

section General

variable {k : Type u} [Field k] {X : NormalVariety k}

/-- Let `X` be universally closed over `k`, for example proper. Then each place of a curve of `X` has a centre on the curve. -/
theorem Place.exists_isPlaceCentre [UniversallyClosed X.str] {C : Curve X} (w : Place C) :
    ∃ p : X.toScheme, ∃ h : C.1 ⤳ p, IsPlaceCentre w p h := by
  have hf : ValuativeCriterion.Existence X.str := by
    have h : UniversallyClosed X.str := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  refine Scheme.exists_specializes_valuation_le_one X.str hf C.1 w.1 fun r => ?_
  change w.1 (X.toResidueField C.1 r) ≤ 1
  by_cases hr : r = 0
  · rw [hr, map_zero, map_zero]
    exact zero_le
  · exact (w.2.1 r hr).le

/-- The height of the generic point is the dimension of `X`. -/
theorem height_genericPoint (X : NormalVariety k) :
    (height (genericPoint X.toScheme) : WithBot ℕ∞) = topologicalKrullDim X.toScheme := by
  rw [topologicalKrullDim, krullDim_eq_of_orderIso irreducibleSetEquivPoints,
    krullDim_eq_iSup_height]
  refine le_antisymm (le_iSup (fun a : X.toScheme => (height a : WithBot ℕ∞)) _)
    (iSup_le fun a => ?_)
  exact WithBot.coe_le_coe.mpr (height_mono (genericPoint_specializes a))

end General

section ProjectivePlane

variable {k : Type u} [Field k]

/-- Each place of a curve of `ℙ²` has a centre on the curve. -/
theorem Place.exists_isPlaceCentre_projectivePlane {C : Curve (projectivePlane k)} (w : Place C) :
    ∃ p : (projectivePlane k).toScheme, ∃ h : C.1 ⤳ p, IsPlaceCentre w p h := by
  have := isProper_projectivePlane k
  exact w.exists_isPlaceCentre

/-- The generic point of `ℙ²` is not a curve: its height is two. -/
theorem height_genericPoint_projectivePlane :
    height (genericPoint (projectivePlane k).toScheme) = 2 := by
  have h := height_genericPoint (projectivePlane k)
  rw [topologicalKrullDim_projectivePlane] at h
  exact WithBot.coe_injective h

/-- The residue field of `ℙ²` at a curve `C` is a quotient field of `k[T₀, T₁]` modulo a nonzero prime: there is a map `ρ` from `k[T₀, T₁]` that extends the map from `k`, such that each element is a quotient `ρ a / ρ b`, and `ρ` sends a nonzero polynomial to zero. -/
theorem exists_planeRingHom_residueField (C : Curve (projectivePlane k)) :
    ∃ ρ : PlaneRing k →+* (projectivePlane k).toScheme.residueField C.1,
      (∀ a : k, ρ (MvPolynomial.C a) = (projectivePlane k).toResidueField C.1 a) ∧
      (∀ z, ∃ a b, ρ b ≠ 0 ∧ z * ρ b = ρ a) ∧ ∃ g, g ≠ 0 ∧ ρ g = 0 := by
  obtain ⟨c, hc⟩ := C
  obtain ⟨i, y, rfl⟩ := exists_mem_range_planeChart k c
  let X := (projectivePlane k).toScheme
  let Y := (affinePlane k).toScheme
  let f : Y ⟶ X := planeChart k i
  let e := stalkRingEquivOfIsOpenImmersion f y
  let ρ : PlaneRing k →+* X.residueField (f y) :=
    (X.residue (f y)).hom.comp
      (e.symm.toRingHom.comp (algebraMap (PlaneRing k) (Y.presheaf.stalk y)))
  have hmor : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (projectivePlane k).str.appTop ≫
      f.appTop = CommRingCat.ofHom (algebraMap k (PlaneRing k)) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (PlaneRing k))).inv := by
    rw [← Scheme.Hom.comp_appTop]
    change (Scheme.ΓSpecIso _).inv ≫ (planeChart k i ≫ P2Str k).appTop = _
    rw [planeChart_comp_P2Str]
    exact (Scheme.ΓSpecIso_inv_naturality _).symm
  refine ⟨ρ, fun a => ?_, fun z => ?_, ?_⟩
  · change X.residue (f y) (e.symm (algebraMap (PlaneRing k) (Y.presheaf.stalk y)
      (MvPolynomial.C a))) = X.residue (f y) (X.presheaf.germ ⊤ (f y) trivial
        ((projectivePlane k).toΓ a))
    congr 1
    rw [RingEquiv.symm_apply_eq]
    change Y.presheaf.germ ⊤ y trivial (toPlaneΓ k (MvPolynomial.C a)) =
      f.stalkMap y (X.presheaf.germ ⊤ (f y) trivial ((projectivePlane k).toΓ a))
    refine Eq.trans ?_ (Scheme.Hom.germ_stalkMap_apply f ⊤ y trivial _).symm
    exact (congrArg (Y.presheaf.germ ⊤ y trivial) (congrArg (fun g => g.hom a) hmor)).symm
  · obtain ⟨s, rfl⟩ := X.residue_surjective (f y) z
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (toPlanePrime y).asIdeal.primeCompl (e s)
    refine ⟨a, b, ?_, ?_⟩
    · exact (((IsLocalization.map_units (Y.presheaf.stalk y) b).map e.symm).map
        (X.residue (f y)).hom).ne_zero
    · change X.residue (f y) s * X.residue (f y) (e.symm (algebraMap _ _ (b : PlaneRing k))) =
        X.residue (f y) (e.symm (algebraMap _ _ a))
      rw [← map_mul]
      congr 1
      rw [← hab, map_mul, RingEquiv.symm_apply_apply]
  · have hne : (toPlanePrime y).asIdeal ≠ ⊥ := by
      intro hbot
      have hgen : IsGenericPoint y (⊤ : Set Y) := by
        rw [isGenericPoint_iff_specializes]
        intro z
        simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
        change toPlanePrime y ⤳ toPlanePrime z
        rw [← PrimeSpectrum.le_iff_specializes]
        change (toPlanePrime y).asIdeal ≤ (toPlanePrime z).asIdeal
        rw [hbot]
        exact bot_le
      have h1 : y = genericPoint Y := hgen.eq (genericPoint_spec Y)
      have h2 : f y = genericPoint X := h1 ▸ genericPoint_eq_of_isOpenImmersion f
      have h3 : height (genericPoint X) = 1 := h2 ▸ hc
      rw [height_genericPoint_projectivePlane] at h3
      exact absurd h3 (by decide)
    obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨g, hg0, ?_⟩
    change X.residue (f y) (e.symm (algebraMap _ _ g)) = 0
    have hm : algebraMap (PlaneRing k) (Y.presheaf.stalk y) g ∈ IsLocalRing.maximalIdeal _ :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (toPlanePrime y).asIdeal g).mpr hg
    have hm' : e.symm (algebraMap _ _ g) ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (f y)) :=
      (IsLocalRing.mem_maximalIdeal _).mpr fun hu => (IsLocalRing.mem_maximalIdeal _).mp hm <| by
        have := hu.map e
        rwa [RingEquiv.apply_symm_apply] at this
    exact (IsLocalRing.residue_eq_zero_iff _).mpr hm'

/-- The residue field of `ℙ²` at a curve is a `k`-algebra that is essentially of finite type, and its transcendence degree over `k` is at most one. -/
theorem essFiniteType_and_trdeg_residueField (C : Curve (projectivePlane k)) :
    letI := ((projectivePlane k).toResidueField C.1).toAlgebra
    Algebra.EssFiniteType k ((projectivePlane k).toScheme.residueField C.1) ∧
      Algebra.trdeg k ((projectivePlane k).toScheme.residueField C.1) ≤ 1 := by
  let : Algebra k ((projectivePlane k).toScheme.residueField C.1) :=
    ((projectivePlane k).toResidueField C.1).toAlgebra
  obtain ⟨ρ, hρ, hs, g, hg, hρg⟩ := exists_planeRingHom_residueField C
  let ρ' : PlaneRing k →ₐ[k] (projectivePlane k).toScheme.residueField C.1 :=
    { ρ with commutes' := fun a => hρ a }
  exact essFiniteType_and_trdeg_le_one ρ' hs hg hρg

/-- Let `k` have characteristic zero. A nonzero function on a curve of `ℙ²` has finitely many zeros: there are finitely many places `w` with `w f < 1`. -/
theorem Place.finite_lt_one_projectivePlane [CharZero k] {C : Curve (projectivePlane k)}
    {f : (projectivePlane k).toScheme.residueField C.1} (hf : f ≠ 0) :
    {w : Place C | w.1 f < 1}.Finite := by
  let : Algebra k ((projectivePlane k).toScheme.residueField C.1) :=
    ((projectivePlane k).toResidueField C.1).toAlgebra
  obtain ⟨h1, h2⟩ := essFiniteType_and_trdeg_residueField C
  exact ((Valuation.finite_lt_one_of_trdeg_le_one h2 hf).preimage
    Subtype.val_injective.injOn).subset fun w hw => ⟨w.2.1, w.2.2, hw⟩

/-- Let `k` have characteristic zero. A nonzero function on a curve of `ℙ²` has finitely many poles: there are finitely many places `w` with `w f > 1`. -/
theorem Place.finite_one_lt_projectivePlane [CharZero k] {C : Curve (projectivePlane k)}
    {f : (projectivePlane k).toScheme.residueField C.1} (hf : f ≠ 0) :
    {w : Place C | 1 < w.1 f}.Finite := by
  refine (Place.finite_lt_one_projectivePlane (inv_ne_zero hf)).subset fun w hw => ?_
  change w.1 f⁻¹ < 1
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ hw

end ProjectivePlane

end MinimalModel
