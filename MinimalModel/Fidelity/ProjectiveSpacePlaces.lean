/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectivePlanePlaces
import MinimalModel.Fidelity.ProjectiveSpaceDivisors
import MinimalModel.ForMathlib.TrdegKrullDim

/-!
# Places of curves on the projective space

This file studies the places of the curves of the projective space `ℙⁿ` over a field `k`. It is the third part of the check F2 of S22 (`TerminationLc4Rational`) on `ℙ⁴`. The method is the method of `MinimalModel/Fidelity/ProjectivePlanePlaces.lean` for `ℙ²`.

* Centres: each place of a curve of `ℙⁿ` has a centre on the curve, because `ℙⁿ` is proper over `k` (`MinimalModel.Place.exists_isPlaceCentre_projectiveSpace`).
* Heights: an open immersion does not lower the height of a point (`AlgebraicGeometry.height_le_height_of_isOpenImmersion`).
* The residue field at a curve `C` of `ℙⁿ`: a chart `𝔸ⁿ ⟶ ℙⁿ` contains `C` and a point of the closure of `C` other than `C`. The residue field is the quotient field of `k[T₀, ..., Tₙ₋₁]` modulo a prime `P` (`MinimalModel.exists_spaceRingHom_residueField`). The point of `𝔸ⁿ` at `P` has height one, so the Krull dimension of `k[T₀, ..., Tₙ₋₁] ⧸ P` is one. So the residue field is essentially of finite type over `k`, and its transcendence degree is one (`MinimalModel.essFiniteType_and_trdeg_residueField_projectiveSpace`). The general part is in `MinimalModel/ForMathlib/TrdegKrullDim.lean`: it uses Noether normalization, going up and incomparability.
* Poles: let `k` have characteristic zero. A nonzero function on a curve of `ℙⁿ` has finitely many zeros and finitely many poles (`MinimalModel.Place.finite_lt_one_projectiveSpace`, `MinimalModel.Place.finite_one_lt_projectiveSpace`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace AlgebraicGeometry

/-- An open immersion `f` does not lower the height of a point: the specializations of `y` go to distinct specializations of `f y`. -/
theorem height_le_height_of_isOpenImmersion {U X : Scheme.{u}} (f : U ⟶ X) [IsOpenImmersion f]
    (y : U) : height y ≤ height (f y) := by
  refine height_le_height_apply_of_strictMono f (fun a b hab => ?_) y
  refine ⟨(hab.1 : b ⤳ a).map f.continuous, fun h => hab.2 ?_⟩
  exact (f.isOpenEmbedding.isInducing.specializes_iff).mp h

end AlgebraicGeometry

namespace MinimalModel

variable {k : Type u} [Field k] {n : ℕ}

/-- Each place of a curve of `ℙⁿ` has a centre on the curve. -/
theorem Place.exists_isPlaceCentre_projectiveSpace {C : Curve (projectiveSpace k n)}
    (w : Place C) : ∃ p : (projectiveSpace k n).toScheme, ∃ h : C.1 ⤳ p, IsPlaceCentre w p h := by
  have := isProper_projectiveSpace k n
  exact w.exists_isPlaceCentre

/-- The height of a point of the affine space is the Krull dimension of `k[T₀, ..., Tₙ₋₁] ⧸ P`, where `P` is the prime of the point. -/
theorem AffSpace.ringKrullDim_quotient_toPrime (y : (affineSpace k n).toScheme) :
    ringKrullDim (SpaceRing k n ⧸ (AffSpace.toPrime y).asIdeal) = height y := by
  rw [ringKrullDim_quotient_eq_coheight, ← height_toDual]
  exact congrArg _ (height_orderIso (specOrderIsoPrimeSpectrum (CommRingCat.of (SpaceRing k n))) y)

/-- The residue field of `ℙⁿ` at a curve `C` is a quotient field of `k[T₀, ..., Tₙ₋₁]` modulo a prime `P`: there is a map `ρ` from `k[T₀, ..., Tₙ₋₁]` that extends the map from `k`, such that each element is a quotient `ρ a / ρ b`. The Krull dimension of `k[T₀, ..., Tₙ₋₁] ⧸ P` is one, where `P` is the kernel of `ρ`. Take a chart that contains a closed point `p` of the closure of `C`. Then the chart contains `C`, and the point of `C` in the chart has height one. -/
theorem exists_spaceRingHom_residueField (C : Curve (projectiveSpace k n)) :
    ∃ ρ : SpaceRing k n →+* (projectiveSpace k n).toScheme.residueField C.1,
      (∀ a : k, ρ (MvPolynomial.C a) = (projectiveSpace k n).toResidueField C.1 a) ∧
      (∀ z, ∃ a b, ρ b ≠ 0 ∧ z * ρ b = ρ a) ∧
      ringKrullDim (SpaceRing k n ⧸ RingHom.ker ρ) = 1 := by
  obtain ⟨c, hc⟩ := C
  have hmin : ¬ IsMin c := by
    rw [← height_eq_zero, hc]
    exact one_ne_zero
  obtain ⟨p, hpc⟩ := not_isMin_iff.mp hmin
  obtain ⟨i, y', rfl⟩ := exists_mem_range_spaceChart k n p
  obtain ⟨y, rfl⟩ : c ∈ Set.range (spaceChart k n i) :=
    (hpc.le : c ⤳ spaceChart k n i y').mem_open
      (spaceChart k n i).isOpenEmbedding.isOpen_range ⟨y', rfl⟩
  have hlt : y' < y := ⟨(spaceChart k n i).isOpenEmbedding.isInducing.specializes_iff.mp hpc.1,
    fun h => hpc.2 (h.map (spaceChart k n i).continuous)⟩
  let X := (projectiveSpace k n).toScheme
  let Y := (affineSpace k n).toScheme
  let f : Y ⟶ X := spaceChart k n i
  let e := stalkRingEquivOfIsOpenImmersion f y
  let ρ : SpaceRing k n →+* X.residueField (f y) :=
    (X.residue (f y)).hom.comp
      (e.symm.toRingHom.comp (algebraMap (SpaceRing k n) (Y.presheaf.stalk y)))
  have hmor : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (projectiveSpace k n).str.appTop ≫
      f.appTop = CommRingCat.ofHom (algebraMap k (SpaceRing k n)) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (SpaceRing k n))).inv := by
    rw [← Scheme.Hom.comp_appTop]
    change (Scheme.ΓSpecIso _).inv ≫ (spaceChart k n i ≫ PSpaceStr k n).appTop = _
    rw [spaceChart_comp_PSpaceStr]
    exact (Scheme.ΓSpecIso_inv_naturality _).symm
  have hker : RingHom.ker ρ = (AffSpace.toPrime y).asIdeal := by
    ext g
    rw [RingHom.mem_ker]
    have key : ∀ t, X.residue (f y) t = 0 ↔ t ∈ IsLocalRing.maximalIdeal _ :=
      fun t => IsLocalRing.residue_eq_zero_iff t
    change X.residue (f y) (e.symm (algebraMap _ _ g)) = 0 ↔ _
    rw [key, ← IsLocalization.AtPrime.to_map_mem_maximal_iff
      (Y.presheaf.stalk y) (AffSpace.toPrime y).asIdeal g, IsLocalRing.mem_maximalIdeal,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
    refine not_congr ⟨fun hu => ?_, fun hu => hu.map e.symm⟩
    have := hu.map e
    rwa [RingEquiv.apply_symm_apply] at this
  refine ⟨ρ, fun a => ?_, fun z => ?_, ?_⟩
  · change X.residue (f y) (e.symm (algebraMap (SpaceRing k n) (Y.presheaf.stalk y)
      (MvPolynomial.C a))) = X.residue (f y) (X.presheaf.germ ⊤ (f y) trivial
        ((projectiveSpace k n).toΓ a))
    congr 1
    rw [RingEquiv.symm_apply_eq]
    change Y.presheaf.germ ⊤ y trivial (AffSpace.toΓ k n (MvPolynomial.C a)) =
      f.stalkMap y (X.presheaf.germ ⊤ (f y) trivial ((projectiveSpace k n).toΓ a))
    refine Eq.trans ?_ (Scheme.Hom.germ_stalkMap_apply f ⊤ y trivial _).symm
    exact (congrArg (Y.presheaf.germ ⊤ y trivial) (congrArg (fun g => g.hom a) hmor)).symm
  · obtain ⟨s, rfl⟩ := X.residue_surjective (f y) z
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (AffSpace.toPrime y).asIdeal.primeCompl (e s)
    refine ⟨a, b, ?_, ?_⟩
    · exact (((IsLocalization.map_units (Y.presheaf.stalk y) b).map e.symm).map
        (X.residue (f y)).hom).ne_zero
    · change X.residue (f y) s *
          X.residue (f y) (e.symm (algebraMap _ _ (b : SpaceRing k n))) =
        X.residue (f y) (e.symm (algebraMap _ _ a))
      rw [← map_mul]
      congr 1
      rw [← hab, map_mul, RingEquiv.symm_apply_apply]
  · rw [hker, AffSpace.ringKrullDim_quotient_toPrime]
    have h := (height_le_height_of_isOpenImmersion (spaceChart k n i) y).trans_eq hc
    have h' : 1 ≤ height y := le_add_self.trans (height_add_one_le hlt)
    exact_mod_cast le_antisymm h h'

/-- The residue field of `ℙⁿ` at a curve is a `k`-algebra that is essentially of finite type, and its transcendence degree over `k` is one. -/
theorem essFiniteType_and_trdeg_residueField_projectiveSpace (C : Curve (projectiveSpace k n)) :
    letI := ((projectiveSpace k n).toResidueField C.1).toAlgebra
    Algebra.EssFiniteType k ((projectiveSpace k n).toScheme.residueField C.1) ∧
      Algebra.trdeg k ((projectiveSpace k n).toScheme.residueField C.1) = 1 := by
  let : Algebra k ((projectiveSpace k n).toScheme.residueField C.1) :=
    ((projectiveSpace k n).toResidueField C.1).toAlgebra
  obtain ⟨ρ, hρ, hs, hdim⟩ := exists_spaceRingHom_residueField C
  let ρ' : SpaceRing k n →ₐ[k] (projectiveSpace k n).toScheme.residueField C.1 :=
    { ρ with commutes' := fun a => hρ a }
  obtain ⟨m, hm, hm'⟩ := Algebra.exists_trdeg_eq_and_ringKrullDim_eq ρ' hs
  have h1 : m = 1 := by
    have h := hm'.symm.trans hdim
    exact_mod_cast h
  exact ⟨Algebra.essFiniteType_of_forall_eq_div ρ' hs, by rw [hm, h1, Nat.cast_one]⟩

/-- Let `k` have characteristic zero. A nonzero function on a curve of `ℙⁿ` has finitely many zeros: there are finitely many places `w` with `w f < 1`. -/
theorem Place.finite_lt_one_projectiveSpace [CharZero k] {C : Curve (projectiveSpace k n)}
    {f : (projectiveSpace k n).toScheme.residueField C.1} (hf : f ≠ 0) :
    {w : Place C | w.1 f < 1}.Finite := by
  let : Algebra k ((projectiveSpace k n).toScheme.residueField C.1) :=
    ((projectiveSpace k n).toResidueField C.1).toAlgebra
  obtain ⟨h1, h2⟩ := essFiniteType_and_trdeg_residueField_projectiveSpace C
  exact ((Valuation.finite_lt_one_of_trdeg_le_one h2.le hf).preimage
    Subtype.val_injective.injOn).subset fun w hw => ⟨w.2.1, w.2.2, hw⟩

/-- Let `k` have characteristic zero. A nonzero function on a curve of `ℙⁿ` has finitely many poles: there are finitely many places `w` with `w f > 1`. -/
theorem Place.finite_one_lt_projectiveSpace [CharZero k] {C : Curve (projectiveSpace k n)}
    {f : (projectiveSpace k n).toScheme.residueField C.1} (hf : f ≠ 0) :
    {w : Place C | 1 < w.1 f}.Finite := by
  refine (Place.finite_lt_one_projectiveSpace (inv_ne_zero hf)).subset fun w hw => ?_
  change w.1 f⁻¹ < 1
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ hw

end MinimalModel
