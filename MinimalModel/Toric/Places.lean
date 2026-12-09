/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.ProjIso
import MinimalModel.ForMathlib.FinitePoles
import MinimalModel.ForMathlib.OpenImmersionStalk
import MinimalModel.ForMathlib.TrdegKrullDim
import MinimalModel.ForMathlib.ValuativeCentre

/-!
# Places of curves on a toric variety

This file studies the places of the curves of the toric variety `X_Σ` of a fan, step D1 of milestone S6. The method is the method of `MinimalModel/Fidelity/ProjectiveSpacePlaces.lean` for `ℙⁿ`.

* Centres: let `X` be a normal variety that is universally closed over `k`. Then each place of a curve of `X` has a centre on the curve (`MinimalModel.Toric.Fan.exists_isPlaceCentre_of_universallyClosed`). The proof uses the valuative criterion. So each place of a curve of `X_Σ` has a centre when the fan is projective (`MinimalModel.Toric.Fan.IsProjectiveFan.exists_isPlaceCentre`), because `X_Σ` is then proper over `k`.
* The residue field at a curve `C` of `X_Σ`: a chart `U_σ ⟶ X_Σ` contains `C` and a point of the closure of `C` other than `C`. The residue field is the quotient field of `k[S_σ]` modulo a prime `P`, and the Krull dimension of `k[S_σ] ⧸ P` is one (`MinimalModel.Toric.Fan.exists_ringHom_residueField`). So the residue field is essentially of finite type over `k`, and its transcendence degree is one (`MinimalModel.Toric.Fan.essFiniteType_and_trdeg_residueField`).
* Finiteness: let `k` have characteristic zero. A nonzero function on a curve of `X_Σ` has finitely many zeros and finitely many poles (`MinimalModel.Toric.Fan.finite_place_lt_one`, `MinimalModel.Toric.Fan.finite_place_one_lt`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel.Toric.Fan

/-- Let `X` be a normal variety that is universally closed over `k`, for example proper. Then each place of a curve of `X` has a centre on the curve. -/
theorem exists_isPlaceCentre_of_universallyClosed {k : Type u} [Field k] {X : NormalVariety k}
    [UniversallyClosed X.str] {C : Curve X} (w : Place C) :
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

/-- An open immersion `f` does not lower the height of a point: the specializations of `y` go to distinct specializations of `f y`. -/
theorem height_le_height_of_isOpenImmersion {U X : Scheme.{u}} (f : U ⟶ X) [IsOpenImmersion f]
    (y : U) : height y ≤ height (f y) := by
  refine height_le_height_apply_of_strictMono f (fun a b hab => ?_) y
  refine ⟨(hab.1 : b ⤳ a).map f.continuous, fun h => hab.2 ?_⟩
  exact (f.isOpenEmbedding.isInducing.specializes_iff).mp h

variable {n : ℕ} (k : Type u) [Field k] {F : Fan n}

/-- The height of a point of the chart `U_σ` is the Krull dimension of `k[S_σ] ⧸ P`, where `P` is the prime of the point. -/
theorem ringKrullDim_quotient_affineToric (σ : PointedCone ℝ (NR n)) (y : affineToric k σ) :
    ringKrullDim (AddMonoidAlgebra k (dualMonoid σ) ⧸
      (y : PrimeSpectrum (AddMonoidAlgebra k (dualMonoid σ))).asIdeal) = height y := by
  let P : PrimeSpectrum (AddMonoidAlgebra k (dualMonoid σ)) := y
  change ringKrullDim (AddMonoidAlgebra k (dualMonoid σ) ⧸ P.asIdeal) = _
  rw [ringKrullDim_quotient_eq_coheight P, ← height_toDual]
  exact congrArg _ (height_orderIso
    (specOrderIsoPrimeSpectrum (CommRingCat.of (AddMonoidAlgebra k (dualMonoid σ)))) y)

/-- **The residue field of `X_Σ` at a curve `C` is a quotient field of a chart algebra.** There are a cone `σ` and a map `ρ` from `k[S_σ]` that extends the map from `k`, such that each element is a quotient `ρ a / ρ b`. The Krull dimension of `k[S_σ] ⧸ P` is one, where `P` is the kernel of `ρ`. Take a chart that contains a point `p` of the closure of `C` other than `C`. Then the chart contains `C`, and the point of `C` in the chart has height one. -/
theorem exists_ringHom_residueField (hF : F.cones.Nonempty) (C : Curve (F.toNormalVariety k hF)) :
    ∃ (σ : F.Cone) (ρ : AddMonoidAlgebra k (dualMonoid σ.1) →+*
        (F.toNormalVariety k hF).toScheme.residueField C.1),
      (∀ a : k, ρ (algebraMap k _ a) = (F.toNormalVariety k hF).toResidueField C.1 a) ∧
      (∀ z, ∃ a b, ρ b ≠ 0 ∧ z * ρ b = ρ a) ∧
      ringKrullDim (AddMonoidAlgebra k (dualMonoid σ.1) ⧸ RingHom.ker ρ) = 1 := by
  obtain ⟨c, hc⟩ := C
  have hmin : ¬ IsMin c := by
    rw [← height_eq_zero, hc]
    exact one_ne_zero
  obtain ⟨p, hpc⟩ := not_isMin_iff.mp hmin
  obtain ⟨σ, y', rfl⟩ := F.exists_toricChart_eq k p
  obtain ⟨y, rfl⟩ : c ∈ Set.range (F.toricChart k σ) :=
    (hpc.le : c ⤳ F.toricChart k σ y').mem_open
      (F.toricChart k σ).isOpenEmbedding.isOpen_range ⟨y', rfl⟩
  have hlt : y' < y := ⟨(F.toricChart k σ).isOpenEmbedding.isInducing.specializes_iff.mp hpc.1,
    fun h => hpc.2 (h.map (F.toricChart k σ).continuous)⟩
  let A := AddMonoidAlgebra k (dualMonoid σ.1)
  let X := (F.toNormalVariety k hF).toScheme
  let Y := affineToric k σ.1
  let f : Y ⟶ X := F.toricChart k σ
  let P : PrimeSpectrum A := y
  let : Algebra A (Y.presheaf.stalk y) :=
    ((Y.presheaf.germ ⊤ y _root_.trivial).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).toAlgebra
  have : IsLocalization.AtPrime (Y.presheaf.stalk y) P.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk A P
  have : IsOpenImmersion f := F.isOpenImmersion_toricChart k σ
  let e := stalkRingEquivOfIsOpenImmersion f y
  let ρ : A →+* X.residueField (f y) :=
    (X.residue (f y)).hom.comp (e.symm.toRingHom.comp (algebraMap A (Y.presheaf.stalk y)))
  have hmor : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (F.toNormalVariety k hF).str.appTop ≫
      f.appTop = CommRingCat.ofHom (algebraMap k A) ≫
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv := by
    rw [← Scheme.Hom.comp_appTop]
    change (Scheme.ΓSpecIso _).inv ≫ (F.toricChart k σ ≫ F.toricVarietyHom k).appTop = _
    rw [toricChart_toricVarietyHom]
    exact (Scheme.ΓSpecIso_inv_naturality _).symm
  have hker : RingHom.ker ρ = P.asIdeal := by
    ext g
    rw [RingHom.mem_ker]
    have key : ∀ t, X.residue (f y) t = 0 ↔ t ∈ IsLocalRing.maximalIdeal _ :=
      fun t => IsLocalRing.residue_eq_zero_iff t
    change X.residue (f y) (e.symm (algebraMap _ _ g)) = 0 ↔ _
    rw [key, ← IsLocalization.AtPrime.to_map_mem_maximal_iff (Y.presheaf.stalk y) P.asIdeal g,
      IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      mem_nonunits_iff]
    refine not_congr ⟨fun hu => ?_, fun hu => hu.map e.symm⟩
    have := hu.map e
    rwa [RingEquiv.apply_symm_apply] at this
  refine ⟨σ, ρ, fun a => ?_, fun z => ?_, ?_⟩
  · change X.residue (f y) (e.symm (algebraMap A (Y.presheaf.stalk y) (algebraMap k A a))) =
      X.residue (f y) (X.presheaf.germ ⊤ (f y) _root_.trivial ((F.toNormalVariety k hF).toΓ a))
    congr 1
    rw [RingEquiv.symm_apply_eq]
    change Y.presheaf.germ ⊤ y _root_.trivial ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
        (algebraMap k A a)) =
      f.stalkMap y (X.presheaf.germ ⊤ (f y) _root_.trivial ((F.toNormalVariety k hF).toΓ a))
    refine Eq.trans ?_ (Scheme.Hom.germ_stalkMap_apply f ⊤ y _root_.trivial _).symm
    exact (congrArg (Y.presheaf.germ ⊤ y _root_.trivial) (congrArg (fun g => g.hom a) hmor)).symm
  · obtain ⟨s, rfl⟩ := X.residue_surjective (f y) z
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj P.asIdeal.primeCompl (e s)
    refine ⟨a, b, ?_, ?_⟩
    · exact (((IsLocalization.map_units (Y.presheaf.stalk y) b).map e.symm).map
        (X.residue (f y)).hom).ne_zero
    · change X.residue (f y) s * X.residue (f y) (e.symm (algebraMap _ _ (b : A))) =
        X.residue (f y) (e.symm (algebraMap _ _ a))
      rw [← map_mul]
      congr 1
      rw [← hab, map_mul, RingEquiv.symm_apply_apply]
  · have h0 : ringKrullDim (A ⧸ P.asIdeal) = height y := ringKrullDim_quotient_affineToric k σ.1 y
    rw [hker, h0]
    have h := (height_le_height_of_isOpenImmersion (F.toricChart k σ) y).trans_eq hc
    have h' : 1 ≤ height y := le_add_self.trans (height_add_one_le hlt)
    exact_mod_cast le_antisymm h h'

/-- **The residue field of `X_Σ` at a curve** is a `k`-algebra that is essentially of finite type, and its transcendence degree over `k` is one. -/
theorem essFiniteType_and_trdeg_residueField (hF : F.cones.Nonempty)
    (C : Curve (F.toNormalVariety k hF)) :
    letI := ((F.toNormalVariety k hF).toResidueField C.1).toAlgebra
    Algebra.EssFiniteType k ((F.toNormalVariety k hF).toScheme.residueField C.1) ∧
      Algebra.trdeg k ((F.toNormalVariety k hF).toScheme.residueField C.1) = 1 := by
  let : Algebra k ((F.toNormalVariety k hF).toScheme.residueField C.1) :=
    ((F.toNormalVariety k hF).toResidueField C.1).toAlgebra
  obtain ⟨σ, ρ, hρ, hs, hdim⟩ := exists_ringHom_residueField k hF C
  have := (F.rational σ.1 σ.2).finiteType_dualMonoid k
  let ρ' : AddMonoidAlgebra k (dualMonoid σ.1) →ₐ[k]
      (F.toNormalVariety k hF).toScheme.residueField C.1 :=
    { ρ with commutes' := fun a => hρ a }
  obtain ⟨m, hm, hm'⟩ := Algebra.exists_trdeg_eq_and_ringKrullDim_eq ρ' hs
  have h1 : m = 1 := by
    have h := hm'.symm.trans hdim
    exact_mod_cast h
  obtain ⟨r, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp this
  refine ⟨Algebra.essFiniteType_of_forall_eq_div (ρ'.comp π) fun z => ?_,
    by rw [hm, h1, Nat.cast_one]⟩
  obtain ⟨a, b, hb, hab⟩ := hs z
  obtain ⟨a', rfl⟩ := hπ a
  obtain ⟨b', rfl⟩ := hπ b
  exact ⟨a', b', hb, hab⟩

/-- Let `k` have characteristic zero. **A nonzero function on a curve of `X_Σ` has finitely many zeros**: there are finitely many places `w` with `w f < 1`. -/
theorem finite_place_lt_one [CharZero k] (hF : F.cones.Nonempty)
    {C : Curve (F.toNormalVariety k hF)}
    {f : (F.toNormalVariety k hF).toScheme.residueField C.1} (hf : f ≠ 0) :
    {w : Place C | w.1 f < 1}.Finite := by
  let : Algebra k ((F.toNormalVariety k hF).toScheme.residueField C.1) :=
    ((F.toNormalVariety k hF).toResidueField C.1).toAlgebra
  obtain ⟨h1, h2⟩ := essFiniteType_and_trdeg_residueField k hF C
  exact ((Valuation.finite_lt_one_of_trdeg_le_one h2.le hf).preimage
    Subtype.val_injective.injOn).subset fun w hw => ⟨w.2.1, w.2.2, hw⟩

/-- Let `k` have characteristic zero. **A nonzero function on a curve of `X_Σ` has finitely many poles**: there are finitely many places `w` with `w f > 1`. -/
theorem finite_place_one_lt [CharZero k] (hF : F.cones.Nonempty)
    {C : Curve (F.toNormalVariety k hF)}
    {f : (F.toNormalVariety k hF).toScheme.residueField C.1} (hf : f ≠ 0) :
    {w : Place C | 1 < w.1 f}.Finite := by
  refine (finite_place_lt_one k hF (inv_ne_zero hf)).subset fun w hw => ?_
  change w.1 f⁻¹ < 1
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ hw

/-- **Each place of a curve of `X_Σ` has a centre on the curve** when the fan is projective, because `X_Σ` is then proper over `k`. -/
theorem IsProjectiveFan.exists_isPlaceCentre (h : F.IsProjectiveFan) (hF : F.cones.Nonempty)
    {C : Curve (F.toNormalVariety k hF)} (w : Place C) :
    ∃ p : (F.toNormalVariety k hF).toScheme, ∃ h : C.1 ⤳ p, IsPlaceCentre w p h := by
  have : IsProper (F.toNormalVariety k hF).str := h.isProper_toricVarietyHom k
  exact exists_isPlaceCentre_of_universallyClosed w

end MinimalModel.Toric.Fan
