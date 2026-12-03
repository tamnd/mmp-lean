/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Centres of valuations on a residue field

Let `f : X ⟶ Spec R` satisfy the existence part of the valuative criterion, for example a universally closed morphism. Let `x` be a point of `X`, and let `v` be a valuation of the residue field `κ(x)` that is at most one on the image of `R`. Then `v` has a centre on the closure of `x`: there is a point `p` with `x ⤳ p` such that the map `𝒪_{X,p} ⟶ κ(x)` sends the stalk into the valuation ring of `v`, and the maximal ideal into the maximal ideal of `v` (`AlgebraicGeometry.Scheme.exists_specializes_valuation_le_one`).

The proof applies the valuative criterion to the valuation ring of `v`. The lift sends the closed point to the centre, and its map of stalks gives the map to the valuation ring.

Let `f` satisfy the uniqueness part of the valuative criterion, for example a separated morphism. Then the centre is unique (`AlgebraicGeometry.Scheme.eq_of_specializes_valuation_le_one`). A centre `p` gives a morphism from the spectrum of the valuation ring of `v` to `X`, through the stalk at `p`, that sends the closed point to `p`. Two centres give two lifts of the same square, and the valuative criterion makes them equal.

This is a general fact that is not in Mathlib. It can go upstream.
-/

universe u

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {R : CommRingCat.{u}}

/-- The map from the base ring `R` to the residue field at `x`. -/
noncomputable def residueOfBase (f : X ⟶ Spec R) (x : X) : R ⟶ X.residueField x :=
  (ΓSpecIso R).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x trivial ≫ X.residue x

/-- The map `Spec κ(x) ⟶ X ⟶ Spec R` is the spectrum of `residueOfBase f x`. -/
theorem SpecMap_residueOfBase (f : X ⟶ Spec R) (x : X) :
    Spec.map (residueOfBase f x) = X.fromSpecResidueField x ≫ f := by
  refine ext_of_isAffine ?_
  rw [← cancel_mono (ΓSpecIso (X.residueField x)).hom, ΓSpecIso_naturality, Hom.comp_appTop,
    fromSpecResidueField, Hom.comp_appTop, fromSpecStalk_appTop, residueOfBase]
  simp

/-- Let `f : X ⟶ Spec R` satisfy the existence part of the valuative criterion, and let `v` be a valuation of `κ(x)` that is at most one on the image of `R`. Then there is a point `p` with `x ⤳ p` such that the map `𝒪_{X,p} ⟶ κ(x)` sends the stalk into the valuation ring of `v`, and the maximal ideal of the stalk into the maximal ideal of `v`. -/
theorem exists_specializes_valuation_le_one (f : X ⟶ Spec R)
    (hf : ValuativeCriterion.Existence f) (x : X) {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation (X.residueField x) Γ₀) (hv : ∀ r, v (residueOfBase f x r) ≤ 1) :
    ∃ p : X, ∃ h : x ⤳ p,
      (∀ s, v ((X.presheaf.stalkSpecializes h ≫ X.residue x) s) ≤ 1) ∧
      ∀ s ∈ maximalIdeal (X.presheaf.stalk p),
        v ((X.presheaf.stalkSpecializes h ≫ X.residue x) s) < 1 := by
  let O := v.valuationSubring
  let a : R ⟶ CommRingCat.of O :=
    CommRingCat.ofHom ((residueOfBase f x).hom.codRestrict O fun r => hv r)
  have ha : a ≫ CommRingCat.ofHom (algebraMap O (X.residueField x)) = residueOfBase f x := rfl
  let S : ValuativeCommSq f :=
    { R := O
      K := X.residueField x
      i₁ := X.fromSpecResidueField x
      i₂ := Spec.map a
      commSq := ⟨by rw [← SpecMap_residueOfBase, ← ha, Spec.map_comp]⟩ }
  obtain ⟨⟨l, hl, -⟩⟩ := hf S
  change Spec.map (CommRingCat.ofHom (algebraMap O (X.residueField x))) ≫ l =
    X.fromSpecResidueField x at hl
  let p := l (closedPoint O)
  let y : Spec (CommRingCat.of (X.residueField x)) := closedPoint (X.residueField x)
  have hx : l (Spec.map (CommRingCat.ofHom (algebraMap O (X.residueField x))) y) = x := by
    rw [← Hom.comp_apply, hl, fromSpecResidueField_apply]
  have h : x ⤳ p := hx ▸ (specializes_closedPoint _).map l.continuous
  let φ := stalkClosedPointTo l
  have hφ : φ ≫ CommRingCat.ofHom (algebraMap O (X.residueField x)) =
      X.presheaf.stalkSpecializes h ≫ X.residue x := by
    refine Spec.map_injective ((cancel_mono (X.fromSpecStalk p)).mp ?_)
    rw [Spec.map_comp, Category.assoc, Spec_stalkClosedPointTo_fromSpecStalk, hl, Spec.map_comp,
      Category.assoc, SpecMap_stalkSpecializes_fromSpecStalk]
    rfl
  have hval : ∀ s, (X.presheaf.stalkSpecializes h ≫ X.residue x) s = (φ s : X.residueField x) :=
    fun s => (congrArg (fun g => g.hom s) hφ).symm
  refine ⟨p, h, fun s => ?_, fun s hs => ?_⟩
  · rw [hval]
    exact (φ s).2
  · rw [hval]
    have hn : φ s ∈ maximalIdeal O := map_nonunit φ.hom s hs
    refine lt_of_le_of_ne (φ s).2 fun h1 => hn ?_
    have h0 : (φ s : X.residueField x) ≠ 0 := fun h0 => by
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    refine isUnit_iff_exists_inv.mpr ⟨⟨(φ s : X.residueField x)⁻¹, ?_⟩, Subtype.ext ?_⟩
    · exact (v.mem_valuationSubring_iff _).mpr (by rw [map_inv₀, h1, inv_one])
    · exact mul_inv_cancel₀ h0

/-- Let `p` be a centre of `v` on the closure of `x`. Then there is a morphism `l` from the spectrum of the valuation ring of `v` to `X` that sends the closed point to `p`. The composition of `Spec κ(x) ⟶ Spec O` and `l` is the point `x`. -/
theorem exists_lift_of_specializes {x : X} {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation (X.residueField x) Γ₀) {p : X} (h : x ⤳ p)
    (hle : ∀ s, v ((X.presheaf.stalkSpecializes h ≫ X.residue x) s) ≤ 1)
    (hlt : ∀ s ∈ maximalIdeal (X.presheaf.stalk p),
      v ((X.presheaf.stalkSpecializes h ≫ X.residue x) s) < 1) :
    ∃ l : Spec (CommRingCat.of v.valuationSubring) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap v.valuationSubring (X.residueField x))) ≫ l =
        X.fromSpecResidueField x ∧ l (closedPoint v.valuationSubring) = p := by
  let φ : X.presheaf.stalk p ⟶ CommRingCat.of v.valuationSubring :=
    CommRingCat.ofHom ((X.presheaf.stalkSpecializes h ≫ X.residue x).hom.codRestrict
      v.valuationSubring fun s => (v.mem_valuationSubring_iff _).mpr (hle s))
  have : IsLocalHom φ.hom := by
    refine ⟨fun s hs => ?_⟩
    by_contra hns
    have h1 := hlt s ((mem_maximalIdeal s).mpr hns)
    obtain ⟨b, hb⟩ := hs.exists_right_inv
    have hb' : (X.presheaf.stalkSpecializes h ≫ X.residue x) s * (b : X.residueField x) = 1 :=
      congrArg Subtype.val hb
    have hvb : v (b : X.residueField x) ≤ 1 := (v.mem_valuationSubring_iff _).mp b.2
    have h2 := congrArg v hb'
    rw [map_mul, map_one] at h2
    exact absurd h2 ((mul_le_of_le_one_right' hvb).trans_lt h1).ne
  have e : φ ≫ CommRingCat.ofHom (algebraMap v.valuationSubring (X.residueField x)) =
      X.presheaf.stalkSpecializes h ≫ X.residue x :=
    CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  refine ⟨Spec.map φ ≫ X.fromSpecStalk p, ?_, ?_⟩
  · rw [← Category.assoc, ← Spec.map_comp, e, Spec.map_comp, Category.assoc,
      SpecMap_stalkSpecializes_fromSpecStalk]
    rfl
  · have h1 : Spec.map φ (closedPoint v.valuationSubring) = closedPoint (X.presheaf.stalk p) :=
      comap_closedPoint φ.hom
    show X.fromSpecStalk p (Spec.map φ (closedPoint v.valuationSubring)) = p
    rw [h1, fromSpecStalk_closedPoint]

/-- Let `f : X ⟶ Spec R` satisfy the uniqueness part of the valuative criterion, for example a separated morphism. Let `v` be a valuation of `κ(x)`. Then `v` has at most one centre on the closure of `x`: two points `p` and `p'` that satisfy the conclusion of `exists_specializes_valuation_le_one` are equal. -/
theorem eq_of_specializes_valuation_le_one (f : X ⟶ Spec R)
    (hf : ValuativeCriterion.Uniqueness f) (x : X) {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation (X.residueField x) Γ₀) {p p' : X}
    (h : x ⤳ p) (h' : x ⤳ p')
    (hle : ∀ s, v ((X.presheaf.stalkSpecializes h ≫ X.residue x) s) ≤ 1)
    (hlt : ∀ s ∈ maximalIdeal (X.presheaf.stalk p),
      v ((X.presheaf.stalkSpecializes h ≫ X.residue x) s) < 1)
    (hle' : ∀ s, v ((X.presheaf.stalkSpecializes h' ≫ X.residue x) s) ≤ 1)
    (hlt' : ∀ s ∈ maximalIdeal (X.presheaf.stalk p'),
      v ((X.presheaf.stalkSpecializes h' ≫ X.residue x) s) < 1) : p = p' := by
  obtain ⟨l, hl, hlp⟩ := exists_lift_of_specializes v h hle hlt
  obtain ⟨l', hl', hlp'⟩ := exists_lift_of_specializes v h' hle' hlt'
  have h2 : l ≫ f = l' ≫ f := by
    obtain ⟨a, ha⟩ := Spec.map_surjective (l ≫ f)
    obtain ⟨b, hb⟩ := Spec.map_surjective (l' ≫ f)
    have hab : Spec.map (a ≫ CommRingCat.ofHom
          (algebraMap v.valuationSubring (X.residueField x))) =
        Spec.map (b ≫ CommRingCat.ofHom (algebraMap v.valuationSubring (X.residueField x))) := by
      rw [Spec.map_comp, Spec.map_comp, ha, hb, ← Category.assoc, ← Category.assoc, hl, hl']
    have hab' := Spec.map_injective hab
    have hab'' : a = b :=
      CommRingCat.hom_ext (RingHom.ext fun s => Subtype.ext (congrArg (fun g => g.hom s) hab'))
    rw [← ha, ← hb, hab'']
  let S : ValuativeCommSq f :=
    { R := v.valuationSubring
      K := X.residueField x
      i₁ := X.fromSpecResidueField x
      i₂ := l' ≫ f
      commSq := ⟨(congrArg (fun g => g ≫ f) hl').symm.trans (Category.assoc _ _ _)⟩ }
  have hu : Subsingleton S.commSq.LiftStruct := hf S
  have hll : (⟨l, hl, h2⟩ : S.commSq.LiftStruct) = ⟨l', hl', rfl⟩ := Subsingleton.elim _ _
  have hll' : l = l' := congrArg CommSq.LiftStruct.l hll
  calc p = l (closedPoint v.valuationSubring) := hlp.symm
    _ = l' (closedPoint v.valuationSubring) := by rw [hll']
    _ = p' := hlp'

end AlgebraicGeometry.Scheme
