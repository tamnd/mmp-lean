/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Centres of valuations on a residue field

Let `f : X ⟶ Spec R` satisfy the existence part of the valuative criterion, for example a universally closed morphism. Let `x` be a point of `X`, and let `v` be a valuation of the residue field `κ(x)` that is at most one on the image of `R`. Then `v` has a centre on the closure of `x`: there is a point `p` with `x ⤳ p` such that the map `𝒪_{X,p} ⟶ κ(x)` sends the stalk into the valuation ring of `v`, and the maximal ideal into the maximal ideal of `v` (`AlgebraicGeometry.Scheme.exists_specializes_valuation_le_one`).

The proof applies the valuative criterion to the valuation ring of `v`. The lift sends the closed point to the centre, and its map of stalks gives the map to the valuation ring.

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

end AlgebraicGeometry.Scheme
