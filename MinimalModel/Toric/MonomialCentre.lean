/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.MonomialValuation

/-!
# The centre of a monomial valuation

The second part of step E2 of milestone S6. Let `σ` be a cone of the fan `Σ` and let `u` be a
primitive lattice point of the relative interior of `σ`. Then the centre of the monomial valuation
`v_u` on `X_Σ` is the generic point `x_σ` of the orbit closure `V(σ)`: the point of the chart
`U_σ = Spec k[S_σ]` with the prime `I_σ`.

The relative interior is given by lattice data: `u ∈ σ`, and each `m ∈ S_σ` with `⟨m, u⟩ = 0` is
orthogonal to `σ`.

* The stalk of `X_Σ` at the point of `U_σ` with the prime `I_τ`, for a subcone `τ ≤ σ`, is the
  localization of `k[S_σ]` at `I_τ` (`Fan.isLocalization_chartStalkHom`), and the map to the
  function field is the map `k[S_σ] → k[M]` (`Fan.algebraMap_chartStalkHom`).
* The map `k[S_σ] → k[S_u]` sends `I_σ` into the orbit ideal of `cone(u)`, and its complement
  into the complement (`Fan.orbitProj_dualMonoidMap`). With the values of `v_u` on `k[S_u]`, this
  gives the centre (`Fan.isCentre_monomialValuation`).

## Main results

* `MinimalModel.Toric.Fan.isCentre_monomialValuation`: the point `x_σ` is a centre of `v_u`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AddMonoidAlgebra

namespace MinimalModel.Toric

variable {n : ℕ}

/-- The maps `k[S_σ] → k[S_τ] → k[S_ρ]` compose to the map `k[S_σ] → k[S_ρ]`. -/
theorem dualMonoidMap_comp (k : Type u) [Field k] {σ τ ρ : PointedCone ℝ (NR n)} (h₁ : τ ≤ σ)
    (h₂ : ρ ≤ τ) (a : AddMonoidAlgebra k (dualMonoid σ)) :
    dualMonoidMap k h₂ (dualMonoidMap k h₁ a) = dualMonoidMap k (h₂.trans h₁) a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m c =>
    rw [dualMonoidMap_single, dualMonoidMap_single, dualMonoidMap_single]
    rfl

namespace Fan

variable (k : Type u) [Field k] (F : Fan n)

/-! ## The stalks at the orbit points -/

/-- The point of `X_Σ` given by a cone `σ` of the fan and a subcone `τ ≤ σ`: the point of the chart
`U_σ` with the prime `I_τ`. -/
def chartPoint (σ : F.Cone) {τ : PointedCone ℝ (NR n)} (hτ : τ ≤ σ.1) : F.toricVariety k :=
  F.toricChart k σ (orbitPoint k hτ)

/-- The map from `k[S_σ]` to the stalk of `X_Σ` at the point of `U_σ` with the prime `I_τ`: the map
to the stalk of the chart, followed by the isomorphism of stalks of the open immersion
`U_σ → X_Σ`. -/
def chartStalkHom (σ : F.Cone) {τ : PointedCone ℝ (NR n)} (hτ : τ ≤ σ.1) :
    AddMonoidAlgebra k (dualMonoid σ.1) →+*
      (F.toricVariety k).presheaf.stalk (F.chartPoint k σ hτ) :=
  (stalkRingEquivOfIsOpenImmersion (F.toricChart k σ) (orbitPoint k hτ)).symm.toRingHom.comp
    (((affineToric k σ.1).presheaf.germ ⊤ (orbitPoint k hτ) _root_.trivial).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k (dualMonoid σ.1)))).inv.hom)

/-- **The stalk of `X_Σ` at the point of `U_σ` with the prime `I_τ` is the localization of
`k[S_σ]` at `I_τ`.** -/
theorem isLocalization_chartStalkHom (σ : F.Cone) {τ : PointedCone ℝ (NR n)} (hτ : τ ≤ σ.1) :
    letI := (F.chartStalkHom k σ hτ).toAlgebra
    IsLocalization.AtPrime ((F.toricVariety k).presheaf.stalk (F.chartPoint k σ hτ))
      (orbitIdeal k hτ) := by
  let y : affineToric k σ.1 := orbitPoint k hτ
  let p : PrimeSpectrum (AddMonoidAlgebra k (dualMonoid σ.1)) := y
  let : Algebra (AddMonoidAlgebra k (dualMonoid σ.1)) ((affineToric k σ.1).presheaf.stalk y) :=
    (((affineToric k σ.1).presheaf.germ ⊤ y _root_.trivial).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k (dualMonoid σ.1)))).inv.hom).toAlgebra
  have h : IsLocalization.AtPrime ((affineToric k σ.1).presheaf.stalk y) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (AddMonoidAlgebra k (dualMonoid σ.1)) p
  exact (IsLocalization.isLocalization_iff_of_ringEquiv _
    (stalkRingEquivOfIsOpenImmersion (F.toricChart k σ) y).symm).mp h

variable (hF : F.cones.Nonempty)

/-- An element of `k[S_σ]` as a rational function on `X_Σ`, through the stalk at the point of `U_σ`
with the prime `I_τ`, is its image in `k[M]` as a rational function. -/
theorem algebraMap_chartStalkHom (σ : F.Cone) {τ : PointedCone ℝ (NR n)} (hτ : τ ≤ σ.1)
    (a : AddMonoidAlgebra k (dualMonoid σ.1)) :
    algebraMap ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.chartPoint k σ hτ))
      (FF (F.toNormalVariety k hF)) (F.chartStalkHom k σ hτ a) =
      F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ σ.1) a) := by
  have := F.isIntegral_toricVariety k hF
  have e0 : F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ σ.1) a) =
      (functionFieldEquivOfIsOpenImmersion (F.toricChart k (F.torusCone hF))).symm
        (torusFF k (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ σ.1) a)) := rfl
  refine Eq.trans ?_ e0.symm
  let y : affineToric k σ.1 := orbitPoint k hτ
  have h0 : stalkRingEquivOfIsOpenImmersion (F.toricChart k σ) y (F.chartStalkHom k σ hτ a) =
      (affineToric k σ.1).presheaf.germ ⊤ y _root_.trivial ((Scheme.ΓSpecIso (CommRingCat.of
        (AddMonoidAlgebra k (dualMonoid σ.1)))).inv.hom a) :=
    RingEquiv.apply_symm_apply _ _
  have h1 : functionFieldEquivOfIsOpenImmersion (F.toricChart k σ)
      (algebraMap ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.chartPoint k σ hτ))
        (FF (F.toNormalVariety k hF)) (F.chartStalkHom k σ hτ a)) =
      (affineToric k σ.1).presheaf.germ ⊤ (genericPoint (affineToric k σ.1))
        _root_.trivial ((Scheme.ΓSpecIso (CommRingCat.of
          (AddMonoidAlgebra k (dualMonoid σ.1)))).inv.hom a) := by
    refine (functionFieldEquivOfIsOpenImmersion_algebraMap (F.toricChart k σ) y
      (F.chartStalkHom k σ hτ a)).trans ?_
    rw [h0]
    have : Nonempty (⊤ : (affineToric k σ.1).Opens) := ⟨⟨y, _root_.trivial⟩⟩
    exact Scheme.algebraMap_germ_eq_germToFunctionField _ (U := ⊤) _root_.trivial _
  have h3 : (affineToricMap k (σ := σ.1) (τ := (F.torusCone hF).1) bot_le).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of
        (AddMonoidAlgebra k (dualMonoid σ.1)))).inv.hom a) =
      (Scheme.ΓSpecIso (CommRingCat.of
        (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))))).inv.hom
        (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ σ.1) a) := by
    have h2 := congrArg (fun φ => φ.hom a)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (dualMonoidMap k
        (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ σ.1))))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h2
    exact h2.symm
  have : IsOpenImmersion (affineToricMap k (σ := σ.1) (τ := (F.torusCone hF).1) bot_le) :=
    isOpenImmersion_affineToricMap k (F.rational _ σ.2)
      (F.isFaceOf_of_le_of_mem σ.2 (F.torusCone hF).2 bot_le) bot_le
  apply (functionFieldEquivOfIsOpenImmersion (F.toricChart k (F.torusCone hF))).injective
  refine (functionFieldEquivOfIsOpenImmersion_congr _
    (F.affineToricMap_toricChart k (τ := F.torusCone hF) (σ := σ) bot_le).symm _).trans ?_
  refine (functionFieldEquivOfIsOpenImmersion_comp _ _ _).trans ?_
  refine (congrArg (functionFieldEquivOfIsOpenImmersion
    (affineToricMap k (σ := σ.1) (τ := (F.torusCone hF).1) bot_le)) h1).trans ?_
  refine (functionFieldEquivOfIsOpenImmersion_germ_top _ _).trans ?_
  refine (congrArg (fun s => (affineToric k (⊥ : PointedCone ℝ (NR n))).presheaf.germ ⊤
    (genericPoint (affineToric k (⊥ : PointedCone ℝ (NR n)))) _root_.trivial s) h3).trans ?_
  exact (RingEquiv.apply_symm_apply _ _).symm

/-! ## The centre -/

variable {u : Fin n → ℤ} (hu : IsPrimitive u)

/-- The orbit projections commute with the map `k[S_σ] → k[S_u]` when `u` is in the relative
interior of `σ`: a point `m` of `S_σ` is orthogonal to `cone(u)` exactly when it is orthogonal to
`σ`. -/
theorem orbitProj_dualMonoidMap {σ : PointedCone ℝ (NR n)} (hle : latticeCone {u} ≤ σ)
    (hint : ∀ m ∈ dualMonoid σ, m ⬝ᵥ u = 0 → IsPerp σ m)
    (a : AddMonoidAlgebra k (dualMonoid σ)) :
    orbitProj k ((rayFan hu.ne_zero).isFaceOf_latticeCone_generator (rayFanRay hu.ne_zero)).le
        (dualMonoidMap k hle a) =
      dualMonoidMap k hle (orbitProj k (le_refl σ) a) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m c =>
    have hiff : IsPerp (latticeCone {(rayFan hu.ne_zero).generator (rayFanRay hu.ne_zero)})
        ((AddSubmonoid.inclusion (dualMonoid_anti hle) m : dualMonoid (latticeCone {u})) :
          Fin n → ℤ) ↔ IsPerp σ (m : Fin n → ℤ) := by
      rw [isPerp_latticeCone_singleton_iff, generator_rayFanRay hu]
      exact ⟨hint m m.2, fun h => isPerp_latticeCone_singleton_iff.mp fun v hv => h v (hle hv)⟩
    rw [dualMonoidMap_single, orbitProj_single, orbitProj_single]
    by_cases h : IsPerp σ (m : Fin n → ℤ)
    · rw [if_pos (hiff.mpr h), if_pos h, dualMonoidMap_single]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, map_zero]

/-- **The centre of a monomial valuation.** Let `σ` be a cone of the fan and `u` a primitive
lattice point of the relative interior of `σ`: `u ∈ σ`, and each `m ∈ S_σ` with `⟨m, u⟩ = 0` is
orthogonal to `σ`. Then the generic point of the orbit closure `V(σ)`, the point of `U_σ` with the
prime `I_σ`, is a centre of `v_u`. -/
theorem isCentre_monomialValuation (σ : F.Cone) (huσ : toNR u ∈ σ.1)
    (hint : ∀ m ∈ dualMonoid σ.1, m ⬝ᵥ u = 0 → IsPerp σ.1 m) :
    IsCentre (F.monomialValuation k hF hu) (F.chartPoint k σ (le_refl σ.1)) := by
  have hle : latticeCone {u} ≤ σ.1 := by
    rw [latticeCone, Submodule.span_le, Finset.coe_singleton, Set.image_singleton,
      Set.singleton_subset_iff]
    exact huσ
  set φ : AddMonoidAlgebra k (dualMonoid σ.1) → FF (F.toNormalVariety k hF) := fun a =>
    F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ σ.1) a) with hφ
  have hφu : ∀ a, φ a = F.torusFun k hF
      (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ latticeCone {u})
        (dualMonoidMap k hle a)) := fun a => by
    simp only [hφ, dualMonoidMap_comp]
  set hτu := ((rayFan hu.ne_zero).isFaceOf_latticeCone_generator (rayFanRay hu.ne_zero)).le
  -- The values of `v_u` on `k[S_σ]`.
  have hle1 : ∀ a, F.monomialValuation k hF hu (φ a) ≤ 1 := fun a => by
    rw [hφu]
    exact F.monomialValuation_le_one k hF hu _
  have hlt : ∀ a ∈ orbitIdeal k (le_refl σ.1), F.monomialValuation k hF hu (φ a) < 1 := by
    intro a ha
    rw [hφu, monomialValuation_torusFun]
    refine ((rayFan hu.ne_zero).primeValuation_torusFun_lt_one_iff k _ (rayFanRay hu.ne_zero)
      _).mpr ?_
    show dualMonoidMap k hle a ∈ RingHom.ker (orbitProj k hτu)
    rw [RingHom.mem_ker, orbitProj_dualMonoidMap k hu hle hint, RingHom.mem_ker.mp ha, map_zero]
  have heq1 : ∀ a ∉ orbitIdeal k (le_refl σ.1), F.monomialValuation k hF hu (φ a) = 1 := by
    intro a ha
    rw [hφu]
    refine F.monomialValuation_eq_one k hF hu fun h => ha ?_
    show a ∈ RingHom.ker (orbitProj k (le_refl σ.1))
    have h' : orbitProj k hτu (dualMonoidMap k hle a) = 0 := RingHom.mem_ker.mp h
    rw [orbitProj_dualMonoidMap k hu hle hint] at h'
    exact RingHom.mem_ker.mpr (dualMonoidMap_injective k hle (h'.trans (map_zero _).symm))
  -- The stalk is the localization of `k[S_σ]` at `I_σ`.
  let := (F.chartStalkHom k σ (le_refl σ.1)).toAlgebra
  have := F.isLocalization_chartStalkHom k σ (le_refl σ.1)
  have hg : ∀ a : AddMonoidAlgebra k (dualMonoid σ.1),
      algebraMap ((F.toNormalVariety k hF).toScheme.presheaf.stalk
        (F.chartPoint k σ (le_refl σ.1))) (FF (F.toNormalVariety k hF))
        (algebraMap (AddMonoidAlgebra k (dualMonoid σ.1))
          ((F.toricVariety k).presheaf.stalk (F.chartPoint k σ (le_refl σ.1))) a) = φ a :=
    fun a => F.algebraMap_chartStalkHom k hF σ (le_refl σ.1) a
  have hval : ∀ (s : (F.toricVariety k).presheaf.stalk (F.chartPoint k σ (le_refl σ.1)))
      (x : AddMonoidAlgebra k (dualMonoid σ.1) × (orbitIdeal k (le_refl σ.1)).primeCompl),
      s * algebraMap _ _ (x.2 : AddMonoidAlgebra k (dualMonoid σ.1)) = algebraMap _ _ x.1 →
      F.monomialValuation k hF hu (algebraMap ((F.toNormalVariety k hF).toScheme.presheaf.stalk
        (F.chartPoint k σ (le_refl σ.1))) (FF (F.toNormalVariety k hF)) s) =
        F.monomialValuation k hF hu (φ x.1) := by
    intro s x hs
    have h2 := congrArg (fun s => F.monomialValuation k hF hu
      (algebraMap ((F.toNormalVariety k hF).toScheme.presheaf.stalk
        (F.chartPoint k σ (le_refl σ.1))) (FF (F.toNormalVariety k hF)) s)) hs
    simp only [map_mul] at h2
    rw [hg, hg, heq1 _ x.2.2, mul_one] at h2
    exact h2
  constructor
  · intro s
    obtain ⟨x, hs⟩ := IsLocalization.surj (orbitIdeal k (le_refl σ.1)).primeCompl
      (s : (F.toricVariety k).presheaf.stalk (F.chartPoint k σ (le_refl σ.1)))
    rw [hval s x hs]
    exact hle1 x.1
  · intro s hs
    obtain ⟨x, hx⟩ := IsLocalization.surj (orbitIdeal k (le_refl σ.1)).primeCompl
      (s : (F.toricVariety k).presheaf.stalk (F.chartPoint k σ (le_refl σ.1)))
    rw [hval s x hx]
    refine hlt x.1 ((IsLocalization.AtPrime.to_map_mem_maximal_iff
      ((F.toricVariety k).presheaf.stalk (F.chartPoint k σ (le_refl σ.1)))
      (orbitIdeal k (le_refl σ.1)) x.1).mp ?_)
    rw [← hx]
    exact (IsLocalRing.maximalIdeal _).mul_mem_right _ hs

end Fan

end MinimalModel.Toric
