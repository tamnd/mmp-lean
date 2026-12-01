/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Gluing
import MinimalModel.Toric.Chart

/-!
# The toric variety of a fan

Step A6 of the toric variety of a fan, the gluing. The charts `U_σ = Spec k[S_σ]` of the cones of a fan `Σ` form a functor with open immersions as maps (`MinimalModel.Toric.Fan.chartFunctor`, step A5). This diagram is locally directed: for faces `τ₁ = σ ∩ m₁^⊥` and `τ₂ = σ ∩ m₂^⊥` of a cone `σ`, with `m₁, m₂ ∈ S_σ`, the intersection `τ₁ ∩ τ₂` is the face `σ ∩ (m₁ + m₂)^⊥`, and in `U_σ` its chart is `D(χ^{m₁ + m₂}) = D(χ^{m₁}) ∩ D(χ^{m₂})`. So Mathlib's gluing of locally directed diagrams applies, and the toric variety `X_Σ` is the colimit of the charts (Cox, Little and Schenck, Theorem 3.1.5). The charts `U_σ ⟶ X_Σ` are open immersions that cover `X_Σ`, and `X_Σ` is quasi-compact.

## Main results

* `range_affineToricMap_inf`: in `U_σ`, the chart of `τ₁ ∩ τ₂` is the intersection of the charts of the faces `τ₁` and `τ₂`.
* `Fan.isLocallyDirected_chartFunctor`: the diagram of charts of a fan is locally directed.
* `Fan.toricVariety`: the toric variety `X_Σ`, the colimit of the charts.
* `Fan.toricChart`: the chart `U_σ ⟶ X_Σ` of a cone, an open immersion (`Fan.isOpenImmersion_toricChart`). The charts cover `X_Σ` (`Fan.exists_toricChart_eq`), and two points of charts are equal in `X_Σ` when they come from a point of a common face (`Fan.toricChart_eq_toricChart_iff`).
* `Fan.compactSpace_toricVariety`: `X_Σ` is quasi-compact.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AddMonoidAlgebra

namespace MinimalModel.Toric

variable {n : ℕ}

/-- For faces `τ₁ = σ ∩ m₁^⊥` and `τ₂ = σ ∩ m₂^⊥` of `σ` with `m₁, m₂ ∈ S_σ`, the intersection
`τ₁ ∩ τ₂` is the face `σ ∩ (m₁ + m₂)^⊥`. -/
theorem mem_inf_iff_of_eq_inf_ker {σ τ₁ τ₂ : PointedCone ℝ (NR n)} {m₁ m₂ : Fin n → ℤ}
    (hm₁ : m₁ ∈ dualMonoid σ) (hm₂ : m₂ ∈ dualMonoid σ)
    (h₁ : ∀ u, u ∈ τ₁ ↔ u ∈ σ ∧ pairing m₁ u = 0) (h₂ : ∀ u, u ∈ τ₂ ↔ u ∈ σ ∧ pairing m₂ u = 0)
    (u : NR n) : u ∈ τ₁ ⊓ τ₂ ↔ u ∈ σ ∧ pairing (m₁ + m₂) u = 0 := by
  rw [Submodule.mem_inf, h₁, h₂, map_add, LinearMap.add_apply]
  constructor
  · rintro ⟨⟨hu, e₁⟩, -, e₂⟩
    exact ⟨hu, by rw [e₁, e₂, add_zero]⟩
  · rintro ⟨hu, e⟩
    have a₁ := mem_dualMonoid_iff_pairing.mp hm₁ u hu
    have a₂ := mem_dualMonoid_iff_pairing.mp hm₂ u hu
    exact ⟨⟨hu, by linarith⟩, hu, by linarith⟩

variable (k : Type u) [CommRing k]

/-- In `U_σ`, the chart of the intersection `τ₁ ∩ τ₂` of two faces of `σ` is the intersection of
the charts of `τ₁` and `τ₂`: it is `D(χ^{m₁ + m₂}) = D(χ^{m₁}) ∩ D(χ^{m₂})`. -/
theorem range_affineToricMap_inf {σ τ₁ τ₂ : PointedCone ℝ (NR n)} (hσ : IsRationalPolyhedral σ)
    (h₁ : τ₁.IsFaceOf σ) (h₂ : τ₂.IsFaceOf σ) (hle : τ₁ ⊓ τ₂ ≤ σ) :
    Set.range (affineToricMap k hle) =
      Set.range (affineToricMap k h₁.le) ∩ Set.range (affineToricMap k h₂.le) := by
  obtain ⟨m₁, hm₁, e₁, -⟩ := exists_dualMonoid_eq_sup_of_isFaceOf hσ h₁
  obtain ⟨m₂, hm₂, e₂, -⟩ := exists_dualMonoid_eq_sup_of_isFaceOf hσ h₂
  have hmul : single (⟨m₁ + m₂, add_mem hm₁ hm₂⟩ : dualMonoid σ) (1 : k) =
      single ⟨m₁, hm₁⟩ 1 * single ⟨m₂, hm₂⟩ 1 := by
    rw [single_mul_single, one_mul]
    try rfl
  rw [opensRange_affineToricMap k hσ (add_mem hm₁ hm₂) (mem_inf_iff_of_eq_inf_ker hm₁ hm₂ e₁ e₂),
    opensRange_affineToricMap k hσ hm₁ e₁, opensRange_affineToricMap k hσ hm₂ e₂, hmul,
    PrimeSpectrum.basicOpen_mul, TopologicalSpace.Opens.coe_inf]
  rfl

namespace Fan

/-- Two points of the charts of faces `τ ≤ σ` and `ρ ≤ σ` of a cone of a fan with the same image
in `U_σ` come from a point of the chart of `τ ∩ ρ`. -/
theorem exists_affineToricMap_inf (F : Fan n) {σ τ ρ : PointedCone ℝ (NR n)} (hσ : σ ∈ F.cones)
    (hτ : τ ∈ F.cones) (hρ : ρ ∈ F.cones) (hτσ : τ ≤ σ) (hρσ : ρ ≤ σ) {x : affineToric k τ}
    {y : affineToric k ρ} (h : affineToricMap k hτσ x = affineToricMap k hρσ y) :
    ∃ z : affineToric k (τ ⊓ ρ), affineToricMap k inf_le_left z = x ∧
      affineToricMap k inf_le_right z = y := by
  have hσr := F.rational σ hσ
  have h₁ := F.isFaceOf_of_le_of_mem hσ hτ hτσ
  have h₂ := F.isFaceOf_of_le_of_mem hσ hρ hρσ
  have hle : τ ⊓ ρ ≤ σ := inf_le_left.trans hτσ
  have : affineToricMap k hτσ x ∈ Set.range (affineToricMap k hle) := by
    rw [range_affineToricMap_inf k hσr h₁ h₂ hle]
    exact ⟨⟨x, rfl⟩, y, h.symm⟩
  obtain ⟨z, hz⟩ := this
  have key : ∀ {a : PointedCone ℝ (NR n)} (ha : a ≤ σ) (hza : τ ⊓ ρ ≤ a) (xa : affineToric k a),
      IsOpenImmersion (affineToricMap k ha) → affineToricMap k ha xa = affineToricMap k hle z →
      affineToricMap k hza z = xa := by
    intro a ha hza xa _ e
    apply (affineToricMap k ha).isOpenEmbedding.injective
    calc affineToricMap k ha (affineToricMap k hza z)
        = (affineToricMap k hza ≫ affineToricMap k ha) z := (Scheme.Hom.comp_apply _ _ _).symm
      _ = affineToricMap k hle z := by rw [affineToricMap_comp]
      _ = affineToricMap k ha xa := e.symm
  exact ⟨z, key hτσ inf_le_left x (isOpenImmersion_affineToricMap k hσr h₁ hτσ) hz.symm,
    key hρσ inf_le_right y (isOpenImmersion_affineToricMap k hσr h₂ hρσ) (h.symm.trans hz.symm)⟩

/-- The cone `τ ∩ ρ` of a fan, as an object of the category of cones. -/
abbrev Cone.inf {F : Fan n} (τ ρ : F.Cone) : F.Cone := ⟨τ.1 ⊓ ρ.1, F.inf_mem τ.2 ρ.2⟩

/-- **The charts of a fan form a locally directed diagram.** -/
instance isLocallyDirected_chartFunctor (F : Fan n) :
    (F.chartFunctor k ⋙ Scheme.forget).IsLocallyDirected := by
  constructor
  intro τ ρ σ fτ fρ x y h
  obtain ⟨z, hx, hy⟩ := F.exists_affineToricMap_inf k σ.2 τ.2 ρ.2
    (Subtype.coe_le_coe.mpr (leOfHom fτ)) (Subtype.coe_le_coe.mpr (leOfHom fρ)) h
  exact ⟨Cone.inf τ ρ, homOfLE (Subtype.coe_le_coe.mp inf_le_left),
    homOfLE (Subtype.coe_le_coe.mp inf_le_right), z, hx, hy⟩

/-- **The toric variety `X_Σ` of a fan**, the colimit of the charts `U_σ = Spec k[S_σ]` of its
cones, glued along the open immersions `U_τ ⟶ U_σ` of faces (Cox, Little and Schenck,
Theorem 3.1.5). -/
def toricVariety (F : Fan n) : Scheme.{u} :=
  colimit (F.chartFunctor k)

/-- The chart `U_σ ⟶ X_Σ` of a cone `σ` of a fan. -/
def toricChart (F : Fan n) (σ : F.Cone) : affineToric k σ.1 ⟶ F.toricVariety k :=
  colimit.ι (F.chartFunctor k) σ

/-- The charts of the toric variety of a fan are open immersions. -/
instance isOpenImmersion_toricChart (F : Fan n) (σ : F.Cone) :
    IsOpenImmersion (F.toricChart k σ) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (F.chartFunctor k) σ))

/-- The charts of a face and of a cone agree on the face. -/
theorem affineToricMap_toricChart (F : Fan n) {τ σ : F.Cone} (h : τ.1 ≤ σ.1) :
    affineToricMap k h ≫ F.toricChart k σ = F.toricChart k τ :=
  colimit.w (F.chartFunctor k) (homOfLE (Subtype.coe_le_coe.mp h))

/-- The charts of a fan cover its toric variety. -/
theorem exists_toricChart_eq (F : Fan n) (x : F.toricVariety k) :
    ∃ (σ : F.Cone) (y : affineToric k σ.1), F.toricChart k σ y = x :=
  Scheme.IsLocallyDirected.ι_jointly_surjective (F.chartFunctor k) x

/-- Two points of charts of a fan are equal in `X_Σ` when they come from a point of the chart of
a common face. -/
theorem toricChart_eq_toricChart_iff (F : Fan n) {σ σ' : F.Cone} {x : affineToric k σ.1}
    {x' : affineToric k σ'.1} :
    F.toricChart k σ x = F.toricChart k σ' x' ↔
      ∃ (τ : F.Cone) (h : τ.1 ≤ σ.1) (h' : τ.1 ≤ σ'.1) (y : affineToric k τ.1),
        affineToricMap k h y = x ∧ affineToricMap k h' y = x' := by
  refine (Scheme.IsLocallyDirected.ι_eq_ι_iff (F.chartFunctor k)).trans ⟨?_, ?_⟩
  · rintro ⟨τ, f, f', y, hy, hy'⟩
    exact ⟨τ, Subtype.coe_le_coe.mpr (leOfHom f), Subtype.coe_le_coe.mpr (leOfHom f'), y, hy, hy'⟩
  · rintro ⟨τ, h, h', y, hy, hy'⟩
    exact ⟨τ, homOfLE (Subtype.coe_le_coe.mp h), homOfLE (Subtype.coe_le_coe.mp h'), y, hy, hy'⟩

/-- The toric variety of a fan is quasi-compact: a fan has finitely many cones, and each chart is
affine. -/
instance compactSpace_toricVariety (F : Fan n) : CompactSpace (F.toricVariety k) := by
  have : Finite F.Cone := F.finite.to_subtype
  have hcov : ⋃ σ : F.Cone, Set.range (F.toricChart k σ) = Set.univ :=
    Set.eq_univ_of_forall fun x => by
      obtain ⟨σ, y, hy⟩ := F.exists_toricChart_eq k x
      exact Set.mem_iUnion.mpr ⟨σ, y, hy⟩
  refine ⟨?_⟩
  rw [← hcov]
  refine isCompact_iUnion fun σ => ?_
  have : CompactSpace (affineToric k σ.1) := inferInstanceAs (CompactSpace (Spec _))
  exact isCompact_range (F.toricChart k σ).continuous

end Fan

end MinimalModel.Toric
