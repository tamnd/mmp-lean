/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.RayDivisor
import MinimalModel.Statements.LinearSystems

/-!
# The order of a character along `D_ρ`

The fourth part of step C1 of milestone S6. Let `ρ` be a ray of a fan `Σ`, with primitive generator
`u_ρ`. For `m ∈ S_ρ`, the character `χ^m` of the chart `U_ρ` vanishes to order `⟨m, u_ρ⟩` along the
prime divisor `D_ρ` of `X_Σ` (Cox, Little and Schenck, Proposition 4.1.1).

In the ring `k[S_ρ]`, with `S_ρ = {m | ⟨m, u_ρ⟩ ≥ 0}`, take `m₀` with `⟨m₀, u_ρ⟩ = 1` (Bezout). The
orbit ideal `I_ρ` is the principal ideal `(χ^{m₀})`, and a monomial `χ^w` with `⟨w, u_ρ⟩ = 0` is a
unit. Each monomial is `χ^m = (χ^{m₀})^d χ^{m - d m₀}` with `d = ⟨m, u_ρ⟩`. The stalk of `X_Σ` at
the generic point of `D_ρ` is the localization of `k[S_ρ]` at `I_ρ`, a discrete valuation ring with
uniformizer `χ^{m₀}`. So `χ^m` has order `d`.

## Main results

* `span_single_eq_orbitIdeal`: in `k[S_σ]` with `S_σ = {m | ⟨m, u⟩ ≥ 0}`, `I_ρ = (χ^{m₀})`.
* `Fan.rayStalkHom`: the map from `k[S_ρ]` to the stalk of `X_Σ` at the generic point of `D_ρ`.
* `Fan.isLocalization_rayStalkHom`: this stalk is the localization of `k[S_ρ]` at `I_ρ`.
* `Fan.rayChar`: the character `χ^m` for `m ∈ S_ρ`, as a rational function on `X_Σ`.
* `Fan.ordAt_rayChar`: `ord_{D_ρ} χ^m = ⟨m, u_ρ⟩`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AddMonoidAlgebra

namespace MinimalModel.Toric

variable {n : ℕ} (k : Type u) [Field k] {σ : PointedCone ℝ (NR n)} {u : Fin n → ℤ}

section RayChart

/-- In `k[S_σ]` with `S_σ = {m | ⟨m, u⟩ ≥ 0}`, a monomial `χ^w` with `⟨w, u⟩ = 0` is a unit, with
inverse `χ^{-w}`. -/
theorem isUnit_single_of_dotProduct_eq_zero
    (hS : ∀ m : Fin n → ℤ, m ∈ dualMonoid σ ↔ 0 ≤ m ⬝ᵥ u) {w : dualMonoid σ}
    (hw : (w : Fin n → ℤ) ⬝ᵥ u = 0) : IsUnit (single w (1 : k)) := by
  have hneg : -(w : Fin n → ℤ) ∈ dualMonoid σ := (hS _).mpr (by rw [neg_dotProduct, hw, neg_zero])
  refine isUnit_of_mul_eq_one _ (single (⟨_, hneg⟩ : dualMonoid σ) 1) ?_
  have h0 : w + (⟨_, hneg⟩ : dualMonoid σ) = 0 := by
    apply Subtype.ext
    show (w : Fin n → ℤ) + -(w : Fin n → ℤ) = 0
    exact add_neg_cancel _
  rw [single_mul_single, mul_one, h0]
  rfl

/-- In `k[S_σ]` with `S_σ = {m | ⟨m, u⟩ ≥ 0}`, let `⟨m₀, u⟩ = 1`. Each monomial is
`χ^m = (χ^{m₀})^d χ^w` with `d = ⟨m, u⟩` and `⟨w, u⟩ = 0`. -/
theorem exists_single_eq_pow_mul
    (hS : ∀ m : Fin n → ℤ, m ∈ dualMonoid σ ↔ 0 ≤ m ⬝ᵥ u) {m₀ : dualMonoid σ}
    (hm₀ : (m₀ : Fin n → ℤ) ⬝ᵥ u = 1) (m : dualMonoid σ) :
    ∃ w : dualMonoid σ, (w : Fin n → ℤ) ⬝ᵥ u = 0 ∧
      single m (1 : k) = single m₀ 1 ^ ((m : Fin n → ℤ) ⬝ᵥ u).toNat * single w 1 := by
  have hd : (((m : Fin n → ℤ) ⬝ᵥ u).toNat : ℤ) = (m : Fin n → ℤ) ⬝ᵥ u :=
    Int.toNat_of_nonneg ((hS _).mp m.2)
  have hw0 : ((m : Fin n → ℤ) - ((m : Fin n → ℤ) ⬝ᵥ u).toNat • (m₀ : Fin n → ℤ)) ⬝ᵥ u = 0 := by
    rw [sub_dotProduct, smul_dotProduct, hm₀, nsmul_eq_mul, mul_one, hd, sub_self]
  have hw : (m : Fin n → ℤ) - ((m : Fin n → ℤ) ⬝ᵥ u).toNat • (m₀ : Fin n → ℤ) ∈ dualMonoid σ :=
    (hS _).mpr hw0.ge
  refine ⟨⟨_, hw⟩, hw0, ?_⟩
  rw [single_pow, single_mul_single, one_pow, mul_one]
  congr 1
  apply Subtype.ext
  first
    | (push_cast; abel)
    | (simp only [AddMemClass.coe_add, AddSubmonoidClass.coe_nsmul]; abel)
    | (show (m : Fin n → ℤ) = ((m : Fin n → ℤ) ⬝ᵥ u).toNat • (m₀ : Fin n → ℤ) +
          ((m : Fin n → ℤ) - ((m : Fin n → ℤ) ⬝ᵥ u).toNat • (m₀ : Fin n → ℤ)); abel)

/-- **The orbit ideal of the ray chart is principal.** In `k[S_σ]` with `S_σ = {m | ⟨m, u⟩ ≥ 0}`,
let `⟨m₀, u⟩ = 1`. The orbit ideal `I_ρ` of `ρ = cone(u)` is `(χ^{m₀})`. -/
theorem span_single_eq_orbitIdeal
    (hS : ∀ m : Fin n → ℤ, m ∈ dualMonoid σ ↔ 0 ≤ m ⬝ᵥ u) (hτ : latticeCone {u} ≤ σ)
    {m₀ : dualMonoid σ} (hm₀ : (m₀ : Fin n → ℤ) ⬝ᵥ u = 1) :
    Ideal.span {single m₀ (1 : k)} = orbitIdeal k hτ := by
  apply le_antisymm
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, single_mem_orbitIdeal_iff,
      isPerp_latticeCone_singleton_iff, hm₀]
    exact Or.inr one_ne_zero
  · intro x hx
    rw [← sum_coeff_single x, Finsupp.sum]
    refine sum_mem fun m _ => ?_
    rcases (single_mem_orbitIdeal_iff k hτ m _).mp (single_coeff_mem_orbitIdeal k hτ hx m)
      with h | h
    · rw [h, single_zero]
      exact Ideal.zero_mem _
    · rw [isPerp_latticeCone_singleton_iff] at h
      obtain ⟨w, -, heq⟩ := exists_single_eq_pow_mul k hS hm₀ m
      have hpos : 0 < ((m : Fin n → ℤ) ⬝ᵥ u).toNat := by
        have := (hS _).mp m.2
        omega
      have h1 : single m (1 : k) ∈ Ideal.span {single m₀ (1 : k)} := by
        rw [heq]
        exact Ideal.mul_mem_right _ _
          (Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_singleton _)) _ hpos)
      have h2 : single m (x.coeff m) = x.coeff m • single m (1 : k) := by
        rw [smul_single', mul_one]
      rw [h2, Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ h1

end RayChart

namespace Fan

variable (F : Fan n) (ρ : F.Ray)

/-- The lattice points of `S_ρ` are the `m` with `⟨m, u_ρ⟩ ≥ 0`. -/
theorem mem_dualMonoid_ray_iff (m : Fin n → ℤ) :
    m ∈ dualMonoid ρ.1 ↔ 0 ≤ m ⬝ᵥ F.generator ρ := by
  rw [← F.latticeCone_generator ρ, mem_dualMonoid_latticeCone]
  simp only [Finset.mem_singleton, forall_eq]

/-- The map from `k[S_ρ]` to the stalk of `X_Σ` at the generic point of `D_ρ`: the map to the stalk
of the chart `U_ρ` at the point with the prime `I_ρ`, followed by the isomorphism of stalks of the
open immersion `U_ρ → X_Σ`. -/
def rayStalkHom :
    AddMonoidAlgebra k (dualMonoid ρ.1) →+* (F.toricVariety k).presheaf.stalk (F.rayPoint k ρ) :=
  (stalkRingEquivOfIsOpenImmersion (F.toricChart k (F.rayCone ρ))
      (orbitPoint k (F.isFaceOf_latticeCone_generator ρ).le)).symm.toRingHom.comp
    (((affineToric k ρ.1).presheaf.germ ⊤ (orbitPoint k (F.isFaceOf_latticeCone_generator ρ).le)
        trivial).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k (dualMonoid ρ.1)))).inv.hom)

/-- **The stalk of `X_Σ` at the generic point of `D_ρ` is the localization of `k[S_ρ]` at the orbit
ideal `I_ρ`.** -/
theorem isLocalization_rayStalkHom :
    letI := (F.rayStalkHom k ρ).toAlgebra
    IsLocalization.AtPrime ((F.toricVariety k).presheaf.stalk (F.rayPoint k ρ))
      (orbitIdeal k (F.isFaceOf_latticeCone_generator ρ).le) := by
  let y : affineToric k ρ.1 := orbitPoint k (F.isFaceOf_latticeCone_generator ρ).le
  let p : PrimeSpectrum (AddMonoidAlgebra k (dualMonoid ρ.1)) := y
  letI : Algebra (AddMonoidAlgebra k (dualMonoid ρ.1)) ((affineToric k ρ.1).presheaf.stalk y) :=
    (((affineToric k ρ.1).presheaf.germ ⊤ y trivial).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k (dualMonoid ρ.1)))).inv.hom).toAlgebra
  haveI h : IsLocalization.AtPrime ((affineToric k ρ.1).presheaf.stalk y) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (AddMonoidAlgebra k (dualMonoid ρ.1)) p
  exact (IsLocalization.isLocalization_iff_of_ringEquiv _
    (stalkRingEquivOfIsOpenImmersion (F.toricChart k (F.rayCone ρ)) y).symm).mp h

variable (hF : F.cones.Nonempty)

/-- The character `χ^m` of `m ∈ S_ρ`, as a rational function on `X_Σ` through the chart `U_ρ`. -/
def rayChar (m : dualMonoid ρ.1) : FF (F.toNormalVariety k hF) :=
  algebraMap ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.rayDivisor k hF ρ).1)
    (FF (F.toNormalVariety k hF)) (F.rayStalkHom k ρ (single m 1))

/-- **The order of a character along `D_ρ`.** For `m ∈ S_ρ`, the character `χ^m` vanishes to order
`⟨m, u_ρ⟩` along the prime divisor `D_ρ` of `X_Σ`. -/
theorem ordAt_rayChar (m : dualMonoid ρ.1) :
    ordAt (F.rayChar k ρ hF m) (F.rayDivisor k hF ρ) = (m : Fin n → ℤ) ⬝ᵥ F.generator ρ := by
  have hS := F.mem_dualMonoid_ray_iff ρ
  haveI : IsDiscreteValuationRing
      ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.rayDivisor k hF ρ).1) :=
    isDiscreteValuationRing_stalk_primeDivisor (F.rayDivisor k hF ρ)
  letI : Algebra (AddMonoidAlgebra k (dualMonoid ρ.1))
      ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.rayDivisor k hF ρ).1) :=
    (F.rayStalkHom k ρ).toAlgebra
  haveI : IsLocalization.AtPrime
      ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.rayDivisor k hF ρ).1)
      (orbitIdeal k (F.isFaceOf_latticeCone_generator ρ).le) :=
    F.isLocalization_rayStalkHom k ρ
  obtain ⟨c, hc⟩ := (F.isPrimitive_generator ρ).exists_dotProduct_eq_one
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : dualMonoid ρ.1, (m₀ : Fin n → ℤ) ⬝ᵥ F.generator ρ = 1 :=
    ⟨⟨c, (hS c).mpr (by omega)⟩, hc⟩
  obtain ⟨w, hw, heq⟩ := exists_single_eq_pow_mul k hS hm₀ m
  have hirr : Irreducible (algebraMap (AddMonoidAlgebra k (dualMonoid ρ.1))
      ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.rayDivisor k hF ρ).1)
      (single m₀ 1)) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal
        (orbitIdeal k (F.isFaceOf_latticeCone_generator ρ).le)
        ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.rayDivisor k hF ρ).1),
      ← span_single_eq_orbitIdeal k hS (F.isFaceOf_latticeCone_generator ρ).le hm₀,
      Ideal.map_span, Set.image_singleton]
  have hunit : IsUnit (algebraMap (AddMonoidAlgebra k (dualMonoid ρ.1))
      ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.rayDivisor k hF ρ).1) (single w 1)) :=
    (isUnit_single_of_dotProduct_eq_zero k hS hw).map _
  have hx : algebraMap (AddMonoidAlgebra k (dualMonoid ρ.1))
      ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.rayDivisor k hF ρ).1)
      (single m 1) ≠ 0 := by
    rw [heq, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hirr.ne_zero) hunit.ne_zero
  have hne : F.rayChar k ρ hF m ≠ 0 := by
    rw [rayChar, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact hx
  unfold ordAt
  rw [Scheme.ord_eq_iff (F.rayDivisor k hF ρ).2 hne]
  change Ring.ordFrac ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.rayDivisor k hF ρ).1)
    (algebraMap ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.rayDivisor k hF ρ).1)
      (FF (F.toNormalVariety k hF)) (algebraMap (AddMonoidAlgebra k (dualMonoid ρ.1))
        ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.rayDivisor k hF ρ).1)
        (single m 1))) = _
  simp only [heq, map_mul, map_pow]
  rw [Ring.ordFrac_irreducible hirr, Ring.ordFrac_of_isUnit hunit, mul_one,
    ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one, Int.toNat_of_nonneg ((hS _).mp m.2)]
  rfl

end Fan

end MinimalModel.Toric
