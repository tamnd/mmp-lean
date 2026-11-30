/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.OrderOfVanishing.Noetherian

/-!
# Valuations centred on a discrete valuation ring

Let `R` be a discrete valuation ring with fraction field `K`. Let `v` be a valuation on `K` with values in `ℤᵐ⁰`. Suppose that `v ≤ 1` on `R`, that `v < 1` on the maximal ideal of `R`, and that `v` takes the value `exp (-1)`. Then `v` is the inverse of the order of vanishing `Ring.ordFrac R` (`IsDiscreteValuationRing.valuation_eq_ordFrac_inv`). So a normalized discrete valuation is fixed by its centre.

A consequence: the order of vanishing does not change along an isomorphism of discrete valuation rings that is compatible with an isomorphism of the fraction fields (`IsDiscreteValuationRing.ordFrac_ringEquiv`).

These are general facts that are not in Mathlib. They can go upstream.
-/

open WithZero

namespace IsDiscreteValuationRing

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- A valuation that is at most one on `R` is one on the units of `R`. -/
theorem valuation_algebraMap_units_eq_one (v : Valuation K ℤᵐ⁰)
    (hle : ∀ r : R, v (algebraMap R K r) ≤ 1) (u : Rˣ) : v (algebraMap R K u) = 1 := by
  have h1 := hle u
  have h2 := hle ↑u⁻¹
  have h3 : v (algebraMap R K u) * v (algebraMap R K ↑u⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  refine le_antisymm h1 (not_lt.mp fun h => ?_)
  have h4 : v (algebraMap R K u) * v (algebraMap R K ↑u⁻¹) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) h
  rw [h3] at h4
  exact lt_irrefl _ h4

/-- The adic valuation of `R` takes the value `exp (-1)` at a uniformizer. -/
theorem valuation_irreducible {ϖ : R} (hϖ : Irreducible ϖ) :
    (maximalIdeal R).valuation K (algebraMap R K ϖ) = exp (-1) := by
  have h := Ring.ordFrac_irreducible (K := K) hϖ
  rw [Ring.ordFrac_eq_valuation_inv] at h
  rw [← inv_inv ((maximalIdeal R).valuation K (algebraMap R K ϖ)), h, exp_neg]

/-- Let `v` be a valuation on the fraction field `K` of a discrete valuation ring `R`. Suppose that `v ≤ 1` on `R`, that `v < 1` on the maximal ideal, and that `v` takes the value `exp (-1)`. Then `v` is the inverse of the order of vanishing on `R`. -/
theorem valuation_eq_ordFrac_inv (v : Valuation K ℤᵐ⁰)
    (hle : ∀ r : R, v (algebraMap R K r) ≤ 1)
    (hlt : ∀ r ∈ IsLocalRing.maximalIdeal R, v (algebraMap R K r) < 1)
    (hπ : ∃ π : K, v π = exp (-1)) (x : K) : v x = (Ring.ordFrac R x)⁻¹ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have key : ∀ y : K, y ≠ 0 → v y = v (algebraMap R K ϖ) ^ log (Ring.ordFrac R y) := by
    intro y hy
    have hne : Ring.ordFrac R y ≠ 0 := (map_ne_zero _).mpr hy
    have h1 : Ring.ordFrac R (algebraMap R K ϖ ^ log (Ring.ordFrac R y)) = Ring.ordFrac R y := by
      rw [map_zpow₀, Ring.ordFrac_irreducible hϖ, ← exp_zsmul, smul_eq_mul, mul_one, exp_log hne]
    obtain ⟨u, hu⟩ := Ring.associated_of_ordFrac_eq _ _ h1
    calc v y = v (u • algebraMap R K ϖ ^ log (Ring.ordFrac R y)) := by rw [hu]
      _ = _ := by
        rw [Units.smul_def, Algebra.smul_def, map_mul, valuation_algebraMap_units_eq_one v hle u,
          one_mul, map_zpow₀]
  have hϖ0 : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  have hc0 : v (algebraMap R K ϖ) ≠ 0 := (Valuation.ne_zero_iff v).mpr hϖ0
  have hc1 : v (algebraMap R K ϖ) < 1 :=
    hlt ϖ ((IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit)
  have hlog : log (v (algebraMap R K ϖ)) < 0 := by
    rw [← exp_log hc0, ← exp_zero, exp_lt_exp] at hc1
    exact hc1
  obtain ⟨π, hπ⟩ := hπ
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  have hc : v (algebraMap R K ϖ) = exp (-1) := by
    have h2 := key π hπ0
    rw [hπ, ← exp_log hc0, ← exp_zsmul, exp_inj, smul_eq_mul] at h2
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one (by rw [mul_comm]; exact h2.symm) with h | h
    · rw [h] at hlog
      exact absurd hlog (by decide)
    · rw [← exp_log hc0, h]
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero, inv_zero]
  · have hne : Ring.ordFrac R x ≠ 0 := (map_ne_zero _).mpr hx
    rw [key x hx, hc, ← exp_zsmul, smul_eq_mul, mul_neg, mul_one, exp_neg, exp_log hne]

/-- The order of vanishing does not change along an isomorphism of discrete valuation rings that is compatible with an isomorphism of the fraction fields. -/
theorem ordFrac_ringEquiv {R' K' : Type*} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Field K'] [Algebra R' K'] [IsFractionRing R' K'] (σ : R ≃+* R') (e : K ≃+* K')
    (he : ∀ r : R, e (algebraMap R K r) = algebraMap R' K' (σ r)) (x : K) :
    Ring.ordFrac R' (e x) = Ring.ordFrac R x := by
  let v : Valuation K ℤᵐ⁰ := ((maximalIdeal R').valuation K').comap e.toRingHom
  have hv : ∀ y : K, v y = (maximalIdeal R').valuation K' (e y) := fun _ => rfl
  have hle : ∀ r : R, v (algebraMap R K r) ≤ 1 := fun r => by
    rw [hv, he]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have hlt : ∀ r ∈ IsLocalRing.maximalIdeal R, v (algebraMap R K r) < 1 := fun r hr => by
    rw [hv, he, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
    change σ r ∈ IsLocalRing.maximalIdeal R'
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
    exact hr
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R'
  have hπ : ∃ π : K, v π = exp (-1) :=
    ⟨e.symm (algebraMap R' K' ϖ), by rw [hv, RingEquiv.apply_symm_apply, valuation_irreducible hϖ]⟩
  rw [Ring.ordFrac_eq_valuation_inv (R := R') (e x), ← hv, valuation_eq_ordFrac_inv v hle hlt hπ x,
    inv_inv]

end IsDiscreteValuationRing
