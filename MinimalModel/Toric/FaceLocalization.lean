/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.DualMonoidAlgebra
import MinimalModel.Toric.Separation

/-!
# The algebra of a face is a localization

Step A4 of the toric variety of a fan. Let `τ = σ ∩ m^⊥` be a face of a rational polyhedral cone `σ`, with `m ∈ S_σ`. Then `S_τ = S_σ + ℕ(-m)` (`MinimalModel.Toric.dualMonoid_eq_sup_multiples`), so the ring `k[S_τ]` is the localization `k[S_σ]_{χ^m}` of `k[S_σ]` at the monomial `χ^m` (Cox, Little and Schenck, Proposition 1.3.16). This makes the affine toric variety `U_τ` the principal open subset `D(χ^m)` of `U_σ`.

## Main results

* `dualMonoidMap`: the map `k[S_σ] → k[S_τ]` for `τ ≤ σ`, by the inclusion `S_σ ⊆ S_τ`. It commutes with the maps to `k[M]` (`algebraMap_comp_dualMonoidMap`).
* `isLocalization_away_of_eq_inf_ker`: for `m ∈ S_σ` and `τ = σ ∩ m^⊥`, the ring `k[S_τ]` is the localization of `k[S_σ]` at `χ^m`.
* `IsRationalPolyhedral.exists_isLocalization_away_of_isFaceOf`: for a face `τ` of `σ` there is such an `m`.

The statements take a `k[S_σ]`-algebra structure on `k[S_τ]` and ask that its map be `dualMonoidMap`, as `AddMonoidAlgebra.isLocalization_away_of_mapDomain` does. There is no global instance, since the map depends on the proof of `τ ≤ σ`.
-/

noncomputable section

namespace MinimalModel.Toric

open AddMonoidAlgebra

variable {n : ℕ} (k : Type*) [CommSemiring k]

/-- The map `k[S_σ] → k[S_τ]` for cones `τ ≤ σ`, by the inclusion `S_σ ⊆ S_τ`. -/
def dualMonoidMap {σ τ : PointedCone ℝ (NR n)} (h : τ ≤ σ) :
    AddMonoidAlgebra k (dualMonoid σ) →+* AddMonoidAlgebra k (dualMonoid τ) :=
  mapDomainRingHom k (AddSubmonoid.inclusion (dualMonoid_anti h))

@[simp]
theorem dualMonoidMap_single {σ τ : PointedCone ℝ (NR n)} (h : τ ≤ σ) (m : dualMonoid σ)
    (a : k) :
    dualMonoidMap k h (single m a) = single (AddSubmonoid.inclusion (dualMonoid_anti h) m) a := by
  rw [dualMonoidMap, mapDomainRingHom_apply, mapDomain_single]

theorem dualMonoidMap_injective {σ τ : PointedCone ℝ (NR n)} (h : τ ≤ σ) :
    Function.Injective (dualMonoidMap k h) :=
  mapDomain_injective (AddSubmonoid.inclusion_injective _)

/-- The map `k[S_σ] → k[S_τ]` commutes with the maps to `k[M]`. -/
theorem algebraMap_comp_dualMonoidMap {σ τ : PointedCone ℝ (NR n)} (h : τ ≤ σ) :
    (algebraMap (AddMonoidAlgebra k (dualMonoid τ)) (AddMonoidAlgebra k (Fin n → ℤ))).comp
      (dualMonoidMap k h) =
      algebraMap (AddMonoidAlgebra k (dualMonoid σ)) (AddMonoidAlgebra k (Fin n → ℤ)) := by
  rw [algebraMap_dualMonoid, algebraMap_dualMonoid, dualMonoidMap, ← mapDomainRingHom_comp]
  rfl

/-- **The algebra of a face is a localization** (Cox, Little and Schenck, Proposition 1.3.16). Let `σ` be a rational polyhedral cone, `m ∈ S_σ`, and `τ = σ ∩ m^⊥`. Then `k[S_τ]` is the localization of `k[S_σ]` at `χ^m`. -/
theorem isLocalization_away_of_eq_inf_ker {σ τ : PointedCone ℝ (NR n)}
    (hσ : IsRationalPolyhedral σ) {m : Fin n → ℤ} (hm : m ∈ dualMonoid σ)
    (hτ : ∀ u, u ∈ τ ↔ u ∈ σ ∧ pairing m u = 0) (hle : τ ≤ σ)
    [Algebra (AddMonoidAlgebra k (dualMonoid σ)) (AddMonoidAlgebra k (dualMonoid τ))]
    (halg : algebraMap (AddMonoidAlgebra k (dualMonoid σ)) (AddMonoidAlgebra k (dualMonoid τ)) =
      dualMonoidMap k hle) :
    IsLocalization.Away (single (⟨m, hm⟩ : dualMonoid σ) (1 : k))
      (AddMonoidAlgebra k (dualMonoid τ)) := by
  have hneg : -m ∈ dualMonoid τ := by
    refine (mem_dualMonoid_iff_of_eq_inf_ker hσ hm hτ).mpr ⟨1, ?_⟩
    rw [one_smul, neg_add_cancel]
    exact zero_mem _
  have hunit : IsAddUnit (AddSubmonoid.inclusion (dualMonoid_anti hle) ⟨m, hm⟩) :=
    ⟨⟨AddSubmonoid.inclusion (dualMonoid_anti hle) ⟨m, hm⟩, ⟨-m, hneg⟩, Subtype.ext (add_neg_cancel m), Subtype.ext (neg_add_cancel m)⟩, rfl⟩
  refine isLocalization_away_of_mapDomain _ (AddSubmonoid.inclusion_injective _) halg _ hunit
    fun g => ?_
  obtain ⟨j, hj⟩ := (mem_dualMonoid_iff_of_eq_inf_ker hσ hm hτ).mp g.2
  exact ⟨j, ⟨_, hj⟩, Subtype.ext (by simp)⟩

/-- **The algebra of a face is a localization.** For a face `τ` of a rational polyhedral cone `σ`, there is an `m ∈ S_σ` with `τ = σ ∩ m^⊥`, and `k[S_τ]` is the localization of `k[S_σ]` at `χ^m`. -/
theorem IsRationalPolyhedral.exists_isLocalization_away_of_isFaceOf {σ τ : PointedCone ℝ (NR n)}
    (hσ : IsRationalPolyhedral σ) (hτ : τ.IsFaceOf σ)
    [Algebra (AddMonoidAlgebra k (dualMonoid σ)) (AddMonoidAlgebra k (dualMonoid τ))]
    (halg : algebraMap (AddMonoidAlgebra k (dualMonoid σ)) (AddMonoidAlgebra k (dualMonoid τ)) =
      dualMonoidMap k hτ.le) :
    ∃ m : dualMonoid σ, (∀ u, u ∈ τ ↔ u ∈ σ ∧ pairing (m : Fin n → ℤ) u = 0) ∧
      IsLocalization.Away (single m (1 : k)) (AddMonoidAlgebra k (dualMonoid τ)) := by
  obtain ⟨m, hm, h, -⟩ := exists_dualMonoid_eq_sup_of_isFaceOf hσ hτ
  exact ⟨⟨m, hm⟩, h, isLocalization_away_of_eq_inf_ker k hσ hm h hτ.le halg⟩

end MinimalModel.Toric
