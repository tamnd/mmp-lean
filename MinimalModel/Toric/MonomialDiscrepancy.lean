/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.MonomialCentre

/-!
# The log discrepancy of a monomial valuation

The last part of step E2 of milestone S6. Let `X_Σ` be the toric variety of a fan `Σ`, let `σ` be a
cone of `Σ` and let `u` be a primitive lattice point of the relative interior of `σ`. The monomial
valuation `v_u` has centre the point `x_σ` (`Fan.isCentre_monomialValuation`). This file computes
its log discrepancy and so bounds the minimal log discrepancy at `x_σ` from above.

* The valuation ring of `v_u` is a localization of `k[S_u]`, where `S_u = {m | ⟨m, u⟩ ≥ 0}`. So a
  derivation of `k(X_Σ)` that keeps the image of `k[S_u]` keeps the valuation ring
  (`Fan.map_mem_integer_monomialValuation`).
* The log form `ω = dχ^{e₁}/χ^{e₁} ∧ ... ∧ dχ^{eₙ}/χ^{eₙ}` has order `-1` along `v_u`: the form
  `g ω` is regular on the valuation ring if and only if `v_u (g) ≤ exp (-1)`
  (`Fan.formOrd_monomialValuation_logForm`). The proof is the one for the prime divisors `D_ρ` in
  `MinimalModel/Toric/Canonical.lean`, with the valuation ring of `v_u` in place of the stalk.
* Let `(X_Σ, Δ)` be a pair whose canonical divisor is the divisor of `ω`, and let
  `K + Δ = Σ rᵢ div(χ^{mᵢ})` near `x_σ`. Then the log discrepancy of `v_u` is
  `-Σ rᵢ ⟨mᵢ, u⟩` (`Fan.logDiscrepancyIs_monomialValuation`), and so
  `mld (x_σ) ≤ -Σ rᵢ ⟨mᵢ, u⟩` (`Fan.mld_le_monomialValuation`). For `Δ = 0` and a smooth cone with
  rays `e₁, ..., e_d` this is `mld (x_σ) ≤ u₁ + ... + u_d`.

## Main results

* `MinimalModel.Toric.Fan.formOrd_monomialValuation_logForm`: `ω` has order `-1` along `v_u`.
* `MinimalModel.Toric.Fan.logDiscrepancyIs_monomialValuation`: the log discrepancy of `v_u`.
* `MinimalModel.Toric.Fan.mld_le_monomialValuation`: the toric upper bound of the mld at `x_σ`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AddMonoidAlgebra

namespace MinimalModel.Toric

variable {n : ℕ}

namespace Fan

variable (k : Type u) [Field k] (F : Fan n) (hF : F.cones.Nonempty)
variable {u : Fin n → ℤ} (hu : IsPrimitive u)

/-! ## The valuation ring of `v_u` -/

/-- The isomorphism of function fields sends the image of `k[M]` in `k(X_Σ)` to its image in
`k(X_u)`. -/
theorem monomialEquiv_torusFun (a : AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))) :
    F.monomialEquiv k hF hu.ne_zero (F.torusFun k hF a) =
      (rayFan hu.ne_zero).torusFun k (rayFan_nonempty hu.ne_zero) a :=
  (F.monomialEquiv k hF hu.ne_zero).commutes a

/-- An element of `k(X_Σ)` is in the valuation ring of `v_u` exactly when its image in `k(X_u)` is
in the stalk of `X_u` at `D_u`. -/
theorem mem_integer_monomialValuation_iff (g : FF (F.toNormalVariety k hF)) :
    g ∈ (F.monomialValuation k hF hu).integer ↔
      F.monomialEquiv k hF hu.ne_zero g ∈ stalkSubring ((rayFan hu.ne_zero).rayDivisor k
        (rayFan_nonempty hu.ne_zero) (rayFanRay hu.ne_zero)).1 := by
  rw [Valuation.mem_integer_iff]
  change primeValuation _ (F.monomialEquiv k hF hu.ne_zero g) ≤ 1 ↔ _
  by_cases hg : F.monomialEquiv k hF hu.ne_zero g = 0
  · rw [hg, map_zero]
    exact iff_of_true zero_le' (zero_mem _)
  · rw [primeValuation_eq _ hg, mem_stalkSubring_iff _ hg, WithZero.exp_le_one_iff, neg_nonpos]

/-- **The derivations keep the valuation ring of `v_u`.** Let `δ` be a derivation of `k(X_Σ)` that
sends the image of `k[S_u]` into itself, where `S_u = {m | ⟨m, u⟩ ≥ 0}`. Then `δ` sends the
valuation ring of `v_u` into itself, since this ring is a localization of `k[S_u]`. -/
theorem map_mem_integer_monomialValuation
    (δ : Derivation k (FF (F.toNormalVariety k hF)) (FF (F.toNormalVariety k hF)))
    (hδ : ∀ a : AddMonoidAlgebra k (dualMonoid (latticeCone {u})),
      ∃ b : AddMonoidAlgebra k (dualMonoid (latticeCone {u})),
        F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ _) b) =
          δ (F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ _) a)))
    {g : FF (F.toNormalVariety k hF)} (hg : g ∈ (F.monomialValuation k hF hu).integer) :
    δ g ∈ (F.monomialValuation k hF hu).integer := by
  letI : Algebra (AddMonoidAlgebra k (dualMonoid (rayFanRay hu.ne_zero).1))
      (((rayFan hu.ne_zero).toNormalVariety k (rayFan_nonempty hu.ne_zero)).toScheme.presheaf.stalk
        ((rayFan hu.ne_zero).rayDivisor k (rayFan_nonempty hu.ne_zero) (rayFanRay hu.ne_zero)).1) :=
    ((rayFan hu.ne_zero).rayStalkHom k (rayFanRay hu.ne_zero)).toAlgebra
  letI : Algebra
      (((rayFan hu.ne_zero).toNormalVariety k (rayFan_nonempty hu.ne_zero)).toScheme.presheaf.stalk
        ((rayFan hu.ne_zero).rayDivisor k (rayFan_nonempty hu.ne_zero) (rayFanRay hu.ne_zero)).1)
      (FF (F.toNormalVariety k hF)) :=
    ((F.monomialEquiv k hF hu.ne_zero).symm.toAlgHom.toRingHom.comp (algebraMap _ _)).toAlgebra
  letI : Algebra (AddMonoidAlgebra k (dualMonoid (rayFanRay hu.ne_zero).1))
      (FF (F.toNormalVariety k hF)) :=
    ((algebraMap
      (((rayFan hu.ne_zero).toNormalVariety k (rayFan_nonempty hu.ne_zero)).toScheme.presheaf.stalk
        ((rayFan hu.ne_zero).rayDivisor k (rayFan_nonempty hu.ne_zero) (rayFanRay hu.ne_zero)).1)
      (FF (F.toNormalVariety k hF))).comp
        ((rayFan hu.ne_zero).rayStalkHom k (rayFanRay hu.ne_zero))).toAlgebra
  haveI : IsScalarTower (AddMonoidAlgebra k (dualMonoid (rayFanRay hu.ne_zero).1))
      (((rayFan hu.ne_zero).toNormalVariety k (rayFan_nonempty hu.ne_zero)).toScheme.presheaf.stalk
        ((rayFan hu.ne_zero).rayDivisor k (rayFan_nonempty hu.ne_zero) (rayFanRay hu.ne_zero)).1)
      (FF (F.toNormalVariety k hF)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalization.AtPrime
      (((rayFan hu.ne_zero).toNormalVariety k (rayFan_nonempty hu.ne_zero)).toScheme.presheaf.stalk
        ((rayFan hu.ne_zero).rayDivisor k (rayFan_nonempty hu.ne_zero) (rayFanRay hu.ne_zero)).1)
      (orbitIdeal k
        ((rayFan hu.ne_zero).isFaceOf_latticeCone_generator (rayFanRay hu.ne_zero)).le) :=
    (rayFan hu.ne_zero).isLocalization_rayStalkHom k (rayFanRay hu.ne_zero)
  have e : ∀ c : AddMonoidAlgebra k (dualMonoid (rayFanRay hu.ne_zero).1),
      algebraMap (AddMonoidAlgebra k (dualMonoid (rayFanRay hu.ne_zero).1))
        (FF (F.toNormalVariety k hF)) c =
      F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ _) c) := fun c => by
    change (F.monomialEquiv k hF hu.ne_zero).symm (algebraMap
      (((rayFan hu.ne_zero).toNormalVariety k (rayFan_nonempty hu.ne_zero)).toScheme.presheaf.stalk
        ((rayFan hu.ne_zero).rayDivisor k (rayFan_nonempty hu.ne_zero) (rayFanRay hu.ne_zero)).1)
      (FF ((rayFan hu.ne_zero).toNormalVariety k (rayFan_nonempty hu.ne_zero)))
      ((rayFan hu.ne_zero).rayStalkHom k (rayFanRay hu.ne_zero) c)) = _
    rw [(rayFan hu.ne_zero).algebraMap_rayStalkHom k (rayFan_nonempty hu.ne_zero)
      (rayFanRay hu.ne_zero) c, AlgEquiv.symm_apply_eq, F.monomialEquiv_torusFun k hF hu]
  have hA : ∀ a : AddMonoidAlgebra k (dualMonoid (rayFanRay hu.ne_zero).1),
      δ (algebraMap _ (FF (F.toNormalVariety k hF)) a) ∈
        (algebraMap (AddMonoidAlgebra k (dualMonoid (rayFanRay hu.ne_zero).1))
          (FF (F.toNormalVariety k hF))).range := fun a => by
    obtain ⟨b, hb⟩ := hδ a
    exact RingHom.mem_range.mpr ⟨b, (e b).trans (hb.trans (congrArg δ (e a).symm))⟩
  rw [mem_integer_monomialValuation_iff] at hg ⊢
  obtain ⟨s, hs⟩ := RingHom.mem_range.mp hg
  have hy : g ∈ (algebraMap
      (((rayFan hu.ne_zero).toNormalVariety k (rayFan_nonempty hu.ne_zero)).toScheme.presheaf.stalk
        ((rayFan hu.ne_zero).rayDivisor k (rayFan_nonempty hu.ne_zero) (rayFanRay hu.ne_zero)).1)
      (FF (F.toNormalVariety k hF))).range := by
    refine RingHom.mem_range.mpr ⟨s, ?_⟩
    change (F.monomialEquiv k hF hu.ne_zero).symm (algebraMap _ _ s) = g
    rw [hs, AlgEquiv.symm_apply_apply]
  obtain ⟨t, ht⟩ := RingHom.mem_range.mp
    (Derivation.map_mem_range_of_isLocalization
      (S := ((rayFan hu.ne_zero).toNormalVariety k
        (rayFan_nonempty hu.ne_zero)).toScheme.presheaf.stalk
        ((rayFan hu.ne_zero).rayDivisor k (rayFan_nonempty hu.ne_zero) (rayFanRay hu.ne_zero)).1)
      (orbitIdeal k
        ((rayFan hu.ne_zero).isFaceOf_latticeCone_generator (rayFanRay hu.ne_zero)).le).primeCompl
      δ hA hy)
  change (F.monomialEquiv k hF hu.ne_zero).symm (algebraMap _ _ t) = δ g at ht
  exact RingHom.mem_range.mpr ⟨t, (AlgEquiv.symm_apply_eq _).mp ht⟩

/-! ## The derivations that keep `k[S_u]` -/

/-- The derivation `∂_w` sends the image of `k[S_u]` into itself. -/
theorem exists_logDeriv_latticeCone (w : Fin n → ℤ)
    (a : AddMonoidAlgebra k (dualMonoid (latticeCone {u}))) :
    ∃ b : AddMonoidAlgebra k (dualMonoid (latticeCone {u})),
      F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ _) b) =
        F.logDeriv k hF w
          (F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ _) a)) :=
  ⟨weightDeriv k _ w a, by rw [F.logDeriv_torusFun k hF, weightDeriv_dualMonoidMap]⟩

/-- Let `⟨m₀, u⟩ = 1`. The derivation `(χ^{m₀})⁻¹ ∂_u` sends the image of `k[S_u]` into itself. It
sends `χ^m` to `⟨m, u⟩ χ^{m - m₀}`, and `m - m₀ ∈ S_u` when `⟨m, u⟩ ≥ 1`. -/
theorem exists_monomialDeriv {m₀ : Fin n → ℤ} (hm₀ : m₀ ⬝ᵥ u = 1)
    (a : AddMonoidAlgebra k (dualMonoid (latticeCone {u}))) :
    ∃ b : AddMonoidAlgebra k (dualMonoid (latticeCone {u})),
      F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ _) b) =
        ((F.character k hF m₀)⁻¹ • F.logDeriv k hF u)
          (F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ _) a)) := by
  have hS : ∀ m : Fin n → ℤ, m ∈ dualMonoid (latticeCone {u}) ↔ 0 ≤ m ⬝ᵥ u := fun m => by
    rw [mem_dualMonoid_latticeCone]
    simp only [Finset.mem_singleton, forall_eq]
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp only [map_zero]⟩
  | add a a' ha ha' =>
    obtain ⟨b, hb⟩ := ha
    obtain ⟨b', hb'⟩ := ha'
    exact ⟨b + b', by simp only [map_add, hb, hb']⟩
  | single m c =>
    have hmS := (hS m).mp m.2
    simp only [dualMonoidMap_single, Derivation.smul_apply, F.logDeriv_torusFun k hF,
      weightDeriv_single, AddSubmonoid.coe_inclusion, smul_eq_mul]
    by_cases hm : (m : Fin n → ℤ) ⬝ᵥ u = 0
    · refine ⟨0, ?_⟩
      simp [hm]
    · have h1 : (m : Fin n → ℤ) - m₀ ∈ dualMonoid (latticeCone {u}) :=
        (hS _).mpr (by
          rw [sub_dotProduct, hm₀]
          omega)
      have e : (⟨-m₀, mem_dualMonoid_bot (-m₀)⟩ : dualMonoid (⊥ : PointedCone ℝ (NR n))) +
          AddSubmonoid.inclusion
            (dualMonoid_anti (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ latticeCone {u})) m =
          AddSubmonoid.inclusion
            (dualMonoid_anti (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ latticeCone {u})) ⟨_, h1⟩ :=
        Subtype.ext (sub_eq_neg_add (m : Fin n → ℤ) m₀).symm
      refine ⟨single ⟨_, h1⟩ ((((m : Fin n → ℤ) ⬝ᵥ u : ℤ) : k) * c), ?_⟩
      rw [dualMonoidMap_single, ← F.character_neg k hF, ← F.torusFun_single k hF,
        ← map_mul (F.torusFun k hF), single_mul_single, one_mul]
      exact congrArg (fun x => F.torusFun k hF
        (single x ((((m : Fin n → ℤ) ⬝ᵥ u : ℤ) : k) * c))) e.symm

/-! ## The order of the log form along `v_u` -/

/-- **A test for a log form to be regular along `v_u`.** Let `v_u (χ^{bᵢ}) ≤ 1` for each `i`, and
let `v_u (g χ^{-Σ bᵢ}) ≤ 1`. Then `g dχ^{b₁} / χ^{b₁} ∧ ... ∧ dχ^{bₙ} / χ^{bₙ}` is regular on the
valuation ring of `v_u`. -/
theorem smul_logWedge_mem_integer (b : Fin (F.toNormalVariety k hF).dim → Fin n → ℤ)
    {g : FF (F.toNormalVariety k hF)}
    (hb : ∀ i, F.monomialValuation k hF hu (F.character k hF (b i)) ≤ 1)
    (h : F.monomialValuation k hF hu (g * F.character k hF (-∑ i, b i)) ≤ 1) :
    g • F.logWedge k hF b ∈ formLattice (F.monomialValuation k hF hu).integer := by
  rw [F.logWedge_eq_smul k hF, smul_smul]
  exact AddSubgroup.subset_closure
    ⟨_, (Valuation.mem_integer_iff _ _).mpr h, fun i => F.character k hF (b i),
      fun i => (Valuation.mem_integer_iff _ _).mpr (hb i), rfl⟩

/-- **The log form has order `-1` along `v_u`.** The form `g ω` is regular on the valuation ring of
`v_u` if and only if `v_u (g) ≤ exp (-1)`, that is `ord_{v_u} g ≥ 1`. -/
theorem formOrd_monomialValuation_logForm :
    FormOrd (F.monomialValuation k hF hu) (F.logForm k hF) (-1) := by
  obtain ⟨m₀, hm₀⟩ := hu.exists_dotProduct_eq_one
  have hv₀ : F.monomialValuation k hF hu (F.character k hF m₀) = WithZero.exp (-1) := by
    rw [monomialValuation_character, hm₀]
  intro g _
  constructor
  · intro h
    have hδ : ∀ p l, ∀ x ∈ (F.monomialValuation k hF hu).integer,
        F.rayDerivs k hF u m₀ p l x ∈ (F.monomialValuation k hF hu).integer := by
      intro p l x hx
      by_cases hl : l = p
      · rw [hl, rayDerivs, Pi.mulSingle_eq_same, Function.update_self]
        exact F.map_mem_integer_monomialValuation k hF hu _
          (F.exists_monomialDeriv k hF hm₀) hx
      · rw [rayDerivs, Pi.mulSingle_eq_of_ne hl, one_smul, Function.update_of_ne hl]
        exact F.map_mem_integer_monomialValuation k hF hu _
          (F.exists_logDeriv_latticeCone k hF _) hx
    have key : g * (F.character k hF m₀)⁻¹ =
        ∑ p, ((m₀ (F.formIndex k hF p) : ℤ) : FF (F.toNormalVariety k hF)) *
          wedgeCoeff (F.rayDerivs k hF u m₀ p) (g • F.logForm k hF) := by
      simp only [map_smul, F.wedgeCoeff_rayDerivs_logForm k hF, smul_eq_mul]
      calc g * (F.character k hF m₀)⁻¹ = g * (F.character k hF m₀)⁻¹ *
            ((m₀ ⬝ᵥ u : ℤ) : FF (F.toNormalVariety k hF)) := by
            rw [hm₀, Int.cast_one, mul_one]
        _ = _ := by
          rw [← F.sum_formIndex k hF, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
    have hmem : g * (F.character k hF m₀)⁻¹ ∈ (F.monomialValuation k hF hu).integer := by
      rw [key]
      exact Subring.sum_mem _ fun p _ => mul_mem (intCast_mem _ _)
        (wedgeCoeff_mem (F.rayDerivs k hF u m₀ p) (hδ p) h)
    rw [Valuation.mem_integer_iff, map_mul, map_inv₀, hv₀, ← WithZero.exp_neg, neg_neg] at hmem
    calc F.monomialValuation k hF hu g =
          F.monomialValuation k hF hu g * WithZero.exp 1 * WithZero.exp (-1) := by
          rw [mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, mul_one]
      _ ≤ 1 * WithZero.exp (-1) := by gcongr
      _ = WithZero.exp (-1) := one_mul _
  · intro h
    rw [F.logForm_eq_sum k hF hm₀, Finset.smul_sum]
    refine sum_mem fun p _ => ?_
    have e : g • (((u (F.formIndex k hF p) : ℤ) : FF (F.toNormalVariety k hF)) •
        F.logWedge k hF (F.rayFamily k hF u m₀ p)) =
        u (F.formIndex k hF p) • (g • F.logWedge k hF (F.rayFamily k hF u m₀ p)) := by
      rw [smul_comm g]
      first
      | exact Int.cast_smul_eq_zsmul _ _ _
      | exact (zsmul_eq_smul_cast _ _ _).symm
      | norm_cast
    refine (congrArg (· ∈ formLattice (F.monomialValuation k hF hu).integer) e).mpr ?_
    refine zsmul_mem (F.smul_logWedge_mem_integer k hF hu (F.rayFamily k hF u m₀ p)
      (fun i => ?_) ?_) _
    · rw [monomialValuation_character, F.rayFamily_dotProduct k hF hm₀, WithZero.exp_le_one_iff]
      split_ifs <;> omega
    · rw [map_mul, monomialValuation_character, neg_dotProduct,
        F.sum_rayFamily_dotProduct k hF hm₀, neg_neg]
      calc F.monomialValuation k hF hu g * WithZero.exp 1 ≤
            WithZero.exp (-1) * WithZero.exp 1 := by gcongr
        _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]

/-! ## The log discrepancy and the mld -/

/-- **The log discrepancy of a monomial valuation.** Let `σ` be a cone of the fan and let `u` be a
primitive lattice point of the relative interior of `σ`. Let `(X_Σ, Δ)` be a pair whose canonical
divisor is the divisor of the log form `ω`, and let `K + Δ = Σ rᵢ div(χ^{mᵢ})` on an open set `U`
that contains `x_σ`. Then the log discrepancy of `v_u` is `-Σ rᵢ ⟨mᵢ, u⟩`. -/
theorem logDiscrepancyIs_monomialValuation (P : Pair (F.toNormalVariety k hF))
    (hω : P.K.ω = F.logForm k hF) (σ : F.Cone) (huσ : toNR u ∈ σ.1)
    (hint : ∀ m ∈ dualMonoid σ.1, m ⬝ᵥ u = 0 → IsPerp σ.1 m)
    (U : (F.toNormalVariety k hF).toScheme.Opens) (hU : F.chartPoint k hF σ (le_refl σ.1) ∈ U)
    {N : ℕ} (r : Fin N → ℝ) (m : Fin N → Fin n → ℤ)
    (hKΔ : ∀ Q : PrimeDivisor (F.toNormalVariety k hF), Q.1 ∈ U →
      P.KΔ Q = ∑ i, r i * (ordAt (F.character k hF (m i)) Q : ℝ)) :
    LogDiscrepancyIs P (F.monomialValuation k hF hu) (-∑ i, r i * ((m i ⬝ᵥ u : ℤ) : ℝ)) := by
  refine ⟨F.chartPoint k hF σ (le_refl σ.1), F.isCentre_monomialValuation k hF hu σ huσ hint, U, hU,
    N, r, fun i => F.character k hF (m i), fun i => m i ⬝ᵥ u, -1,
    fun i => F.monomialValuation_character k hF hu (m i), ?_, hKΔ, ?_⟩
  · rw [hω]
    exact F.formOrd_monomialValuation_logForm k hF hu
  · push_cast
    ring

include hu in
/-- **The toric upper bound of the minimal log discrepancy.** Let `σ` be a cone of the fan and let
`u` be a primitive lattice point of the relative interior of `σ`. Let `(X_Σ, Δ)` be a pair whose
canonical divisor is the divisor of the log form `ω`, and let `K + Δ = Σ rᵢ div(χ^{mᵢ})` on an open
set that contains `x_σ`. Then `mld (x_σ) ≤ -Σ rᵢ ⟨mᵢ, u⟩`. -/
theorem mld_le_monomialValuation (P : Pair (F.toNormalVariety k hF))
    (hω : P.K.ω = F.logForm k hF) (σ : F.Cone) (huσ : toNR u ∈ σ.1)
    (hint : ∀ m ∈ dualMonoid σ.1, m ⬝ᵥ u = 0 → IsPerp σ.1 m)
    (U : (F.toNormalVariety k hF).toScheme.Opens) (hU : F.chartPoint k hF σ (le_refl σ.1) ∈ U)
    {N : ℕ} (r : Fin N → ℝ) (m : Fin N → Fin n → ℤ)
    (hKΔ : ∀ Q : PrimeDivisor (F.toNormalVariety k hF), Q.1 ∈ U →
      P.KΔ Q = ∑ i, r i * (ordAt (F.character k hF (m i)) Q : ℝ)) :
    mld P (F.chartPoint k hF σ (le_refl σ.1)) ≤
      (((-∑ i, r i * ((m i ⬝ᵥ u : ℤ) : ℝ) : ℝ)) : WithBot ℝ) := by
  have hA := F.logDiscrepancyIs_monomialValuation k hF hu P hω σ huσ hint U hU r m hKΔ
  have hv := F.isDivisorial_monomialValuation k hF hu
  have hc := F.isCentre_monomialValuation k hF hu σ huσ hint
  unfold mld
  split_ifs with hneg
  · exact bot_le
  · refine WithBot.coe_le_coe.mpr (csInf_le ⟨0, ?_⟩ ⟨_, hv, hc, hA⟩)
    rintro A ⟨w, hw, hwc, hwA⟩
    exact not_lt.mp fun hlt => hneg ⟨w, A, hw, hwc, hwA, hlt⟩

end Fan

end MinimalModel.Toric
