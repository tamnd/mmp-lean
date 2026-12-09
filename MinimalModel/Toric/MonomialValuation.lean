/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.Canonical
import MinimalModel.Fidelity.Places

/-!
# The monomial valuations of a toric variety

The first part of step E2 of milestone S6. Let `X_Σ` be the toric variety of a fan `Σ` in `ℝⁿ`, and
let `u ∈ N = ℤⁿ` be primitive. The monomial valuation `v_u` of `k(X_Σ)` sends a Laurent polynomial
`Σ c_m χ^m` to `exp (-min {⟨m, u⟩ | c_m ≠ 0})`. This file builds `v_u` and shows that it is a
divisorial valuation in the sense of `MinimalModel.IsDivisorial`.

The construction uses the fan `rayFan` of the one ray `cone(u)` (`Fan.rayFan`). Its toric variety
`X_u` has the prime divisor `D_u`, and the function fields of `X_Σ` and `X_u` are both the fraction
field of `k[M]` (`Fan.isFractionRing_torusFun`). So the valuation of `D_u` (`primeValuation`)
gives a valuation of `k(X_Σ)` (`Fan.monomialValuation`). It does not depend on `Σ`, and `Σ` need
not contain `cone(u)`.

* The character `χ^m` has the value `exp (-⟨m, u⟩)` (`Fan.monomialValuation_character`), and the
  nonzero constants have the value `1` (`Fan.monomialValuation_algebraMap`).
* The stalk of `X_u` at `D_u` is the localization of `k[S_u]` at the orbit ideal, where
  `S_u = {m | ⟨m, u⟩ ≥ 0}`. So an element of `k[S_u]` has value at most `1`
  (`Fan.monomialValuation_le_one`), and value `1` when it is not in the orbit ideal, that is when it
  has a monomial `χ^m` with `⟨m, u⟩ = 0` (`Fan.monomialValuation_eq_one`).
* Let `u_j ≠ 0`. The vectors `mᵢ = u_j eᵢ - uᵢ e_j` for `i ≠ j` lie in `u^⊥`, and they are linearly
  independent. A nonzero polynomial in the characters `χ^{mᵢ}` is a nonzero element of `k[u^⊥]`, so
  it has value `1`. With `χ^{m₀}` for `⟨m₀, u⟩ = 1`, this shows that `v_u` is divisorial
  (`Fan.isDivisorial_monomialValuation`).

## Main results

* `MinimalModel.Toric.Fan.monomialValuation`: the monomial valuation `v_u` of `k(X_Σ)`.
* `MinimalModel.Toric.Fan.monomialValuation_character`: `v_u (χ^m) = exp (-⟨m, u⟩)`.
* `MinimalModel.Toric.Fan.isDivisorial_monomialValuation`: `v_u` is divisorial.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AddMonoidAlgebra

namespace MinimalModel.Toric

variable {n : ℕ}

/-- The cone of a nonzero lattice point is strongly convex. -/
theorem isStronglyConvex_latticeCone_singleton {u : Fin n → ℤ} (hu : u ≠ 0) :
    IsStronglyConvex (latticeCone {u}) := by
  intro v hv hv'
  obtain ⟨r, hr, rfl⟩ := mem_latticeCone_singleton.mp hv
  obtain ⟨s, hs, hs'⟩ := mem_latticeCone_singleton.mp hv'
  have h : (s + r) • toNR u = 0 := by rw [add_smul, hs', neg_add_cancel]
  rcases smul_eq_zero.mp h with h | h
  · rw [show r = 0 by linarith, zero_smul]
  · exact absurd h (toNR_ne_zero hu)

/-- The map `k[S_σ] → k[S_τ]` keeps the constants. -/
theorem dualMonoidMap_algebraMap (k : Type u) [Field k] {σ τ : PointedCone ℝ (NR n)} (h : τ ≤ σ)
    (c : k) : dualMonoidMap k h (algebraMap k _ c) = algebraMap k _ c := by
  show dualMonoidMap k h (single 0 c) = single 0 c
  rw [dualMonoidMap_single, map_zero]

namespace Fan

/-- The fan of the ray `cone(u)` of a nonzero lattice point `u`: the faces of `cone(u)`. -/
def rayFan {u : Fin n → ℤ} (hu : u ≠ 0) : Fan n :=
  ofCone (latticeCone {u}) ⟨{u}, rfl⟩ (isStronglyConvex_latticeCone_singleton hu)

/-- The fan of a ray has a cone. -/
theorem rayFan_nonempty {u : Fin n → ℤ} (hu : u ≠ 0) : (rayFan hu).cones.Nonempty :=
  ⟨_, mem_ofCone_self _ _ _⟩

/-- The ray `cone(u)` of the fan `rayFan`. -/
def rayFanRay {u : Fin n → ℤ} (hu : u ≠ 0) : (rayFan hu).Ray :=
  ⟨latticeCone {u}, mem_ofCone_self _ _ _, u, hu, rfl⟩

/-- The primitive generator of the ray `cone(u)` of a primitive `u` is `u`. -/
theorem generator_rayFanRay {u : Fin n → ℤ} (hu : IsPrimitive u) :
    (rayFan hu.ne_zero).generator (rayFanRay hu.ne_zero) = u :=
  rayGenerator_latticeCone hu

variable (k : Type u) [Field k] (F : Fan n) (hF : F.cones.Nonempty)

/-! ## The valuation of `D_ρ` on `k[S_ρ]` -/

/-- An element of `k[S_ρ]` has valuation at most one along `D_ρ`: it is in the stalk at `D_ρ`. -/
theorem primeValuation_torusFun_le_one (ρ : F.Ray) (a : AddMonoidAlgebra k (dualMonoid ρ.1)) :
    primeValuation (F.rayDivisor k hF ρ)
      (F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ ρ.1) a)) ≤ 1 := by
  rw [← F.algebraMap_rayStalkHom k hF ρ a]
  exact (isCentre_primeValuation _).1 _

/-- An element of `k[S_ρ]` has valuation less than one along `D_ρ` exactly when it is in the orbit
ideal `I_ρ`. The stalk at `D_ρ` is the localization of `k[S_ρ]` at `I_ρ`. -/
theorem primeValuation_torusFun_lt_one_iff (ρ : F.Ray) (a : AddMonoidAlgebra k (dualMonoid ρ.1)) :
    primeValuation (F.rayDivisor k hF ρ)
      (F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ ρ.1) a)) < 1 ↔
      a ∈ orbitIdeal k (F.isFaceOf_latticeCone_generator ρ).le := by
  letI := (F.rayStalkHom k ρ).toAlgebra
  haveI := F.isLocalization_rayStalkHom k ρ
  rw [← F.algebraMap_rayStalkHom k hF ρ a]
  constructor
  · intro h
    by_contra ha
    have hu : IsUnit (F.rayStalkHom k ρ a) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff
        ((F.toricVariety k).presheaf.stalk (F.rayPoint k ρ))
        (orbitIdeal k (F.isFaceOf_latticeCone_generator ρ).le) a).mpr ha
    have h1 := (isCentre_primeValuation (F.rayDivisor k hF ρ)).valuation_unit hu.unit
    rw [IsUnit.unit_spec] at h1
    exact lt_irrefl _ (h1.symm.trans_lt h)
  · intro ha
    exact (isCentre_primeValuation (F.rayDivisor k hF ρ)).2 _
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff
        ((F.toricVariety k).presheaf.stalk (F.rayPoint k ρ))
        (orbitIdeal k (F.isFaceOf_latticeCone_generator ρ).le) a).mpr ha)

/-! ## The monomial valuation -/

variable {u : Fin n → ℤ}

/-- The isomorphism of `k[M]`-algebras between the function fields of `X_Σ` and of the toric variety
`X_u` of the ray `cone(u)`: both are the fraction field of `k[M]`. -/
def monomialEquiv (hu : u ≠ 0) :
    FF (F.toNormalVariety k hF) ≃ₐ[AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))]
      FF ((rayFan hu).toNormalVariety k (rayFan_nonempty hu)) :=
  IsLocalization.algEquiv
    (nonZeroDivisors (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))))) _ _

/-- **The monomial valuation `v_u` of `k(X_Σ)`** for a primitive `u ∈ N`: the valuation of the prime
divisor `D_u` of the toric variety of the ray `cone(u)`, through the isomorphism of function fields.
It sends `Σ c_m χ^m` to `exp (-min {⟨m, u⟩ | c_m ≠ 0})`. -/
def monomialValuation (hu : IsPrimitive u) : Valuation (FF (F.toNormalVariety k hF)) VZ :=
  (primeValuation ((rayFan hu.ne_zero).rayDivisor k (rayFan_nonempty hu.ne_zero)
    (rayFanRay hu.ne_zero))).comap (F.monomialEquiv k hF hu.ne_zero).toAlgHom.toRingHom

variable (hu : IsPrimitive u)

/-- The monomial valuation of an element of `k[M]` is the valuation of `D_u` on `X_u`. -/
theorem monomialValuation_torusFun
    (a : AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))) :
    F.monomialValuation k hF hu (F.torusFun k hF a) =
      primeValuation ((rayFan hu.ne_zero).rayDivisor k (rayFan_nonempty hu.ne_zero)
        (rayFanRay hu.ne_zero))
        ((rayFan hu.ne_zero).torusFun k (rayFan_nonempty hu.ne_zero) a) := by
  rw [monomialValuation, Valuation.comap_apply]
  congr 1
  exact (F.monomialEquiv k hF hu.ne_zero).commutes a

/-- **The monomial valuation of a character**: `v_u (χ^m) = exp (-⟨m, u⟩)`. -/
theorem monomialValuation_character (m : Fin n → ℤ) :
    F.monomialValuation k hF hu (F.character k hF m) = WithZero.exp (-(m ⬝ᵥ u)) := by
  rw [← F.torusFun_single k hF m, monomialValuation_torusFun, torusFun_single,
    primeValuation_eq _ ((rayFan hu.ne_zero).character_ne_zero k _ m), ordAt_character,
    generator_rayFanRay hu]

/-- A nonzero constant has monomial valuation one. -/
theorem monomialValuation_algebraMap {c : k} (hc : c ≠ 0) :
    F.monomialValuation k hF hu (algebraMap k (FF (F.toNormalVariety k hF)) c) = 1 := by
  rw [← F.torusFun_algebraMap k hF c, monomialValuation_torusFun, torusFun_algebraMap,
    primeValuation_eq _ ((map_ne_zero _).mpr hc), ordAt_algebraMap, neg_zero, WithZero.exp_zero]

/-- An element of `k[S_u]`, where `S_u = {m | ⟨m, u⟩ ≥ 0}`, has monomial valuation at most one. -/
theorem monomialValuation_le_one (a : AddMonoidAlgebra k (dualMonoid (latticeCone {u}))) :
    F.monomialValuation k hF hu
      (F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ _) a)) ≤ 1 := by
  rw [monomialValuation_torusFun]
  exact (rayFan hu.ne_zero).primeValuation_torusFun_le_one k _ (rayFanRay hu.ne_zero) a

/-- An element of `k[S_u]` that is not in the orbit ideal of `cone(u)` has monomial valuation
one. -/
theorem monomialValuation_eq_one {a : AddMonoidAlgebra k (dualMonoid (latticeCone {u}))}
    (ha : a ∉ orbitIdeal k
      ((rayFan hu.ne_zero).isFaceOf_latticeCone_generator (rayFanRay hu.ne_zero)).le) :
    F.monomialValuation k hF hu
      (F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ _) a)) = 1 := by
  refine le_antisymm (F.monomialValuation_le_one k hF hu a) (not_lt.mp fun h => ha ?_)
  rw [monomialValuation_torusFun] at h
  exact ((rayFan hu.ne_zero).primeValuation_torusFun_lt_one_iff k _ (rayFanRay hu.ne_zero) a).mp h

/-! ## The monomial valuation is divisorial -/

/-- **The residue field of `v_u` has transcendence degree `n - 1`.** There are `n - 1` functions of
value at most one such that each nonzero polynomial in them has value one: the characters
`χ^{mᵢ}` with `mᵢ = u_j eᵢ - uᵢ e_j` for `i ≠ j`, where `u_j ≠ 0`. -/
theorem exists_residue_monomialValuation :
    ∃ a : Fin ((F.toNormalVariety k hF).dim - 1) → FF (F.toNormalVariety k hF),
      (∀ i, F.monomialValuation k hF hu (a i) ≤ 1) ∧
      ∀ p : MvPolynomial (Fin ((F.toNormalVariety k hF).dim - 1)) k, p ≠ 0 →
        F.monomialValuation k hF hu (MvPolynomial.aeval a p) = 1 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := Function.ne_iff.mp hu.ne_zero
  have hd : (F.toNormalVariety k hF).dim - 1 + 1 = n := by
    have := F.toNormalVariety_dim k hF
    have := j.pos
    omega
  -- The indices `i ≠ j`.
  let s : Fin ((F.toNormalVariety k hF).dim - 1) → Fin n := fun i =>
    Fin.cast hd ((Fin.cast hd.symm j).succAbove i)
  have hs_inj : Function.Injective s := fun i i' h =>
    Fin.succAbove_right_injective (Fin.cast_injective hd h)
  have hs_ne : ∀ i, s i ≠ j := by
    intro i h
    apply Fin.succAbove_ne (Fin.cast hd.symm j) i
    ext
    have := congrArg Fin.val h
    simpa [s] using this
  -- The vectors `mᵢ = u_j e_{s i} - u_{s i} e_j` of `u^⊥`.
  let m : Fin ((F.toNormalVariety k hF).dim - 1) → Fin n → ℤ := fun i =>
    u j • Pi.single (s i) 1 - u (s i) • Pi.single j 1
  have hmu : ∀ i, m i ⬝ᵥ u = 0 := by
    intro i
    simp only [m, sub_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul, one_mul]
    ring
  have hmS : ∀ i, m i ∈ dualMonoid (latticeCone {u}) := fun i =>
    mem_dualMonoid_latticeCone.mpr fun v hv =>
      le_of_eq (by rw [Finset.mem_singleton.mp hv, hmu i])
  let φ₀ : (Fin ((F.toNormalVariety k hF).dim - 1) →₀ ℕ) →+ (Fin n → ℤ) :=
    (Finsupp.linearCombination ℕ m).toAddMonoidHom
  have hφ₀ : ∀ i (c : ℕ), φ₀ (Finsupp.single i c) = c • m i := fun i c => by
    simp [φ₀]
  have hφ₀u : ∀ α, φ₀ α ⬝ᵥ u = 0 := by
    intro α
    induction α using Finsupp.induction_linear with
    | zero => rw [map_zero, zero_dotProduct]
    | add f g hf hg => rw [map_add, add_dotProduct, hf, hg, add_zero]
    | single i c => rw [hφ₀, smul_dotProduct, hmu i, smul_zero]
  have hcoord : ∀ α (i : Fin ((F.toNormalVariety k hF).dim - 1)),
      φ₀ α (s i) = (α i : ℤ) * u j := by
    intro α i
    induction α using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, Pi.add_apply, hf, hg, Finsupp.add_apply, Nat.cast_add, add_mul]
    | single l c =>
      rw [hφ₀, Pi.smul_apply]
      by_cases h : l = i
      · subst h
        simp [m, hs_ne l]
      · have hne : s i ≠ s l := fun h' => h (hs_inj h').symm
        simp [m, Pi.single_apply, hs_ne i, hne, Finsupp.single_apply, h]
  let φ : (Fin ((F.toNormalVariety k hF).dim - 1) →₀ ℕ) →+ dualMonoid (latticeCone {u}) :=
    φ₀.codRestrict (dualMonoid (latticeCone {u})) fun α =>
      mem_dualMonoid_latticeCone.mpr fun v hv =>
        le_of_eq (by rw [Finset.mem_singleton.mp hv, hφ₀u])
  have hφ_inj : Function.Injective φ := by
    intro α β h
    have h1 : φ₀ α = φ₀ β := congrArg Subtype.val h
    ext i
    have h2 := congrFun h1 (s i)
    rw [hcoord, hcoord] at h2
    exact_mod_cast mul_right_cancel₀ hj h2
  have hφ_single : ∀ i, φ (Finsupp.single i 1) = ⟨m i, hmS i⟩ := fun i =>
    Subtype.ext ((hφ₀ i 1).trans (one_smul ℕ (m i)))
  -- The polynomials in the `χ^{mᵢ}` inside `k[S_u]`.
  let b : Fin ((F.toNormalVariety k hF).dim - 1) →
      AddMonoidAlgebra k (dualMonoid (latticeCone {u})) :=
    fun i => single ⟨m i, hmS i⟩ 1
  have haeval : MvPolynomial.aeval b =
      (mapDomainAlgHom k k φ :
        MvPolynomial (Fin ((F.toNormalVariety k hF).dim - 1)) k →ₐ[k] _) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X, mapDomainAlgHom_apply, MvPolynomial.X,
      ← MvPolynomial.single_eq_monomial, mapDomain_single, hφ_single]
  have hinj : Function.Injective (MvPolynomial.aeval b) := by
    intro p q h
    simp only [haeval, mapDomainAlgHom_apply] at h
    exact mapDomain_injective hφ_inj h
  have hτ := ((rayFan hu.ne_zero).isFaceOf_latticeCone_generator (rayFanRay hu.ne_zero)).le
  have horb : (orbitProj k hτ).comp (MvPolynomial.aeval b) = MvPolynomial.aeval b := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    show orbitProj k hτ (single ⟨m i, hmS i⟩ 1) = single ⟨m i, hmS i⟩ 1
    rw [orbitProj_single, if_pos]
    rw [isPerp_latticeCone_singleton_iff, generator_rayFanRay hu]
    exact hmu i
  have hnot : ∀ p, p ≠ 0 → MvPolynomial.aeval b p ∉ orbitIdeal k hτ := by
    intro p hp hmem
    apply hp
    apply hinj
    rw [map_zero, ← horb, AlgHom.comp_apply]
    exact RingHom.mem_ker.mp hmem
  -- The polynomials in the characters `χ^{mᵢ}` of `k(X_Σ)`.
  have hcomp : (MvPolynomial.aeval fun i => F.character k hF (m i)).toRingHom =
      ((F.torusFun k hF).comp (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ _))).comp
        (MvPolynomial.aeval b).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
        MvPolynomial.aeval_C]
      rw [dualMonoidMap_algebraMap, F.torusFun_algebraMap k hF]
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
        MvPolynomial.aeval_X, b, dualMonoidMap_single]
      rfl
  refine ⟨fun i => F.character k hF (m i), fun i => ?_, fun p hp => ?_⟩
  · rw [monomialValuation_character, hmu i, neg_zero, WithZero.exp_zero]
  · have h := RingHom.congr_fun hcomp p
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_comp,
      Function.comp_apply] at h
    rw [h]
    exact F.monomialValuation_eq_one k hF hu (hnot p hp)

/-- **The monomial valuation `v_u` is divisorial.** It is one on the nonzero constants, the
character `χ^{m₀}` with `⟨m₀, u⟩ = 1` has value `exp (-1)`, and its residue field has transcendence
degree `n - 1` over `k` (`Fan.exists_residue_monomialValuation`). -/
theorem isDivisorial_monomialValuation : IsDivisorial (F.monomialValuation k hF hu) := by
  refine ⟨fun c hc => F.monomialValuation_algebraMap k hF hu hc, ?_,
    F.exists_residue_monomialValuation k hF hu⟩
  obtain ⟨c, hc⟩ := hu.exists_dotProduct_eq_one
  exact ⟨F.character k hF c, by rw [monomialValuation_character, hc]⟩

end Fan

end MinimalModel.Toric
