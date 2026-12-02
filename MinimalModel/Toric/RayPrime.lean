/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.OrbitIdealRay
import MinimalModel.Toric.Divisor

/-!
# The height-one primes of a chart that contain a monomial

The first part of step C2 of milestone S6. Let `σ` be a cone of a fan `Σ` and `k` a field. A prime
`p` of height one of `k[S_σ]` that contains a monomial `χ^m` is the orbit ideal `I_ρ` of a ray `ρ`
of `Σ` in `σ`. So the prime divisors of the chart `U_σ` off the torus are the `D_ρ ∩ U_σ` (Cox,
Little and Schenck, Section 4.1).

The proof does not need the homogeneous core of `p`. Let `u_ρ` be the generators of the rays `ρ` in
`σ`; they span `σ`, so `m ∈ S_σ` exactly when `⟨m, u_ρ⟩ ≥ 0` for each `ρ`. Suppose that for each
`ρ` some `m_ρ ∈ S_σ` with `⟨m_ρ, u_ρ⟩ > 0` has `χ^{m_ρ} ∉ p`. The sum `m' = Σ m_ρ` has
`⟨m', u_ρ⟩ ≥ 1` for each `ρ` and `χ^{m'} ∉ p`. For `N` large, `w = N m' - m` lies in `S_σ`, and
`(χ^{m'})^N = χ^m χ^w ∈ p`, a contradiction. So some ray `ρ` has `χ^{m''} ∈ p` for each `m'' ∈ S_σ`
with `⟨m'', u_ρ⟩ > 0`, that is `I_ρ ⊆ p`. Both are primes of height one, so `I_ρ = p`.

## Main results

* `Fan.mem_dualMonoid_iff_generator`: `m ∈ S_σ` exactly when `⟨m, u_ρ⟩ ≥ 0` for the rays `ρ` in `σ`.
* `Fan.exists_ray_orbitIdeal_le`: a prime of `k[S_σ]` that contains a monomial contains the orbit
  ideal `I_ρ` of a ray `ρ` in `σ`.
* `Fan.exists_ray_eq_orbitIdeal`: a prime of height one of `k[S_σ]` that contains a monomial is the
  orbit ideal `I_ρ` of a ray `ρ` in `σ`.
-/

noncomputable section

namespace MinimalModel.Toric

open AddMonoidAlgebra

variable {n : ℕ} (k : Type*) [Field k]

namespace Fan

variable (F : Fan n)

/-- A lattice point `m` lies in `S_σ`, for a cone `σ` of the fan, exactly when `⟨m, u_ρ⟩ ≥ 0` for
the generator `u_ρ` of each ray `ρ` of the fan in `σ`. -/
theorem mem_dualMonoid_iff_generator {σ : PointedCone ℝ (NR n)} (hσ : σ ∈ F.cones)
    (m : Fin n → ℤ) :
    m ∈ dualMonoid σ ↔ ∀ ρ : F.Ray, ρ.1 ≤ σ → 0 ≤ m ⬝ᵥ F.generator ρ := by
  constructor
  · intro hm ρ hρ
    have h := hm _ (hρ (F.toNR_generator_mem ρ))
    rwa [toNR_dotProduct_toNR, Int.cast_nonneg_iff] at h
  · intro hm v hv
    rw [F.eq_hull_generator hσ] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ρ, hρ, rfl⟩ := hx
      rw [toNR_dotProduct_toNR, Int.cast_nonneg_iff]
      exact hm ρ hρ
    | zero => simp
    | add x y _ _ hx hy =>
      rw [dotProduct_add]
      exact add_nonneg hx hy
    | smul a x _ hx =>
      rw [← Nonneg.coe_smul, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg a.2 hx

/-- **A prime that contains a monomial contains the orbit ideal of a ray.** Let `σ` be a cone of the
fan and `p` a prime of `k[S_σ]` with `χ^m ∈ p`. Some ray `ρ` of the fan in `σ` has `χ^{m'} ∈ p` for
each `m' ∈ S_σ` with `⟨m', u_ρ⟩ > 0`, so `I_ρ ⊆ p`. -/
theorem exists_ray_orbitIdeal_le {σ : PointedCone ℝ (NR n)} (hσ : σ ∈ F.cones)
    (p : Ideal (AddMonoidAlgebra k (dualMonoid σ))) [hp : p.IsPrime] {m : dualMonoid σ}
    (hm : single m (1 : k) ∈ p) :
    ∃ (ρ : F.Ray) (hρ : ρ.1 ≤ σ), orbitIdeal k hρ ≤ p := by
  classical
  obtain ⟨ρ, hρ, hall⟩ : ∃ ρ : F.Ray, ρ.1 ≤ σ ∧ ∀ m' : dualMonoid σ,
      0 < (m' : Fin n → ℤ) ⬝ᵥ F.generator ρ → single m' (1 : k) ∈ p := by
    by_contra hcon
    push Not at hcon
    choose! f hfpos hfnot using hcon
    let R : Finset F.Ray := Finset.univ.filter fun ρ => ρ.1 ≤ σ
    have hR : ∀ ρ : F.Ray, ρ.1 ≤ σ → ρ ∈ R := fun ρ hρ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩
    let m' : dualMonoid σ := ∑ ρ ∈ R, f ρ
    have hm'def : (m' : Fin n → ℤ) = ∑ ρ ∈ R, (f ρ : Fin n → ℤ) :=
      AddSubmonoid.coe_finsetSum _ _ _
    have hm'pos : ∀ ρ : F.Ray, ρ.1 ≤ σ → 1 ≤ (m' : Fin n → ℤ) ⬝ᵥ F.generator ρ := by
      intro ρ hρ
      have hsum : (m' : Fin n → ℤ) ⬝ᵥ F.generator ρ =
          ∑ ρ' ∈ R, (f ρ' : Fin n → ℤ) ⬝ᵥ F.generator ρ := by
        rw [hm'def, sum_dotProduct]
      have hle : (f ρ : Fin n → ℤ) ⬝ᵥ F.generator ρ ≤
          ∑ ρ' ∈ R, (f ρ' : Fin n → ℤ) ⬝ᵥ F.generator ρ :=
        Finset.single_le_sum (f := fun ρ' => (f ρ' : Fin n → ℤ) ⬝ᵥ F.generator ρ)
          (fun ρ' _ => (F.mem_dualMonoid_iff_generator hσ _).mp (f ρ').2 ρ hρ)
          (hR ρ hρ)
      have := hfpos ρ hρ
      omega
    have hm'not : single m' (1 : k) ∉ p := by
      have hprod : single m' (1 : k) = ∏ ρ ∈ R, single (f ρ) (1 : k) := by
        rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one]
      rw [hprod, Ideal.IsPrime.prod_mem_iff]
      rintro ⟨ρ, hρR, hρp⟩
      exact hfnot ρ (Finset.mem_filter.mp hρR).2 hρp
    let N : ℕ := ∑ ρ ∈ R, ((m : Fin n → ℤ) ⬝ᵥ F.generator ρ).toNat
    have hw : N • (m' : Fin n → ℤ) - m ∈ dualMonoid σ := by
      rw [F.mem_dualMonoid_iff_generator hσ]
      intro ρ hρ
      rw [sub_dotProduct, smul_dotProduct, nsmul_eq_mul]
      have h1 := hm'pos ρ hρ
      have h2 : ((m : Fin n → ℤ) ⬝ᵥ F.generator ρ).toNat ≤ N :=
        Finset.single_le_sum (f := fun ρ' => ((m : Fin n → ℤ) ⬝ᵥ F.generator ρ').toNat)
          (fun _ _ => Nat.zero_le _) (hR ρ hρ)
      have h3 := Int.self_le_toNat ((m : Fin n → ℤ) ⬝ᵥ F.generator ρ)
      have h4 : ((((m : Fin n → ℤ) ⬝ᵥ F.generator ρ).toNat : ℕ) : ℤ) ≤ (N : ℤ) := by
        exact_mod_cast h2
      have h5 : (N : ℤ) * 1 ≤ N * ((m' : Fin n → ℤ) ⬝ᵥ F.generator ρ) :=
        mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg N)
      linarith
    have heq : single m' (1 : k) ^ N = single m (1 : k) * single ⟨_, hw⟩ 1 := by
      rw [single_pow, one_pow, single_mul_single, mul_one]
      congr 1
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_nsmul, AddMemClass.coe_add]
      abel
    have hin : single m' (1 : k) ^ N ∈ p := by
      rw [heq]
      exact Ideal.mul_mem_right _ _ hm
    exact hm'not (hp.mem_of_pow_mem N hin)
  refine ⟨ρ, hρ, ?_⟩
  have hperp : ∀ m' : Fin n → ℤ, IsPerp ρ.1 m' ↔ m' ⬝ᵥ F.generator ρ = 0 := by
    intro m'
    rw [← isPerp_latticeCone_singleton_iff, F.latticeCone_generator ρ]
  intro x hx
  rw [← sum_coeff_single x, Finsupp.sum]
  refine sum_mem fun m' _ => ?_
  rcases (single_mem_orbitIdeal_iff k hρ m' _).mp (single_coeff_mem_orbitIdeal k hρ hx m')
    with h | h
  · rw [h]
    simp
  · rw [hperp] at h
    have hpos : 0 < (m' : Fin n → ℤ) ⬝ᵥ F.generator ρ :=
      lt_of_le_of_ne ((F.mem_dualMonoid_iff_generator hσ _).mp m'.2 ρ hρ) (Ne.symm h)
    have h2 : single m' (x.coeff m') = x.coeff m' • single m' (1 : k) := by
      rw [smul_single', mul_one]
    rw [h2, Algebra.smul_def]
    exact Ideal.mul_mem_left (I := p) _ (hall m' hpos)

/-- **A height-one prime of a chart that contains a monomial is the orbit ideal of a ray.** Let `σ`
be a cone of the fan and `p` a prime of height one of `k[S_σ]` with `χ^m ∈ p`. Then `p = I_ρ` for a
ray `ρ` of the fan in `σ`. -/
theorem exists_ray_eq_orbitIdeal {σ : PointedCone ℝ (NR n)} (hσ : σ ∈ F.cones)
    (p : Ideal (AddMonoidAlgebra k (dualMonoid σ))) [p.IsPrime] (hp : p.height = 1)
    {m : dualMonoid σ} (hm : single m (1 : k) ∈ p) :
    ∃ (ρ : F.Ray) (hρ : ρ.1 ≤ σ), p = orbitIdeal k hρ := by
  obtain ⟨ρ, hρ, hle⟩ := F.exists_ray_orbitIdeal_le k hσ p hm
  have hface : (latticeCone {F.generator ρ}).IsFaceOf σ := by
    rw [F.latticeCone_generator ρ]
    exact F.isFaceOf_of_le hσ ρ hρ
  have hcongr : ∀ {τ : PointedCone ℝ (NR n)} (h : τ ≤ σ), τ = ρ.1 →
      orbitIdeal k h = orbitIdeal k hρ := by
    rintro _ _ rfl
    rfl
  have h1 : (orbitIdeal k hρ).height = 1 := by
    rw [← hcongr hface.le (F.latticeCone_generator ρ)]
    exact height_orbitIdeal_ray k (F.rational σ hσ) hface (F.isPrimitive_generator ρ)
  have : (orbitIdeal k hρ).FiniteHeight := ⟨Or.inr (by rw [h1]; exact ENat.one_ne_top)⟩
  exact ⟨ρ, hρ, (Ideal.eq_of_le_of_height_le (h := hle) (h_height := (hp.trans h1.symm).le)).symm⟩

end Fan

end MinimalModel.Toric
