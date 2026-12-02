/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.OrbitIdeal
import MinimalModel.Toric.Separation
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# The orbit ideal of a ray has height one

The second part of step C1 of milestone S6. Let `σ` be a rational polyhedral cone and `ρ = cone(u)`
a ray of `σ`, with `u` primitive. The orbit ideal `I_ρ` of `k[S_σ]`, spanned by the monomials `χ^m`
with `⟨m, u⟩ ≠ 0`, is a prime of height one. So it is the ideal of a prime divisor `D_ρ ∩ U_σ` of the
chart `U_σ` (Cox, Little and Schenck, Section 3.2 and Proposition 4.1.1).

The proof uses Krull's principal ideal theorem. Since `u` is primitive and `ρ` is a face of `σ`,
there is `m₀ ∈ S_σ` with `⟨m₀, u⟩ = 1`: take `c` with `⟨c, u⟩ = 1` (Bezout) and add a multiple of a
point `m_ρ ∈ S_σ` with `ρ = σ ∩ m_ρ^⊥`. Then `I_ρ` is minimal over `(χ^{m₀})`. Let `P ⊆ I_ρ` be a
prime that contains `χ^{m₀}`, and `χ^m` a monomial of `I_ρ`, with `d = ⟨m, u⟩ > 0`. The point
`m - d m₀` lies in `ρ^⊥`, so `m - d m₀ + j m_ρ ∈ S_σ` for some `j`, and
`χ^m χ^{j m_ρ} = (χ^{m₀})^d χ^{m - d m₀ + j m_ρ}` lies in `P`. Since `χ^{j m_ρ}` is not in `I_ρ`, it
is not in `P`, so `χ^m ∈ P`.

## Main results

* `isPerp_latticeCone_singleton_iff`: `m ∈ cone(u)^⊥` exactly when `⟨m, u⟩ = 0`.
* `IsPrimitive.exists_dotProduct_eq_one`: Bezout, a primitive lattice point `u` has `⟨c, u⟩ = 1` for
  some `c`.
* `exists_dotProduct_eq_one_of_isFaceOf`: for a ray `cone(u)` of `σ` with `u` primitive, some
  `m₀ ∈ S_σ` has `⟨m₀, u⟩ = 1`.
* `orbitIdeal_le_of_le`: a prime `P ⊆ I_ρ` that contains `χ^{m₀}` is `I_ρ`.
* `height_orbitIdeal_ray`: the orbit ideal of a ray has height one.
-/

noncomputable section

namespace MinimalModel.Toric

open AddMonoidAlgebra

variable {n : ℕ}

/-- A lattice point `m` lies in `cone(u)^⊥` exactly when `⟨m, u⟩ = 0`. -/
theorem isPerp_latticeCone_singleton_iff {u m : Fin n → ℤ} :
    IsPerp (latticeCone {u}) m ↔ m ⬝ᵥ u = 0 := by
  constructor
  · intro h
    have h1 := h _ (toNR_mem_latticeCone (Finset.mem_singleton_self u))
    rw [toNR_dotProduct_toNR] at h1
    exact_mod_cast h1
  · intro h v hv
    obtain ⟨r, -, rfl⟩ := mem_latticeCone_singleton.mp hv
    rw [dotProduct_smul, toNR_dotProduct_toNR, h, Int.cast_zero, smul_zero]

/-- **Bezout.** A primitive lattice point `u` has `⟨c, u⟩ = 1` for some lattice point `c`. -/
theorem IsPrimitive.exists_dotProduct_eq_one {u : Fin n → ℤ} (hu : IsPrimitive u) :
    ∃ c : Fin n → ℤ, c ⬝ᵥ u = 1 := by
  obtain ⟨c, hc⟩ := exists_sum_mul_eq_content u
  have hu' : content u = 1 := hu
  rw [hu'] at hc
  refine ⟨c, ?_⟩
  show ∑ i, c i * u i = 1
  rw [← hc]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A face `cone(u)` of `σ` is cut out by a point `m_ρ ∈ S_σ` with `⟨m_ρ, u⟩ = 0`. -/
theorem exists_mem_dualMonoid_dotProduct_eq_zero {σ : PointedCone ℝ (NR n)} {u : Fin n → ℤ}
    (hσ : IsRationalPolyhedral σ) (hρ : (latticeCone {u}).IsFaceOf σ) :
    ∃ mρ ∈ dualMonoid σ, (∀ v, v ∈ latticeCone {u} ↔ v ∈ σ ∧ pairing mρ v = 0) ∧
      mρ ⬝ᵥ u = 0 := by
  obtain ⟨mρ, hmρ, hface⟩ := exists_mem_dualMonoid_of_isFaceOf hσ hρ
  refine ⟨mρ, hmρ, hface, ?_⟩
  have h := ((hface (toNR u)).mp (toNR_mem_latticeCone (Finset.mem_singleton_self u))).2
  rw [pairing_toNR] at h
  exact_mod_cast h

/-- For a ray `cone(u)` of a rational polyhedral cone `σ`, with `u` primitive, some `m₀ ∈ S_σ` has
`⟨m₀, u⟩ = 1`. -/
theorem exists_dotProduct_eq_one_of_isFaceOf {σ : PointedCone ℝ (NR n)} {u : Fin n → ℤ}
    (hσ : IsRationalPolyhedral σ) (hρ : (latticeCone {u}).IsFaceOf σ) (hu : IsPrimitive u) :
    ∃ m₀ ∈ dualMonoid σ, m₀ ⬝ᵥ u = 1 := by
  obtain ⟨c, hc⟩ := hu.exists_dotProduct_eq_one
  obtain ⟨mρ, hmρ, hface, hmρu⟩ := exists_mem_dualMonoid_dotProduct_eq_zero hσ hρ
  have hcρ : c ∈ dualMonoid (latticeCone {u}) :=
    mem_dualMonoid_latticeCone.mpr fun v hv => by
      rw [Finset.mem_singleton.mp hv, hc]
      exact zero_le_one
  obtain ⟨j, hj⟩ := (mem_dualMonoid_iff_of_eq_inf_ker hσ hmρ hface).mp hcρ
  refine ⟨_, hj, ?_⟩
  rw [add_dotProduct, smul_dotProduct, hmρu, smul_zero, add_zero, hc]

section Ray

variable (k : Type*) [Field k] {σ : PointedCone ℝ (NR n)} {u : Fin n → ℤ}

/-- Let `cone(u)` be a ray of `σ`, `m₀ ∈ S_σ` with `⟨m₀, u⟩ = 1`, and `P ⊆ I_ρ` a prime that contains
`χ^{m₀}`. Then `P` contains each monomial `χ^m` with `⟨m, u⟩ ≠ 0`. -/
theorem single_mem_of_le_orbitIdeal (hσ : IsRationalPolyhedral σ)
    (hρ : (latticeCone {u}).IsFaceOf σ) {m₀ : dualMonoid σ} (hm₀ : (m₀ : Fin n → ℤ) ⬝ᵥ u = 1)
    {P : Ideal (AddMonoidAlgebra k (dualMonoid σ))} [P.IsPrime] (hP : P ≤ orbitIdeal k hρ.le)
    (h₀ : single m₀ (1 : k) ∈ P) {m : dualMonoid σ} (hm : (m : Fin n → ℤ) ⬝ᵥ u ≠ 0) :
    single m (1 : k) ∈ P := by
  obtain ⟨mρ, hmρ, hface, hmρu⟩ := exists_mem_dualMonoid_dotProduct_eq_zero hσ hρ
  have hd : 0 < (m : Fin n → ℤ) ⬝ᵥ u := by
    have h := mem_dualMonoid.mp m.2 (toNR u)
      (hρ.le (toNR_mem_latticeCone (Finset.mem_singleton_self u)))
    rw [toNR_dotProduct_toNR] at h
    have h' : (0 : ℤ) ≤ (m : Fin n → ℤ) ⬝ᵥ u := by exact_mod_cast h
    omega
  obtain ⟨d, hdu⟩ : ∃ d : ℕ, (d : ℤ) = (m : Fin n → ℤ) ⬝ᵥ u :=
    ⟨((m : Fin n → ℤ) ⬝ᵥ u).toNat, Int.toNat_of_nonneg hd.le⟩
  have hd1 : 0 < d := by omega
  have hw : (m : Fin n → ℤ) - d • (m₀ : Fin n → ℤ) ∈ dualMonoid (latticeCone {u}) :=
    mem_dualMonoid_latticeCone.mpr fun v hv => by
      rw [Finset.mem_singleton.mp hv, sub_dotProduct, smul_dotProduct, hm₀, ← hdu]
      simp
  obtain ⟨j, hj⟩ := (mem_dualMonoid_iff_of_eq_inf_ker hσ hmρ hface).mp hw
  have hjmρ : j • mρ ∈ dualMonoid σ := AddSubmonoid.nsmul_mem _ hmρ j
  have heq : single m (1 : k) * single (⟨j • mρ, hjmρ⟩ : dualMonoid σ) 1 =
      single m₀ (1 : k) ^ d * single (⟨_, hj⟩ : dualMonoid σ) 1 := by
    rw [single_mul_single, single_pow, single_mul_single]
    simp only [one_pow, mul_one]
    congr 1
    apply Subtype.ext
    first
      | (push_cast; abel)
      | (simp only [AddMemClass.coe_add, AddSubmonoidClass.coe_nsmul]; abel)
      | (show (m : Fin n → ℤ) + j • mρ =
          d • (m₀ : Fin n → ℤ) + ((m : Fin n → ℤ) - d • (m₀ : Fin n → ℤ) + j • mρ); abel)
  have hR : single m₀ (1 : k) ^ d * single (⟨_, hj⟩ : dualMonoid σ) 1 ∈ P :=
    Ideal.mul_mem_right (I := P) _ (Ideal.pow_mem_of_mem (I := P) h₀ d hd1)
  rw [← heq] at hR
  rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hR with h | h
  · exact h
  · exfalso
    have h' := hP h
    rw [single_mem_orbitIdeal_iff] at h'
    rcases h' with h' | h'
    · exact one_ne_zero h'
    · apply h'
      rw [isPerp_latticeCone_singleton_iff]
      show (j • mρ) ⬝ᵥ u = 0
      rw [smul_dotProduct, hmρu, smul_zero]

/-- **The orbit ideal of a ray is minimal over `(χ^{m₀})`.** Let `cone(u)` be a ray of `σ` and
`m₀ ∈ S_σ` with `⟨m₀, u⟩ = 1`. A prime `P ⊆ I_ρ` that contains `χ^{m₀}` is `I_ρ`. -/
theorem orbitIdeal_le_of_le (hσ : IsRationalPolyhedral σ)
    (hρ : (latticeCone {u}).IsFaceOf σ) {m₀ : dualMonoid σ} (hm₀ : (m₀ : Fin n → ℤ) ⬝ᵥ u = 1)
    {P : Ideal (AddMonoidAlgebra k (dualMonoid σ))} [P.IsPrime] (hP : P ≤ orbitIdeal k hρ.le)
    (h₀ : single m₀ (1 : k) ∈ P) : orbitIdeal k hρ.le ≤ P := by
  intro x hx
  rw [← sum_coeff_single x, Finsupp.sum]
  refine sum_mem fun m _ => ?_
  rcases (single_mem_orbitIdeal_iff k hρ.le m _).mp (single_coeff_mem_orbitIdeal k hρ.le hx m)
    with h | h
  · rw [h]
    simp
  · rw [isPerp_latticeCone_singleton_iff] at h
    have h1 := single_mem_of_le_orbitIdeal k hσ hρ hm₀ hP h₀ h
    have h2 : single m (x.coeff m) = x.coeff m • single m (1 : k) := by
      rw [smul_single', mul_one]
    rw [h2, Algebra.smul_def]
    exact Ideal.mul_mem_left (I := P) _ h1

/-- **The orbit ideal of a ray has height one.** Let `σ` be a rational polyhedral cone and
`cone(u)` a ray of `σ`, with `u` primitive. Over a field `k`, the orbit ideal `I_ρ` of `k[S_σ]` is a
prime of height one, the ideal of the prime divisor `D_ρ ∩ U_σ` of the chart `U_σ`. -/
theorem height_orbitIdeal_ray (hσ : IsRationalPolyhedral σ)
    (hρ : (latticeCone {u}).IsFaceOf σ) (hu : IsPrimitive u) :
    (orbitIdeal k hρ.le).height = 1 := by
  haveI := hσ.finiteType_dualMonoid k
  haveI : IsNoetherianRing (AddMonoidAlgebra k (dualMonoid σ)) :=
    Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨m₀, hm₀σ, hm₀⟩ := exists_dotProduct_eq_one_of_isFaceOf hσ hρ hu
  obtain ⟨m₀', hm₀'⟩ : ∃ m₀' : dualMonoid σ, (m₀' : Fin n → ℤ) ⬝ᵥ u = 1 := ⟨⟨m₀, hm₀σ⟩, hm₀⟩
  have hmem : single m₀' (1 : k) ∈ orbitIdeal k hρ.le := by
    rw [single_mem_orbitIdeal_iff, isPerp_latticeCone_singleton_iff, hm₀']
    exact Or.inr one_ne_zero
  haveI : (Ideal.span {single m₀' (1 : k)}).IsPrincipal := ⟨⟨_, rfl⟩⟩
  have hmin : orbitIdeal k hρ.le ∈ (Ideal.span {single m₀' (1 : k)}).minimalPrimes := by
    refine ⟨⟨inferInstance, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)⟩, ?_⟩
    intro P hP hPle
    obtain ⟨hPprime, hle⟩ := hP
    haveI := hPprime
    exact orbitIdeal_le_of_le k hσ hρ hm₀' hPle (hle (Ideal.subset_span (Set.mem_singleton _)))
  refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin) ?_
  rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
  intro hbot
  rw [hbot, Ideal.mem_bot, single_eq_zero] at hmem
  exact one_ne_zero hmem

end Ray

end MinimalModel.Toric
