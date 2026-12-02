/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.DualMonoidAlgebra

/-!
# The orbit ideal of a subcone

The first part of step C1 of milestone S6: the torus orbits of `X_Σ` and the torus-invariant prime
divisors `D_ρ`. For cones `τ ≤ σ` of `N_ℝ`, the lattice points `m` of `S_σ = σ^∨ ∩ M` with
`⟨m, v⟩ = 0` for each `v ∈ τ` form a face of the monoid `S_σ`: a sum `m + m'` of two points of `S_σ`
pairs to zero with `v ∈ τ` exactly when both `m` and `m'` do, since both pairings are `≥ 0`. So the
map `χ^m ↦ χ^m` for `m ∈ τ^⊥` and `χ^m ↦ 0` otherwise is a ring map `k[S_σ] → k[S_σ]` (Cox, Little and
Schenck, Lemma 3.2.5). Its kernel is the orbit ideal `I_τ`, spanned by the monomials `χ^m` with
`m ∉ τ^⊥`. When `k` is a domain, `I_τ` is prime, since `k[S_σ]` is a domain. When `τ` is a face of
`σ`, it is the ideal of the closure of the torus orbit `O(τ)` in the chart `U_σ`. When `τ` is a ray
of `σ`, it is the ideal of the prime divisor `D_ρ ∩ U_σ`.

## Main results

* `IsPerp τ m`: the lattice point `m` lies in `τ^⊥`.
* `isPerp_add_iff`: for `τ ≤ σ` and `m, m' ∈ S_σ`, the sum `m + m'` lies in `τ^⊥` exactly when both
  `m` and `m'` do.
* `orbitProj k hτ`: the `k`-algebra map `k[S_σ] → k[S_σ]` that keeps the monomials of `τ^⊥` and
  kills the others, and `coeff_orbitProj`, its coefficients.
* `orbitIdeal k hτ`: the orbit ideal `I_τ`, its kernel. The instance `isPrime_orbitIdeal` shows
  that it is prime over a domain `k`.
* `mem_orbitIdeal_iff`: an element lies in `I_τ` exactly when its coefficients at the points of
  `τ^⊥` vanish. `single_mem_orbitIdeal_iff`: the monomial `a χ^m` lies in `I_τ` exactly when `a = 0`
  or `m ∉ τ^⊥`. `single_coeff_mem_orbitIdeal`: each monomial of an element of `I_τ` lies in `I_τ`.
-/

noncomputable section

namespace MinimalModel.Toric

open AddMonoidAlgebra

variable {n : ℕ}

/-- The lattice point `m` of `M` lies in `τ^⊥`: it pairs to zero with each vector of `τ`. -/
def IsPerp (τ : PointedCone ℝ (NR n)) (m : Fin n → ℤ) : Prop :=
  ∀ v ∈ τ, toNR m ⬝ᵥ v = 0

/-- The point `0` of `M` lies in `τ^⊥`. -/
theorem isPerp_zero (τ : PointedCone ℝ (NR n)) : IsPerp τ 0 := fun v _ => by
  rw [toNR_zero, zero_dotProduct]

/-- For `τ ≤ σ` and `m, m' ∈ S_σ`, the sum `m + m'` lies in `τ^⊥` exactly when both `m` and `m'` do:
the pairings with a vector of `τ` are `≥ 0`, so their sum vanishes only when both vanish. -/
theorem isPerp_add_iff {σ τ : PointedCone ℝ (NR n)} (hτ : τ ≤ σ) (a b : dualMonoid σ) :
    IsPerp τ ((a + b : dualMonoid σ) : Fin n → ℤ) ↔
      IsPerp τ (a : Fin n → ℤ) ∧ IsPerp τ (b : Fin n → ℤ) := by
  show IsPerp τ ((a : Fin n → ℤ) + b) ↔ _
  constructor
  · intro h
    have key : ∀ v ∈ τ, toNR (a : Fin n → ℤ) ⬝ᵥ v = 0 ∧ toNR (b : Fin n → ℤ) ⬝ᵥ v = 0 := by
      intro v hv
      have h1 := h v hv
      rw [toNR_add, add_dotProduct] at h1
      exact (add_eq_zero_iff_of_nonneg (mem_dualMonoid.mp a.2 v (hτ hv))
        (mem_dualMonoid.mp b.2 v (hτ hv))).mp h1
    exact ⟨fun v hv => (key v hv).1, fun v hv => (key v hv).2⟩
  · rintro ⟨h1, h2⟩ v hv
    rw [toNR_add, add_dotProduct, h1 v hv, h2 v hv, add_zero]

section CommSemiring

variable (k : Type*) [CommSemiring k] {σ τ : PointedCone ℝ (NR n)}

open scoped Classical in
/-- The monoid map `S_σ → k[S_σ]` that sends `m` to `χ^m` for `m ∈ τ^⊥` and to `0` otherwise. It is
multiplicative by `isPerp_add_iff`. -/
def orbitProjHom (hτ : τ ≤ σ) : Multiplicative (dualMonoid σ) →* AddMonoidAlgebra k (dualMonoid σ)
    where
  toFun m := if IsPerp τ (m.toAdd : Fin n → ℤ) then single m.toAdd 1 else 0
  map_one' := by
    have h : IsPerp τ ((Multiplicative.toAdd (1 : Multiplicative (dualMonoid σ)) : dualMonoid σ) :
        Fin n → ℤ) := isPerp_zero τ
    rw [if_pos h]
    rfl
  map_mul' a b := by
    have key := isPerp_add_iff hτ (Multiplicative.toAdd a) (Multiplicative.toAdd b)
    show (if IsPerp τ ((Multiplicative.toAdd a + Multiplicative.toAdd b : dualMonoid σ) :
        Fin n → ℤ) then single (Multiplicative.toAdd a + Multiplicative.toAdd b) (1 : k) else 0) = _
    by_cases ha : IsPerp τ ((Multiplicative.toAdd a : dualMonoid σ) : Fin n → ℤ) <;>
      by_cases hb : IsPerp τ ((Multiplicative.toAdd b : dualMonoid σ) : Fin n → ℤ)
    · rw [if_pos (key.mpr ⟨ha, hb⟩), if_pos ha, if_pos hb, single_mul_single, mul_one]
    · rw [if_neg (fun h => hb (key.mp h).2), if_neg hb, mul_zero]
    · rw [if_neg (fun h => ha (key.mp h).1), if_neg ha, zero_mul]
    · rw [if_neg (fun h => ha (key.mp h).1), if_neg ha, zero_mul]

/-- The `k`-algebra map `k[S_σ] → k[S_σ]` that keeps the monomials `χ^m` with `m ∈ τ^⊥` and kills the
others. -/
def orbitProj (hτ : τ ≤ σ) :
    AddMonoidAlgebra k (dualMonoid σ) →ₐ[k] AddMonoidAlgebra k (dualMonoid σ) :=
  AddMonoidAlgebra.lift k (AddMonoidAlgebra k (dualMonoid σ)) (dualMonoid σ) (orbitProjHom k hτ)

open scoped Classical in
theorem orbitProj_single (hτ : τ ≤ σ) (m : dualMonoid σ) (a : k) :
    orbitProj k hτ (single m a) = if IsPerp τ (m : Fin n → ℤ) then single m a else 0 := by
  rw [orbitProj, lift_single]
  show a • (if IsPerp τ (m : Fin n → ℤ) then single m (1 : k) else 0) = _
  split_ifs
  · rw [smul_single', mul_one]
  · rw [smul_zero]

open scoped Classical in
/-- The coefficients of `orbitProj k hτ x`: those of `x` at the points of `τ^⊥`, and `0` elsewhere. -/
theorem coeff_orbitProj (hτ : τ ≤ σ) (x : AddMonoidAlgebra k (dualMonoid σ)) (m : dualMonoid σ) :
    (orbitProj k hτ x).coeff m = if IsPerp τ (m : Fin n → ℤ) then x.coeff m else 0 := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, coeff_add, Finsupp.add_apply, hx, hy, coeff_add, Finsupp.add_apply]
    split_ifs <;> simp
  | single p r =>
    rw [orbitProj_single]
    by_cases hp : p = m
    · subst hp
      split_ifs <;> simp
    · split_ifs <;> simp [coeff_single, Finsupp.single_apply, hp]

end CommSemiring

section CommRing

variable (k : Type*) [CommRing k] {σ τ : PointedCone ℝ (NR n)}

/-- The orbit ideal `I_τ` of `k[S_σ]` for `τ ≤ σ`: the kernel of `orbitProj k hτ`, spanned by the
monomials `χ^m` with `m ∉ τ^⊥`. -/
def orbitIdeal (hτ : τ ≤ σ) : Ideal (AddMonoidAlgebra k (dualMonoid σ)) :=
  RingHom.ker (orbitProj k hτ)

/-- Over a domain `k`, the orbit ideal is prime: it is the kernel of a map to the domain
`k[S_σ]`. -/
instance isPrime_orbitIdeal [IsDomain k] (hτ : τ ≤ σ) : (orbitIdeal k hτ).IsPrime :=
  RingHom.ker_isPrime _

/-- An element of `k[S_σ]` lies in `I_τ` exactly when its coefficients at the points of `τ^⊥`
vanish. -/
theorem mem_orbitIdeal_iff (hτ : τ ≤ σ) (x : AddMonoidAlgebra k (dualMonoid σ)) :
    x ∈ orbitIdeal k hτ ↔ ∀ m : dualMonoid σ, IsPerp τ (m : Fin n → ℤ) → x.coeff m = 0 := by
  classical
  rw [orbitIdeal, RingHom.mem_ker, ← coeff_inj, coeff_zero, Finsupp.ext_iff]
  simp only [coeff_orbitProj, Finsupp.coe_zero, Pi.zero_apply, ite_eq_right_iff]

/-- The monomial `a χ^m` lies in `I_τ` exactly when `a = 0` or `m ∉ τ^⊥`. -/
theorem single_mem_orbitIdeal_iff (hτ : τ ≤ σ) (m : dualMonoid σ) (a : k) :
    single m a ∈ orbitIdeal k hτ ↔ a = 0 ∨ ¬IsPerp τ (m : Fin n → ℤ) := by
  classical
  rw [orbitIdeal, RingHom.mem_ker, orbitProj_single]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Each monomial of an element of `I_τ` lies in `I_τ`. -/
theorem single_coeff_mem_orbitIdeal (hτ : τ ≤ σ) {x : AddMonoidAlgebra k (dualMonoid σ)}
    (hx : x ∈ orbitIdeal k hτ) (m : dualMonoid σ) : single m (x.coeff m) ∈ orbitIdeal k hτ := by
  rw [single_mem_orbitIdeal_iff]
  by_cases h : IsPerp τ (m : Fin n → ℤ)
  · exact Or.inl ((mem_orbitIdeal_iff k hτ x).mp hx m h)
  · exact Or.inr h

end CommRing

end MinimalModel.Toric
