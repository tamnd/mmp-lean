/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Normal monoid algebras

This file shows that the monoid algebra `k[N]` is integrally closed when `N` is the monoid of the vectors `g` in `ℕ^σ` with `φ g = ψ g`, for two additive maps `φ, ψ : ℕ^σ → ℕ` (`AddMonoidAlgebra.isIntegrallyClosed_of_eqLocus`). The cone of the projective quadric cone at its vertex is such a monoid, with `φ g = g₀ + g₂` and `ψ g = g₁ + g₃`.

* Let `i : R → P` be an injective map of domains, with `P` integrally closed. Let each `y` in `P` with `i q * y = i p` for `q ≠ 0` be in the range of `i`. Then `R` is integrally closed (`isIntegrallyClosed_of_injective`). The proof sends an integral element `p / q` of the fraction field of `R` to the fraction field of `P`.
* The polynomial ring `k[ℕ^σ]` is integrally closed. Let `q * y = p`, where `p` and `q ≠ 0` have their monomials in `N`. The two maps `g ↦ (φ g, g)` and `g ↦ (ψ g, g)` to `ℕ × ℕ^σ` agree on `N`. So their images `σ₁ y` and `σ₂ y` agree, and each monomial of `y` is in `N`.
* The same proof works for any monoid `G` with `k[G]` an integrally closed domain in place of `ℕ^σ`, and any monoid `H` with `k[H × G]` without zero divisors in place of `ℕ` (`AddMonoidAlgebra.isIntegrallyClosed_of_eqLocus_of_isIntegrallyClosed`). The dual monoid of a rational polyhedral cone is such a monoid, with `G = ℕ^S × ℤⁿ` and `H = ℤ^S`.

These are general facts that are not in Mathlib. They can go upstream.
-/

universe u v w

noncomputable section

/-- Let `i : R → P` be an injective map of domains, with `P` integrally closed. Let each `y` with `i q * y = i p` for `q ≠ 0` be in the range of `i`. Then `R` is integrally closed. -/
theorem isIntegrallyClosed_of_injective {R : Type u} {P : Type v} [CommRing R] [IsDomain R]
    [CommRing P] [IsDomain P] [IsIntegrallyClosed P] (i : R →+* P) (hi : Function.Injective i)
    (h : ∀ p q : R, ∀ y : P, q ≠ 0 → i q * y = i p → y ∈ i.range) : IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro x hx
  have hg : Function.Injective ((algebraMap P (FractionRing P)).comp i) :=
    (IsFractionRing.injective P (FractionRing P)).comp hi
  let j : FractionRing R →+* FractionRing P := IsFractionRing.lift hg
  have hj : ∀ r : R, j (algebraMap R _ r) = algebraMap P (FractionRing P) (i r) := fun r =>
    IsFractionRing.lift_algebraMap hg r
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hint : IsIntegral P (j (algebraMap R _ p / algebraMap R _ q)) :=
    IsIntegral.map_of_comp_eq i j (RingHom.ext fun r => (hj r).symm) hx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hqR : algebraMap R (FractionRing R) q ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
  have hqy : i q * y = i p := by
    apply IsFractionRing.injective P (FractionRing P)
    rw [map_mul, hy, ← hj, ← hj, ← map_mul, mul_div_cancel₀ _ hqR]
  obtain ⟨r, rfl⟩ := h p q y hq0 hqy
  refine ⟨r, j.injective ?_⟩
  rw [hj, hy]

namespace AddMonoidAlgebra

variable {k : Type u} [Field k] {σ : Type v} {N : Type w} [AddCommMonoid N]
variable {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]

/-- The map `g ↦ (φ g, g)`. -/
def graphHom (φ : G →+ H) : G →+ H × G :=
  φ.prod (AddMonoidHom.id _)

theorem graphHom_injective (φ : G →+ H) : Function.Injective (graphHom φ) :=
  fun _ _ h => congrArg Prod.snd h

/-- Let `y` have the same image under the maps `g ↦ (φ g, g)` and `g ↦ (ψ g, g)`. Then each monomial `g` of `y` has `φ g = ψ g`. -/
theorem eq_of_mapDomain_graphHom_eq {φ ψ : G →+ H} {y : k[G]}
    (h : mapDomain (graphHom φ) y = mapDomain (graphHom ψ) y) {g : G}
    (hg : g ∈ y.coeff.support) : φ g = ψ g := by
  by_contra hne
  have h1 : (mapDomain (graphHom φ) y).coeff (graphHom φ g) = y.coeff g :=
    Finsupp.mapDomain_apply_of_injective (graphHom_injective φ) _ _
  have h2 : (mapDomain (graphHom ψ) y).coeff (graphHom φ g) = 0 := by
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨g', hg'⟩
    have hgg : g' = g := congrArg Prod.snd hg'
    subst hgg
    exact hne (congrArg Prod.fst hg').symm
  rw [h, h2] at h1
  exact Finsupp.mem_support_iff.mp hg h1.symm

variable (k) in
/-- Let `ι : N → ℕ^σ` be injective, with range the vectors `g` with `φ g = ψ g`. Then the monoid algebra `k[N]` is a domain. -/
theorem isDomain_of_injective (ι : N →+ (σ →₀ ℕ)) (hι : Function.Injective ι) : IsDomain k[N] :=
  Function.Injective.isDomain (mapDomainRingHom k ι) (mapDomain_injective hι)

/-- Let `k[G]` be an integrally closed domain, and let `k[H × G]` have no zero divisors. Let `ι : N → G` be injective, with range the elements `g` with `φ g = ψ g`, for two additive maps `φ, ψ : G → H`. Then the monoid algebra `k[N]` is integrally closed. -/
theorem isIntegrallyClosed_of_eqLocus_of_isIntegrallyClosed [IsDomain k[G]]
    [IsIntegrallyClosed k[G]] [NoZeroDivisors k[H × G]] (ι : N →+ G) (hι : Function.Injective ι)
    (φ ψ : G →+ H) (hN : ∀ n, φ (ι n) = ψ (ι n)) (hN' : ∀ g, φ g = ψ g → g ∈ Set.range ι) :
    IsIntegrallyClosed k[N] := by
  have : IsDomain k[N] :=
    Function.Injective.isDomain (mapDomainRingHom k ι) (mapDomain_injective hι)
  let i : k[N] →+* k[G] := mapDomainRingHom k ι
  have hi : Function.Injective i := mapDomain_injective hι
  let s₁ : k[G] →+* k[H × G] := mapDomainRingHom k (graphHom φ)
  let s₂ : k[G] →+* k[H × G] := mapDomainRingHom k (graphHom ψ)
  have hs₁ : Function.Injective s₁ := mapDomain_injective (graphHom_injective φ)
  have hcomp : ∀ x : k[N], s₁ (i x) = s₂ (i x) := by
    intro x
    have he : (graphHom φ).comp ι = (graphHom ψ).comp ι := by
      ext n
      · exact hN n
      · rfl
    change (mapDomainRingHom k (graphHom φ)).comp (mapDomainRingHom k ι) x =
      (mapDomainRingHom k (graphHom ψ)).comp (mapDomainRingHom k ι) x
    rw [← mapDomainRingHom_comp, ← mapDomainRingHom_comp, he]
  refine isIntegrallyClosed_of_injective i hi fun p q y hq hqy => ?_
  have hq' : s₁ (i q) ≠ 0 := fun h0 => hq (hi (hs₁ (h0.trans (map_zero _).symm)))
  have hy : s₁ y = s₂ y := by
    refine mul_left_cancel₀ hq' ?_
    rw [← map_mul, hqy, hcomp, ← hqy, map_mul, ← hcomp]
  have hsupp : ↑y.coeff.support ⊆ Set.range ι := fun g hg =>
    hN' g (eq_of_mapDomain_graphHom_eq hy hg)
  exact ⟨comapDomain ι hι y, mapDomain_comapDomain hsupp hι⟩

/-- Let `ι : N → ℕ^σ` be injective, with range the vectors `g` with `φ g = ψ g`. Then the monoid algebra `k[N]` is integrally closed. -/
theorem isIntegrallyClosed_of_eqLocus (ι : N →+ (σ →₀ ℕ)) (hι : Function.Injective ι)
    (φ ψ : (σ →₀ ℕ) →+ ℕ) (hN : ∀ n, φ (ι n) = ψ (ι n))
    (hN' : ∀ g, φ g = ψ g → g ∈ Set.range ι) : IsIntegrallyClosed k[N] :=
  have : IsDomain k[σ →₀ ℕ] := inferInstanceAs (IsDomain (MvPolynomial σ k))
  have : IsIntegrallyClosed k[σ →₀ ℕ] := inferInstanceAs (IsIntegrallyClosed (MvPolynomial σ k))
  isIntegrallyClosed_of_eqLocus_of_isIntegrallyClosed ι hι φ ψ hN hN'

end AddMonoidAlgebra
