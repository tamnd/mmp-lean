/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.MonoidAlgebraNormal

/-!
# Monoid algebras as localizations at a monomial

Let `e : N → G` be an injective map of additive monoids, and let `m₀` be an element of `N` whose image is invertible in `G`. Let each `g` of `G` become an element of `N` after adding a multiple of `e m₀`. Then `k[G]` is the localization of `k[N]` at the monomial `χ^m₀` (`AddMonoidAlgebra.isLocalization_away_of_mapDomain`).

* `IsFractionRing.of_isLocalization_of_le`: a fraction field of a localization of a domain `R` at nonzero divisors is a fraction field of `R`.
* `AddMonoidAlgebra.isIntegrallyClosed_pi_prod_pi`: the ring `k[ℕ^ι × ℤ^κ]` of Laurent polynomials in the variables of `κ` is integrally closed. It is the localization of the polynomial ring `k[ℕ^ι × ℕ^κ]` at the product of the variables of `κ`.

These are general facts that are not in Mathlib. They can go upstream.
-/

universe u v w

noncomputable section

open scoped nonZeroDivisors

/-- Let `S` be a localization of a domain `R` at a submonoid of nonzero divisors. Then a fraction field of `S` is a fraction field of `R`. -/
theorem IsFractionRing.of_isLocalization_of_le {R S T : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] (M : Submonoid R) (hM : M ≤ R⁰) [IsLocalization M S]
    [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [IsFractionRing S T] :
    IsFractionRing R T := by
  have h := IsLocalization.localization_localization_isLocalization_of_has_all_units M S⁰ T
    fun x hx => hx.mem_nonZeroDivisors
  have hc : S⁰.comap (algebraMap R S) = R⁰ := by
    ext x
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, mem_nonZeroDivisors_iff_ne_zero]
    exact (IsLocalization.injective S hM).ne_iff' (map_zero _)
  rwa [hc] at h

namespace AddMonoidAlgebra

section Away

variable {k : Type u} [CommSemiring k] {N : Type v} {G : Type w} [AddCommMonoid N]
  [AddCommMonoid G]

/-- Let `e : N → G` be injective, and let `e m₀` be invertible in `G`. Let each `g` of `G` become an element of the range of `e` after adding a multiple of `e m₀`. Then `k[G]` is the localization of `k[N]` at the monomial `χ^m₀`. -/
theorem isLocalization_away_of_mapDomain [Algebra k[N] k[G]] (e : N →+ G)
    (he : Function.Injective e) (halg : algebraMap k[N] k[G] = mapDomainRingHom k e) (m₀ : N)
    (hm₀ : IsAddUnit (e m₀)) (h : ∀ g, ∃ (j : ℕ) (x : N), e x = g + j • e m₀) :
    IsLocalization.Away (single m₀ (1 : k)) k[G] := by
  have hmap : ∀ (x : N) (c : k), algebraMap k[N] k[G] (single x c) = single (e x) c := by
    intro x c
    rw [halg, mapDomainRingHom_apply, mapDomain_single]
  refine IsLocalization.Away.mk _ ?_ (fun s => ?_) fun a b hab => ⟨0, ?_⟩
  · obtain ⟨u, hu⟩ := hm₀
    have h1 : algebraMap k[N] k[G] (single m₀ 1) * single (↑(-u) : G) 1 = 1 := by
      rw [hmap, single_mul_single, ← hu, AddUnits.add_neg, mul_one, one_def]
    exact ⟨⟨_, _, h1, by rw [mul_comm, h1]⟩, rfl⟩
  · induction s using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, 0, by rw [zero_mul, map_zero]⟩
    | add x y hx hy =>
      obtain ⟨a, x', hx⟩ := hx
      obtain ⟨b, y', hy⟩ := hy
      refine ⟨a + b, x' * single m₀ 1 ^ b + y' * single m₀ 1 ^ a, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hx, ← hy, pow_add]
      ring
    | single g c =>
      obtain ⟨j, x, hx⟩ := h g
      refine ⟨j, single x c, ?_⟩
      rw [hmap, hmap, single_pow, one_pow, single_mul_single, mul_one, hx]
  · have hinj : Function.Injective (algebraMap k[N] k[G]) := by
      rw [halg]
      exact mapDomain_injective he
    rw [pow_zero, one_mul, one_mul]
    exact hinj hab

end Away

/-- The map `ℕ^ι × ℕ^κ → ℕ^ι × ℤ^κ`. -/
def natCastPiProd (ι κ : Type*) : (ι → ℕ) × (κ → ℕ) →+ (ι → ℕ) × (κ → ℤ) :=
  (AddMonoidHom.id _).prodMap (AddMonoidHom.compLeft (Nat.castAddMonoidHom ℤ) κ)

theorem natCastPiProd_injective (ι κ : Type*) : Function.Injective (natCastPiProd ι κ) := by
  intro a b hab
  have hab' : (a.1, fun i => (a.2 i : ℤ)) = (b.1, fun i => (b.2 i : ℤ)) := hab
  obtain ⟨h1, h2⟩ := Prod.mk.inj hab'
  exact Prod.ext h1 (funext fun i => Nat.cast_injective (congrFun h2 i))

/-- The ring `k[ℕ^ι × ℤ^κ]` is the localization of `k[ℕ^ι × ℕ^κ]` at the product of the variables of `κ`. -/
theorem isLocalization_away_natCastPiProd {k : Type u} [CommSemiring k] (ι κ : Type*) [Finite κ]
    [Algebra k[(ι → ℕ) × (κ → ℕ)] k[(ι → ℕ) × (κ → ℤ)]]
    (halg : algebraMap k[(ι → ℕ) × (κ → ℕ)] k[(ι → ℕ) × (κ → ℤ)] =
      mapDomainRingHom k (natCastPiProd ι κ)) :
    IsLocalization.Away (single ((0 : ι → ℕ), fun _ : κ => (1 : ℕ)) (1 : k))
      k[(ι → ℕ) × (κ → ℤ)] := by
  cases nonempty_fintype κ
  have hm₀ : IsAddUnit (natCastPiProd ι κ (0, fun _ => 1)) := by
    refine ⟨⟨natCastPiProd ι κ (0, fun _ => 1), (0, fun _ => -1), ?_, ?_⟩, rfl⟩ <;>
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      simp [natCastPiProd]
  refine isLocalization_away_of_mapDomain _ (natCastPiProd_injective ι κ) halg _ hm₀ fun g => ?_
  obtain ⟨b, m⟩ := g
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ i, -m i ≤ (J : ℤ) := by
    refine ⟨∑ i, (m i).natAbs, fun i => (neg_le_abs (m i)).trans ?_⟩
    rw [← Int.natCast_natAbs]
    exact_mod_cast Finset.single_le_sum (f := fun j => (m j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨J, (b, fun i => (m i + J).toNat), Prod.ext ?_ (funext fun i => ?_)⟩
  · simp [natCastPiProd]
  · have := hJ i
    simp [natCastPiProd]
    omega

variable (k : Type u) [Field k]

/-- The polynomial ring `k[ℕ^ι × ℕ^κ]` is integrally closed. -/
theorem isIntegrallyClosed_pi_prod_pi_nat (ι κ : Type*) [Finite ι] [Finite κ] :
    IsIntegrallyClosed k[(ι → ℕ) × (κ → ℕ)] := by
  have : IsIntegrallyClosed k[ι ⊕ κ →₀ ℕ] :=
    inferInstanceAs (IsIntegrallyClosed (MvPolynomial (ι ⊕ κ) k))
  exact IsIntegrallyClosed.of_equiv (mapDomainRingEquiv k
    (Finsupp.sumFinsuppAddEquivProdFinsupp.trans
      (AddEquiv.prodCongr (Finsupp.linearEquivFunOnFinite ℕ ℕ ι).toAddEquiv
        (Finsupp.linearEquivFunOnFinite ℕ ℕ κ).toAddEquiv)))

/-- The ring `k[ℕ^ι × ℤ^κ]` of Laurent polynomials in the variables of `κ` is integrally closed. -/
theorem isIntegrallyClosed_pi_prod_pi (ι κ : Type*) [Finite ι] [Finite κ] :
    IsIntegrallyClosed k[(ι → ℕ) × (κ → ℤ)] := by
  have h0 := isIntegrallyClosed_pi_prod_pi_nat k ι κ
  let _ : Algebra k[(ι → ℕ) × (κ → ℕ)] k[(ι → ℕ) × (κ → ℤ)] :=
    (mapDomainRingHom k (natCastPiProd ι κ)).toAlgebra
  have hrfl : algebraMap k[(ι → ℕ) × (κ → ℕ)] k[(ι → ℕ) × (κ → ℤ)] =
      mapDomainRingHom k (natCastPiProd ι κ) := rfl
  have h1 : IsLocalization.Away (single ((0 : ι → ℕ), fun _ : κ => (1 : ℕ)) (1 : k))
      k[(ι → ℕ) × (κ → ℤ)] := isLocalization_away_natCastPiProd ι κ hrfl
  have h2 : single ((0 : ι → ℕ), fun _ : κ => (1 : ℕ)) (1 : k) ≠ 0 :=
    single_ne_zero.mpr one_ne_zero
  have h3 := powers_le_nonZeroDivisors_of_noZeroDivisors h2
  have hd : IsDomain k[(ι → ℕ) × (κ → ℕ)] := inferInstance
  exact isIntegrallyClosed_of_isLocalization (R := k[(ι → ℕ) × (κ → ℕ)])
    (S := k[(ι → ℕ) × (κ → ℤ)]) _ h3

end AddMonoidAlgebra
