/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.NoetherNormalization

/-!
# The transcendence degree and the Krull dimension

Let `K` be a field over a field `k`, and let `A` be a `k`-algebra of finite type with a map `ρ : A → K` such that each element of `K` is a quotient `ρ a / ρ b`. This file shows that the transcendence degree of `K` over `k` is finite and that it is the Krull dimension of `A ⧸ ker ρ` (`Algebra.exists_trdeg_eq_and_ringKrullDim_eq`).

The proof has these steps.

* Going up and incomparability: let `S` be integral over `R`, with `R → S` injective. Then `R` and `S` have the same Krull dimension (`ringKrullDim_eq_of_isIntegral`).
* Noether normalization: `A ⧸ ker ρ` is integral over a polynomial ring `k[X₀, ..., Xₛ₋₁]` in it. The Krull dimension of this polynomial ring is `s`, so the Krull dimension of `A ⧸ ker ρ` is `s`.
* The images of `X₀, ..., Xₛ₋₁` in `K` are algebraically independent over `k`, and `K` is algebraic over them. So the transcendence degree of `K` is `s`.

A consequence: let `B` be a localization of a domain `A` of finite type over `k`, and let `K` be a fraction field of `B`. Then the Krull dimension of `A` is the transcendence degree of `K` over `k` (`Algebra.exists_trdeg_eq_and_ringKrullDim_eq_of_isLocalization`).

The file also gives a criterion for a field to be essentially of finite type (`Algebra.essFiniteType_of_forall_eq_div`), and it shows that the Krull dimension of `R ⧸ P` is the coheight of the prime `P` in the prime spectrum of `R` (`ringKrullDim_quotient_eq_coheight`).

These are general facts that are not in Mathlib. They can go upstream.
-/

open Order Cardinal

/-- Going up: let `S` be integral over `R`, with `R → S` injective. Then the Krull dimension of `R` is at most the Krull dimension of `S`. Each chain of primes of `R` lifts to a chain of primes of `S` of the same length. -/
theorem ringKrullDim_base_le_of_isIntegral (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] [FaithfulSMul R S] : ringKrullDim R ≤ ringKrullDim S := by
  refine iSup_le fun l => ?_
  obtain ⟨⟨Q, hQ, hQo⟩⟩ := Ideal.nonempty_primesOver (S := S) l.head.asIdeal
  obtain ⟨L, hL, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
  rw [← hL]
  exact LTSeries.length_le_krullDim L

/-- Incomparability: let `S` be integral over `R`. Then the Krull dimension of `S` is at most the Krull dimension of `R`. Two primes `P < Q` of `S` have distinct images in `R`. -/
theorem ringKrullDim_le_base_of_isIntegral (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] : ringKrullDim S ≤ ringKrullDim R :=
  krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) fun _ _ h =>
    Ideal.IsIntegral.under_lt_under (R := R) h

/-- Let `S` be integral over `R`, with `R → S` injective. Then `R` and `S` have the same Krull dimension. -/
theorem ringKrullDim_eq_of_isIntegral (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] [FaithfulSMul R S] : ringKrullDim R = ringKrullDim S :=
  le_antisymm (ringKrullDim_base_le_of_isIntegral R S) (ringKrullDim_le_base_of_isIntegral R S)

/-- The Krull dimension of `R ⧸ P` is the coheight of the prime `P` in the prime spectrum of `R`. -/
theorem ringKrullDim_quotient_eq_coheight {R : Type*} [CommRing R] (P : PrimeSpectrum R) :
    ringKrullDim (R ⧸ P.asIdeal) = coheight P := by
  rw [ringKrullDim_quotient, coheight_eq_krullDim_Ici]
  congr

namespace Algebra

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Let `K` be a field over `k`, and let `ρ : A → K` be a map of `k`-algebras from a `k`-algebra of finite type. Suppose that each element of `K` is a quotient `ρ a / ρ b`. Then the transcendence degree of `K` over `k` is finite, and it is the Krull dimension of `A ⧸ ker ρ`. -/
theorem exists_trdeg_eq_and_ringKrullDim_eq {A : Type*} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (ρ : A →ₐ[k] K) (hsurj : ∀ z : K, ∃ a b, ρ b ≠ 0 ∧ z * ρ b = ρ a) :
    ∃ s : ℕ, Algebra.trdeg k K = s ∧ ringKrullDim (A ⧸ RingHom.ker ρ) = s := by
  classical
  let B := A ⧸ RingHom.ker ρ
  have : Algebra.FiniteType k B := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ k (RingHom.ker ρ)) (Ideal.Quotient.mkₐ_surjective k _)
  let ρ' : B →ₐ[k] K := Ideal.kerLiftAlg ρ
  have hρ' : Function.Injective ρ' := Ideal.kerLiftAlg_injective ρ
  have : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top ρ)
  obtain ⟨s, g, hg, hgi⟩ := exists_integral_inj_algHom_of_fg k B
  refine ⟨s, le_antisymm ?_ ?_, ?_⟩
  · let x : Fin s → K := fun i => ρ' (g (MvPolynomial.X i))
    let T := Algebra.adjoin k (Set.range x)
    let φ : MvPolynomial (Fin s) k →ₐ[k] T :=
      MvPolynomial.aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    have hφ : T.val.comp φ = ρ'.comp g := MvPolynomial.algHom_ext fun i => by
      simp [φ, x]
    have hint : ∀ a : B, IsIntegral T (ρ' a) := by
      intro a
      obtain ⟨p, hpm, hp⟩ := hgi a
      refine ⟨p.map φ.toRingHom, hpm.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have h1 : (algebraMap T K).comp φ.toRingHom = ρ'.toRingHom.comp g.toRingHom :=
        congrArg AlgHom.toRingHom hφ
      rw [h1]
      have h2 := Polynomial.hom_eval₂ p g.toRingHom ρ'.toRingHom a
      rw [hp, map_zero] at h2
      exact h2.symm
    have : Algebra.IsAlgebraic T K := by
      refine ⟨fun z => ?_⟩
      obtain ⟨a, b, hb, hz⟩ := hsurj z
      have ha' : ρ a = ρ' (Ideal.Quotient.mk _ a) := (Ideal.kerLiftAlg_mk ρ a).symm
      have hb' : ρ b = ρ' (Ideal.Quotient.mk _ b) := (Ideal.kerLiftAlg_mk ρ b).symm
      refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hb)
        (by rw [hb']; exact (hint _).isAlgebraic) ?_
      rw [mul_comm, hz, ha']
      exact (hint _).isAlgebraic
    refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range x)).trans ?_
    have h := mk_range_le_lift (f := x)
    rw [mk_fin, lift_natCast] at h
    exact lift_le_nat_iff.mp h
  · let x : Fin s → K := fun i => ρ' (g (MvPolynomial.X i))
    have hx : AlgebraicIndependent k x := by
      rw [algebraicIndependent_iff_injective_aeval]
      have h : MvPolynomial.aeval x = ρ'.comp g := MvPolynomial.algHom_ext fun i => by
        simp [x]
      rw [h, AlgHom.coe_comp]
      exact hρ'.comp hg
    have h := hx.lift_cardinalMk_le_trdeg
    rw [mk_fin, lift_natCast] at h
    exact nat_le_lift_iff.mp h
  · let : Algebra (MvPolynomial (Fin s) k) B := g.toRingHom.toAlgebra
    have : Algebra.IsIntegral (MvPolynomial (Fin s) k) B := ⟨fun a => hgi a⟩
    have : FaithfulSMul (MvPolynomial (Fin s) k) B :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
    rw [← ringKrullDim_eq_of_isIntegral (MvPolynomial (Fin s) k) B,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Let `K` be a field over `k`, and let `ρ : k[X_σ] → K` be a map of `k`-algebras from a polynomial ring in finitely many variables. Suppose that each element of `K` is a quotient `ρ a / ρ b`. Then `K` is essentially of finite type over `k`. -/
theorem essFiniteType_of_forall_eq_div {σ : Type*} [Finite σ] (ρ : MvPolynomial σ k →ₐ[k] K)
    (hsurj : ∀ z : K, ∃ a b, ρ b ≠ 0 ∧ z * ρ b = ρ a) : Algebra.EssFiniteType k K := by
  classical
  have := Fintype.ofFinite σ
  let x : σ → K := fun i => ρ (MvPolynomial.X i)
  have hρ : ∀ p, ρ p ∈ Algebra.adjoin k (Set.range x) := fun p => by
    rw [Algebra.adjoin_range_eq_range_aeval, MvPolynomial.aeval_unique ρ]
    exact ⟨p, rfl⟩
  rw [Algebra.essFiniteType_iff]
  refine ⟨Finset.univ.image x, fun z => ?_⟩
  obtain ⟨a, b, hb, hz⟩ := hsurj z
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact ⟨ρ b, hρ b, hb.isUnit, hz ▸ hρ a⟩


open scoped nonZeroDivisors in
/-- Let `A` be a domain of finite type over `k`, let `B` be a localization of `A` at a submonoid of nonzero divisors, let `K` be a fraction field of `B`, and let `ρ : A → K` be the composite map. Then the transcendence degree of `K` over `k` is finite, and it is the Krull dimension of `A`. -/
theorem exists_trdeg_eq_and_ringKrullDim_eq_of_isLocalization {A B : Type*} [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [CommRing B] [IsDomain B] [Algebra A B]
    (M : Submonoid A) (hM : M ≤ A⁰) [IsLocalization M B] [Algebra B K] [IsFractionRing B K]
    (ρ : A →ₐ[k] K) (hρ : ∀ a, ρ a = algebraMap B K (algebraMap A B a)) :
    ∃ s : ℕ, Algebra.trdeg k K = s ∧ ringKrullDim A = s := by
  have hB : Function.Injective (algebraMap A B) := IsLocalization.injective B hM
  have hK : Function.Injective (algebraMap B K) := IsFractionRing.injective B K
  have hK0 : ∀ b : B, b ≠ 0 → algebraMap B K b ≠ 0 := fun b hb h =>
    hb (hK (by rw [h, map_zero]))
  have hM0 : ∀ t : M, algebraMap A B t ≠ 0 := fun t h =>
    nonZeroDivisors.ne_zero (hM t.2) (hB (by rw [h, map_zero]))
  have hsurj : ∀ z : K, ∃ a b, ρ b ≠ 0 ∧ z * ρ b = ρ a := by
    intro z
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective B z
    obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.surj M x
    obtain ⟨⟨b, t⟩, hyt⟩ := IsLocalization.surj M y
    dsimp only at hx hyt
    have hy0 := hK0 y (nonZeroDivisors.ne_zero hy)
    refine ⟨a * t, b * s, ?_, ?_⟩
    · rw [hρ, map_mul (algebraMap A B), ← hyt]
      exact hK0 _ (mul_ne_zero (mul_ne_zero (nonZeroDivisors.ne_zero hy) (hM0 t)) (hM0 s))
    · rw [hρ, hρ, map_mul (algebraMap A B) b, map_mul (algebraMap A B) a, ← hx, ← hyt]
      simp only [map_mul]
      rw [div_mul_eq_mul_div, div_eq_iff hy0]
      ring
  obtain ⟨s, hs, hd⟩ := exists_trdeg_eq_and_ringKrullDim_eq ρ hsurj
  refine ⟨s, hs, ?_⟩
  have hker : RingHom.ker ρ = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp fun a b h => hB (hK (by rw [← hρ, ← hρ, h]))
  rw [← hd]
  exact (ringKrullDim_eq_of_ringEquiv
    ((Ideal.quotEquivOfEq hker).trans (RingEquiv.quotientBot A))).symm

end Algebra
