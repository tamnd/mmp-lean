/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import MinimalModel.ForMathlib.HeightOnePrincipal
import MinimalModel.ForMathlib.TrdegKrullDim

/-!
# Height plus coheight is the dimension

Let `A` be a domain of finite type over a field `k`, and let `P` be a prime ideal of `A`. This file shows that the height of `P` plus the Krull dimension of `A ⧸ P` is the Krull dimension of `A` (`Ideal.height_add_ringKrullDim_quotient_of_finiteType`). In the prime spectrum of `A` this reads `height p + coheight p = dim A` (`PrimeSpectrum.height_add_coheight_of_finiteType`).

The proof has these steps.

* For any ring, the height of `P` plus the Krull dimension of `A ⧸ P` is at most the Krull dimension of `A` (`Ideal.height_add_ringKrullDim_quotient_le`, in `HeightOnePrincipal.lean`).
* Let `f` be a prime element of the polynomial ring `k[X_σ]` in finitely many variables. Then the Krull dimension of `k[X_σ] ⧸ (f)` is `#σ - 1` (`MvPolynomial.ringKrullDim_quotient_span_singleton_add_one`). Let `X i` be a variable that occurs in `f`. The other variables stay algebraically independent in `k[X_σ] ⧸ (f)`, since `f` divides no polynomial in them except `0`. So the transcendence degree of the fraction field is at least `#σ - 1`, and it is the Krull dimension of `k[X_σ] ⧸ (f)`.
* Let `Q` be a prime of `A` of height one. Then the Krull dimension of `A ⧸ Q` is the Krull dimension of `A` minus one (`ringKrullDim_quotient_add_one_of_height_eq_one`). Noether normalization makes `A` integral over a polynomial ring `R = k[X₀, ..., Xₛ₋₁]`. Since `R` is integrally closed, going down holds for `R → A`, so the prime `q = Q ∩ R` has height one. Since `R` is a unique factorization domain, `q = (f)` for a prime element `f`. Then `A ⧸ Q` is integral over `R ⧸ (f)`, so the two rings have the same Krull dimension `s - 1`.
* The main result is by induction on the Krull dimension of `A`. If `P ≠ 0`, then `P` contains a prime `Q` of height one, by Krull's principal ideal theorem. The image of `P` in `A ⧸ Q` has height at most the height of `P` minus one, and `(A ⧸ Q) ⧸ (P ⧸ Q) = A ⧸ P`.

These are general facts that are not in Mathlib. They can go upstream.
-/

universe u

open Order Cardinal

/-- Let `f : α → β` be strictly monotone, and let `b` be below each value of `f`. Then the height of `f a` is at least the height of `a` plus one. -/
theorem Order.height_add_one_le_height_apply_of_strictMono {α β : Type*} [Preorder α]
    [Preorder β] (f : α → β) (hf : StrictMono f) {b : β} (hb : ∀ a, b < f a) (a : α) :
    height a + 1 ≤ height (f a) := by
  let g : WithBot α → β := fun x => WithBot.recBotCoe b f x
  have hg : StrictMono g := by
    intro x y hxy
    induction x using WithBot.recBotCoe with
    | bot =>
      induction y using WithBot.recBotCoe with
      | bot => exact absurd hxy (lt_irrefl _)
      | coe y => exact hb y
    | coe x =>
      induction y using WithBot.recBotCoe with
      | bot => exact absurd hxy (not_lt_bot)
      | coe y => exact hf (WithBot.coe_lt_coe.mp hxy)
  have h := height_le_height_apply_of_strictMono g hg (a : WithBot α)
  rwa [height_coe_withBot] at h

namespace MvPolynomial

/-- Let `X i` occur in `f`, and let `f` divide `g`, where `X i` does not occur in `g`. Then `g = 0`. -/
theorem eq_zero_of_dvd_of_mem_vars {σ R : Type*} [CommRing R] [IsDomain R]
    {f g : MvPolynomial σ R} {i : σ} (hi : i ∈ f.vars) (hg : i ∉ g.vars) (h : f ∣ g) : g = 0 := by
  classical
  by_contra hg0
  obtain ⟨h', rfl⟩ := h
  apply hg
  rw [mem_vars_iff_degreeOf_ne_zero] at hi ⊢
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hg0) (right_ne_zero_of_mul hg0)]
  omega

/-- Let `f` be a prime element of the polynomial ring `k[X_σ]` in finitely many variables over a field. Then the Krull dimension of `k[X_σ] ⧸ (f)` plus one is the number of variables. -/
theorem ringKrullDim_quotient_span_singleton_add_one {σ k : Type*} [Fintype σ] [Field k]
    {f : MvPolynomial σ k} (hf : Prime f) :
    ringKrullDim (MvPolynomial σ k ⧸ Ideal.span {f}) + 1 = Fintype.card σ := by
  classical
  have : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  apply le_antisymm
  · have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero hf.ne_zero)
    rwa [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card] at h
  obtain ⟨i, hi⟩ : f.vars.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hv
    rw [vars_eq_empty_iff_eq_C] at hv
    by_cases hc : f.coeff 0 = 0
    · exact hf.ne_zero (by rw [hv, hc, map_zero])
    · exact hf.not_isUnit (hv ▸ (IsUnit.mk0 _ hc).map C)
  let B := MvPolynomial σ k ⧸ Ideal.span {f}
  let K := FractionRing B
  let ρ : B →ₐ[k] K := IsScalarTower.toAlgHom k B K
  have hρ : Function.Injective ρ := IsFractionRing.injective B K
  have hsurj : ∀ z : K, ∃ a b, ρ b ≠ 0 ∧ z * ρ b = ρ a := by
    intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    have hb' : ρ b ≠ 0 := (map_ne_zero_iff _ hρ).mpr (nonZeroDivisors.ne_zero hb)
    exact ⟨a, b, hb', div_mul_cancel₀ _ hb'⟩
  obtain ⟨s, hs, hd⟩ := Algebra.exists_trdeg_eq_and_ringKrullDim_eq ρ hsurj
  have hker : RingHom.ker ρ = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp hρ
  have hdim : ringKrullDim B = s := by
    rw [← hd]
    exact ringKrullDim_eq_of_ringEquiv
      ((Ideal.quotEquivOfEq hker).trans (RingEquiv.quotientBot B)).symm
  let x : {j // j ≠ i} → K := fun j => ρ (Ideal.Quotient.mk _ (X j.1))
  have hx : AlgebraicIndependent k x := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    have h : aeval x = (ρ.comp (Ideal.Quotient.mkₐ k _)).comp (rename Subtype.val) :=
      algHom_ext fun j => by simp [x]; rfl
    intro p hp
    rw [h, AlgHom.comp_apply, AlgHom.comp_apply] at hp
    have h1 : Ideal.Quotient.mkₐ k (Ideal.span {f}) (rename Subtype.val p) = 0 :=
      hρ (by rw [hp, map_zero])
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at h1
    have hi' : i ∉ (rename Subtype.val p).vars := by
      intro hmem
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (vars_rename Subtype.val p hmem)
      exact j.2 hj
    have h2 := eq_zero_of_dvd_of_mem_vars hi hi' h1
    exact rename_injective _ Subtype.val_injective (by rw [h2, map_zero])
  have h := hx.lift_cardinalMk_le_trdeg
  rw [mk_fintype, hs, lift_natCast, lift_natCast, Nat.cast_le, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq] at h
  change _ ≤ ringKrullDim B + 1
  rw [hdim]
  exact_mod_cast (by omega : Fintype.card σ ≤ s + 1)

end MvPolynomial

namespace Algebra

variable (k : Type*) [Field k]

/-- A nonzero algebra of finite type over a field has finite Krull dimension. -/
theorem exists_ringKrullDim_eq_natCast (A : Type*) [CommRing A] [Nontrivial A] [Algebra k A]
    [Algebra.FiniteType k A] : ∃ n : ℕ, ringKrullDim A = n := by
  obtain ⟨s, g, hg, hgi⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨fun a => hgi a⟩
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  refine ⟨s, ?_⟩
  rw [← ringKrullDim_eq_of_isIntegral (MvPolynomial (Fin s) k) A,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]

end Algebra

variable {k : Type*} [Field k]

/-- Let `A` be a domain of finite type over a field, and let `Q` be a prime of `A` of height one. Then the Krull dimension of `A ⧸ Q` plus one is the Krull dimension of `A`. -/
theorem ringKrullDim_quotient_add_one_of_height_eq_one {A : Type*} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (Q : Ideal A) [Q.IsPrime] (hQ : Q.height = 1) :
    ringKrullDim (A ⧸ Q) + 1 = ringKrullDim A := by
  obtain ⟨s, g, hg, hgi⟩ := exists_integral_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin s) k
  let : Algebra R A := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral R A := ⟨fun a => hgi a⟩
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsIntegrallyClosed R := inferInstance
  have hdim : ringKrullDim A = s := by
    rw [← ringKrullDim_eq_of_isIntegral R A,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
  let q := Q.under R
  have hq0 : q ≠ ⊥ := Ideal.under_ne_bot R (Ideal.ne_bot_of_height_eq_one hQ)
  have hq1 : q.height = 1 := by
    apply le_antisymm
    · rw [← hQ, Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown q Q]
      exact le_self_add
    · rwa [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
  have : q.IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hq1
  have hf : Prime (Submodule.IsPrincipal.generator q) :=
    Submodule.IsPrincipal.prime_generator_of_isPrime q hq0
  rw [← ringKrullDim_eq_of_isIntegral (R ⧸ q) (A ⧸ Q), hdim]
  have h := MvPolynomial.ringKrullDim_quotient_span_singleton_add_one hf
  rwa [Ideal.span_singleton_generator, Fintype.card_fin] at h

/-- The induction for `Ideal.height_add_ringKrullDim_quotient_of_finiteType`, on the Krull dimension `n` of `A`. -/
theorem ringKrullDim_le_height_add_ringKrullDim_quotient_aux (n : ℕ) :
    ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A],
      ringKrullDim A = n → ∀ (P : Ideal A) [P.IsPrime],
        ringKrullDim A ≤ P.height + ringKrullDim (A ⧸ P) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A _ _ _ _ hn P _
  by_cases hP : P = ⊥
  · subst hP
    rw [Ideal.height_bot, WithBot.coe_zero, zero_add]
    exact (ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)).ge
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  obtain ⟨Q, hQmin, hQP⟩ :=
    Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem P).mpr hxP)
  have : Q.IsPrime := hQmin.isPrime
  have hxQ : x ∈ Q := hQmin.1.2 (Ideal.mem_span_singleton_self x)
  have hQ0 : Q ≠ ⊥ := fun h => hx0 (by rw [h] at hxQ; exact hxQ)
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hQ1 : Q.height = 1 := by
    refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q hQmin) ?_
    rwa [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
  have hQdim := ringKrullDim_quotient_add_one_of_height_eq_one (k := k) Q hQ1
  have : Algebra.FiniteType k (A ⧸ Q) := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ k Q) (Ideal.Quotient.mkₐ_surjective k Q)
  obtain ⟨m, hm⟩ := Algebra.exists_ringKrullDim_eq_natCast k (A ⧸ Q)
  have hmn : m < n := by
    rw [hm, hn] at hQdim
    have h : ((m + 1 : ℕ) : WithBot ℕ∞) = n := by exact_mod_cast hQdim
    have h' : m + 1 = n := by exact_mod_cast h
    omega
  let P' := P.map (Ideal.Quotient.mk Q)
  have : P'.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hQP)
  have ih' := ih m hmn (A ⧸ Q) hm P'
  have e : ringKrullDim ((A ⧸ Q) ⧸ P') = ringKrullDim (A ⧸ P) :=
    ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hQP)
  have hh : P'.height + 1 ≤ P.height := by
    have hmono := RingHom.strictMono_comap_of_surjective
      (f := Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective
    have hb : ∀ a : PrimeSpectrum (A ⧸ Q),
        (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) < PrimeSpectrum.comap (Ideal.Quotient.mk Q) a := by
      intro a
      show (⊥ : Ideal A) < Ideal.comap (Ideal.Quotient.mk Q) a.asIdeal
      refine lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hQ0) fun y hy => ?_
      show Ideal.Quotient.mk Q y ∈ a.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hy]
      exact zero_mem _
    have h := height_add_one_le_height_apply_of_strictMono _ hmono hb ⟨P', inferInstance⟩
    have hc : PrimeSpectrum.comap (Ideal.Quotient.mk Q) ⟨P', inferInstance⟩ =
        ⟨P, inferInstance⟩ := PrimeSpectrum.ext (Ideal.comap_map_mk hQP)
    rw [hc, ← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at h
    exact h
  calc ringKrullDim A = ringKrullDim (A ⧸ Q) + 1 := hQdim.symm
    _ ≤ (P'.height + ringKrullDim (A ⧸ P)) + 1 := by rw [← e]; gcongr
    _ = ((P'.height + 1 : ℕ∞) : WithBot ℕ∞) + ringKrullDim (A ⧸ P) := by
      rw [WithBot.coe_add, WithBot.coe_one, add_right_comm]
    _ ≤ P.height + ringKrullDim (A ⧸ P) := by gcongr; exact_mod_cast hh

/-- Let `A` be a domain of finite type over a field, and let `P` be a prime of `A`. Then the height of `P` plus the Krull dimension of `A ⧸ P` is the Krull dimension of `A`. -/
theorem Ideal.height_add_ringKrullDim_quotient_of_finiteType {A : Type u} [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (P : Ideal A) [P.IsPrime] :
    (P.height : WithBot ℕ∞) + ringKrullDim (A ⧸ P) = ringKrullDim A := by
  obtain ⟨n, hn⟩ := Algebra.exists_ringKrullDim_eq_natCast k A
  exact le_antisymm (Ideal.height_add_ringKrullDim_quotient_le P)
    (ringKrullDim_le_height_add_ringKrullDim_quotient_aux (k := k) n A hn P)

variable (k) in
/-- Let `A` be a domain of finite type over a field. In the prime spectrum of `A`, the height of a point plus its coheight is the Krull dimension. -/
theorem PrimeSpectrum.height_add_coheight_of_finiteType {A : Type u} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (p : PrimeSpectrum A) :
    ((height p + coheight p : ℕ∞) : WithBot ℕ∞) = krullDim (PrimeSpectrum A) := by
  have h := Ideal.height_add_ringKrullDim_quotient_of_finiteType (k := k) p.asIdeal
  rw [ringKrullDim_quotient_eq_coheight, PrimeSpectrum.height_eq_orderHeight] at h
  rw [WithBot.coe_add]
  exact h
