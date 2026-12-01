/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-!
# Prime ideals of height one in a noetherian normal domain

Let `R` be a noetherian ring.

* `isDiscreteValuationRing_localization_of_height_eq_one`: when `R` is an integrally closed domain, its localization at a prime ideal of height one is a discrete valuation ring (Matsumura, Commutative ring theory, Theorem 11.2). The localization is an integrally closed noetherian local domain of dimension one.
* `Ideal.finite_setOf_height_eq_one_of_mem`: an element that is not a zero divisor is in only finitely many prime ideals of height one. These ideals are minimal over the principal ideal of the element, and a noetherian ring has only finitely many minimal primes over an ideal.

These are general facts that are not in Mathlib. They can go upstream.
-/

open IsLocalRing

/-- The localization of a noetherian integrally closed domain at a prime ideal of height one is a discrete valuation ring. -/
theorem isDiscreteValuationRing_localization_of_height_eq_one {R : Type*} [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] (p : Ideal R) [p.IsPrime]
    (hp : p.height = 1) : IsDiscreteValuationRing (Localization.AtPrime p) := by
  let S := Localization.AtPrime p
  have hS : IsDomain S := IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors
  have hic : IsIntegrallyClosed S :=
    isIntegrallyClosed_of_isLocalization S p.primeCompl p.primeCompl_le_nonZeroDivisors
  have hdim : ringKrullDim S = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p S, hp]
    rfl
  have hle : Ring.KrullDimLE 1 S := by
    rw [Ring.KrullDimLE, Order.krullDimLE_iff]
    exact hdim.le
  have hnf : ¬ IsField S := by
    intro h
    have h0 := ringKrullDim_eq_zero_of_isField h
    rw [hdim] at h0
    exact one_ne_zero h0
  have h4 : IsIntegrallyClosed S ∧ ∃! P : Ideal S, P ≠ ⊥ ∧ P.IsPrime := by
    refine ⟨hic, maximalIdeal S, ⟨fun h => hnf (isField_iff_maximalIdeal_eq.2 h), inferInstance⟩,
      ?_⟩
    rintro P ⟨hP, hPp⟩
    exact IsLocalRing.eq_maximalIdeal ((Ring.krullDimLE_one_iff_of_isPrime_bot).1 hle P hP hPp)
  exact ((IsDiscreteValuationRing.TFAE S hnf).out 1 4).2 h4

/-- In a noetherian ring, an element that is not a zero divisor is in only finitely many prime ideals of height one. -/
theorem Ideal.finite_setOf_height_eq_one_of_mem {R : Type*} [CommRing R] [IsNoetherianRing R]
    {a : R} (ha : a ∈ nonZeroDivisors R) :
    {p : Ideal R | p.IsPrime ∧ p.height = 1 ∧ a ∈ p}.Finite := by
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {a})).subset ?_
  rintro p ⟨hp, h1, hap⟩
  have : p.FiniteHeight := ⟨Or.inr (by rw [h1]; exact ENat.one_ne_top)⟩
  refine Ideal.mem_minimalPrimes_of_height_le ((Ideal.span_singleton_le_iff_mem p).2 hap) ?_
  rw [h1]
  exact Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors ha
