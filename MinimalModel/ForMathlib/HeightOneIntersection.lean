/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Submodule

/-!
# A noetherian normal domain is the intersection of its localizations at the primes of height one

Let `R` be a noetherian domain that is integrally closed, with fraction field `K`. This file proves the algebraic Hartogs property of `R`: an element of `K` that is in the localization `R_P` for each prime `P` of height one is in `R`.

* Let `A` be a noetherian local domain that is integrally closed. Let `b ≠ 0` and `c` be elements of `A` such that `b` does not divide `c`, but `b` divides `z c` for each `z` in the maximal ideal `m`. Then `A` is a discrete valuation ring (`IsLocalRing.isDiscreteValuationRing_of_dvd_mul`). Let `y = c / b`. If `y m ⊆ m`, then `y` is integral over `A`, so `y` is in `A`, and `b` divides `c`. Thus `y z` is a unit for some `z` in `m`, and `z` generates `m`.
* Let `b ≠ 0` and `a` be elements of `R` such that `b` does not divide `a`. Then there is a prime `P` of height one such that `b` does not divide `s a` for each `s` outside `P` (`IsIntegrallyClosed.exists_height_eq_one_of_not_dvd`). The prime `P` is a maximal element among the ideals `{r | b ∣ r c}` that contain `{r | b ∣ r a}` and are not `R`. By the first item, the localization `R_P` is a discrete valuation ring, so `P` has height one.
* An element `x` of `K` with `s x ∈ R` for some `s` outside `P`, at each prime `P` of height one, is in `R` (`IsIntegrallyClosed.exists_algebraMap_eq_of_height_eq_one`).

The file `MinimalModel/ForMathlib/HeightOneDVR.lean` shows that the localization `R_P` at a prime `P` of height one is a discrete valuation ring. This file is part 1 of the step A-gap of milestone S5. These are general facts that are not in Mathlib. They can go upstream.
-/

open IsLocalRing

namespace IsLocalRing

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
  [IsIntegrallyClosed A]

/-- Let `A` be a noetherian local domain that is integrally closed. Let `b ≠ 0` and `c` be elements of `A` such that `b` does not divide `c`, but `b` divides `z c` for each `z` in the maximal ideal. Then `A` is a discrete valuation ring. -/
theorem isDiscreteValuationRing_of_dvd_mul {b c : A} (hb : b ≠ 0) (hc : ¬b ∣ c)
    (h : ∀ z ∈ maximalIdeal A, b ∣ z * c) : IsDiscreteValuationRing A := by
  have hbm : b ∈ maximalIdeal A := by
    by_contra hbm
    rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at hbm
    exact hc hbm.dvd
  have hmne : maximalIdeal A ≠ ⊥ := fun h0 => hb (by
    rw [h0] at hbm
    exact Ideal.mem_bot.mp hbm)
  have hnf : ¬IsField A := fun hf => hmne (isField_iff_maximalIdeal_eq.mp hf)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hc (dvd_zero b)
  suffices hp : (maximalIdeal A).IsPrincipal from
    ((IsDiscreteValuationRing.TFAE A hnf).out 1 5).mpr hp
  by_cases hcase : ∃ z ∈ maximalIdeal A, ∃ u, z * c = b * u ∧ IsUnit u
  · obtain ⟨z, hz, u, hzu, hu⟩ := hcase
    obtain ⟨w, hw⟩ := hu.exists_left_inv
    refine ⟨⟨z, le_antisymm (fun t ht => ?_) ((Ideal.span_singleton_le_iff_mem _).mpr hz)⟩⟩
    obtain ⟨v, hv⟩ := h t ht
    have htu : t * u = v * z := mul_right_cancel₀ hc0 (by linear_combination u * hv - v * hzu)
    exact Ideal.mem_span_singleton'.mpr ⟨w * v, by linear_combination (-w) * htu + t * hw⟩
  · push Not at hcase
    let L := FractionRing A
    have hb' : algebraMap A L b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hb
    let N : Submodule A L := Submodule.map (Algebra.linearMap A L) (maximalIdeal A)
    have hN : N ≠ ⊥ := by
      intro h0
      have hbN : Algebra.linearMap A L b ∈ N := Submodule.mem_map_of_mem hbm
      rw [h0, Submodule.mem_bot, Algebra.linearMap_apply] at hbN
      exact hb' hbN
    have hN' : N.FG := (IsNoetherian.noetherian (maximalIdeal A)).map (Algebra.linearMap A L)
    have hint : IsIntegral A (algebraMap A L c / algebraMap A L b) := by
      refine isIntegral_of_smul_mem_submodule N hN hN' _ fun n hn => ?_
      obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hn
      obtain ⟨v, hv⟩ := h z hz
      have hvm : v ∈ maximalIdeal A := by
        rw [mem_maximalIdeal, mem_nonunits_iff]
        exact hcase z hz v hv
      refine Submodule.mem_map.mpr ⟨v, hvm, ?_⟩
      rw [Algebra.linearMap_apply, Algebra.linearMap_apply, smul_eq_mul, eq_comm,
        div_mul_eq_mul_div, div_eq_iff hb', ← map_mul, ← map_mul, mul_comm c z, hv, mul_comm b v]
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    exact (hc ⟨r, IsFractionRing.injective A L (by
      rw [map_mul, hr, mul_comm, div_mul_cancel₀ _ hb'])⟩).elim

end IsLocalRing

namespace IsIntegrallyClosed

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

/-- Let `R` be a noetherian domain that is integrally closed. Let `b ≠ 0` and `a` be elements of `R` such that `b` does not divide `a`. Then there is a prime `P` of height one such that `b` does not divide `s a` for each `s` outside `P`. -/
theorem exists_height_eq_one_of_not_dvd {a b : R} (hb : b ≠ 0) (ha : ¬b ∣ a) :
    ∃ P : Ideal R, P.IsPrime ∧ P.height = 1 ∧ ∀ s ∉ P, ¬b ∣ s * a := by
  obtain ⟨col, hcol⟩ : ∃ col : R → Ideal R, ∀ r c, r ∈ col c ↔ b ∣ r * c :=
    ⟨fun c => (Ideal.span {b}).colon {c}, fun r c => by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton]⟩
  have hne : ∀ c, ¬b ∣ c → col c ≠ ⊤ := fun c hc htop => hc (by
    have h1 := (hcol 1 c).mp (by
      rw [htop]
      exact Submodule.mem_top)
    rwa [one_mul] at h1)
  obtain ⟨P, ⟨hle, hPtop, c, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr
    ‹IsNoetherianRing R› {P : Ideal R | col a ≤ P ∧ P ≠ ⊤ ∧ ∃ c, P = col c}
    ⟨col a, le_rfl, hne a ha, a, rfl⟩
  have hprime : (col c).IsPrime := by
    refine ⟨hPtop, fun {x y} hxy => or_iff_not_imp_left.mpr fun hx => ?_⟩
    have H₁ : col c ≤ col (x * c) := fun r hr => by
      obtain ⟨q, hq⟩ := (hcol r c).mp hr
      exact (hcol r (x * c)).mpr ⟨x * q, by rw [mul_left_comm, hq, mul_left_comm]⟩
    have heq := H₁.eq_of_not_lt
      (hmax _ ⟨hle.trans H₁, hne _ fun h => hx ((hcol x c).mpr h), x * c, rfl⟩)
    rw [heq, hcol, ← mul_assoc, mul_comm y x]
    exact (hcol _ c).mp hxy
  refine ⟨col c, hprime, ?_, fun s hs h => hs (hle ((hcol s a).mpr h))⟩
  have hc : ¬b ∣ c := fun h => hPtop ((Ideal.eq_top_iff_one _).mpr ((hcol 1 c).mpr (by
    rwa [one_mul])))
  let A := Localization.AtPrime (col c)
  have hinj : Function.Injective (algebraMap R A) :=
    IsLocalization.injective A (Ideal.primeCompl_le_nonZeroDivisors (col c))
  have : IsIntegrallyClosed A := isIntegrallyClosed_of_isLocalization A (col c).primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors (col c))
  have hdvr : IsDiscreteValuationRing A := by
    refine IsLocalRing.isDiscreteValuationRing_of_dvd_mul (b := algebraMap R A b)
      (c := algebraMap R A c) ((map_ne_zero_iff _ hinj).mpr hb) ?_ ?_
    · rintro ⟨w, hw⟩
      obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq (col c).primeCompl w
      have h1 : algebraMap R A (c * s) = algebraMap R A (b * r) := by
        rw [map_mul, hw, map_mul, mul_assoc, IsLocalization.mk'_spec]
      exact Ideal.mem_primeCompl_iff.mp s.2
        ((hcol s c).mpr ⟨r, by rw [mul_comm (s : R) c, hinj h1]⟩)
    · intro z hz
      obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq (col c).primeCompl z
      obtain ⟨q, hq⟩ :=
        (hcol r c).mp ((IsLocalization.AtPrime.mk'_mem_maximal_iff A (col c) r s).mp hz)
      refine ⟨IsLocalization.mk' A q s, ?_⟩
      rw [mul_comm (IsLocalization.mk' A r s), IsLocalization.mul_mk'_eq_mk'_of_mul (x := c),
        mul_comm c r, hq, ← IsLocalization.mul_mk'_eq_mk'_of_mul (x := b)]
  have hdim := IsLocalization.AtPrime.ringKrullDim_eq_height (col c) A
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one A] at hdim
  exact_mod_cast hdim.symm

/-- The algebraic Hartogs property. Let `R` be a noetherian domain that is integrally closed, with fraction field `K`. Let `x` be an element of `K`. At each prime `P` of height one, let there be `s` outside `P` with `s x ∈ R`. Then `x` is in `R`. -/
theorem exists_algebraMap_eq_of_height_eq_one {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {x : K}
    (h : ∀ P : Ideal R, P.IsPrime → P.height = 1 →
      ∃ r s : R, s ∉ P ∧ algebraMap R K s * x = algebraMap R K r) :
    ∃ r : R, algebraMap R K r = x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb' : algebraMap R K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb0
  by_cases hab : b ∣ a
  · obtain ⟨r, rfl⟩ := hab
    refine ⟨r, ?_⟩
    rw [map_mul, eq_div_iff hb', mul_comm]
  · obtain ⟨P, hP, hht, hs⟩ := exists_height_eq_one_of_not_dvd hb0 hab
    obtain ⟨r, s, hsP, hrs⟩ := h P hP hht
    refine absurd ⟨r, IsFractionRing.injective R K ?_⟩ (hs s hsP)
    rw [map_mul, map_mul, ← hrs, mul_comm (algebraMap R K b), mul_assoc, div_mul_cancel₀ _ hb']

end IsIntegrallyClosed
