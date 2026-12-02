/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.ValuationDVR
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Valuation.Integral

/-!
# Finitely many poles

Let `K` be a field of transcendence degree at most one over a field `k` of characteristic zero, and suppose that `K` is essentially of finite type over `k`. Each `t ≠ 0` in `K` has finitely many zeros: there are finitely many normalized discrete valuations `w` of `K` that are trivial on `k` with `w t < 1` (`Valuation.finite_lt_one_of_trdeg_le_one`). Apply this to `t⁻¹`: a function has finitely many poles.

The proof has these steps.

* A valuation that is at most one on a ring `A` is at most one on the integral closure of `A` (`Valuation.le_one_of_isIntegral`).
* Let `B` be a Dedekind domain with fraction field `K`. A normalized discrete valuation that is at most one on `B` is fixed by its centre, the prime of the elements where it is less than one, when the centre is not zero (`IsDedekindDomain.valuation_eq_of_ltOneIdeal_eq`). If it is less than one at `b ≠ 0`, then the centre divides `b`. There are finitely many such primes, so there are finitely many such valuations (`IsDedekindDomain.finite_valuation_lt_one`).
* If `t` is algebraic over `k`, then no such valuation exists. If not, then `K` is a finite separable extension of `k(t)`, and the integral closure of `k[t]` in `K` is a Dedekind domain.

The last part gives a criterion for the hypotheses: a field that is a quotient field of `k[X₀, X₁]` modulo a nonzero prime is essentially of finite type over `k`, and its transcendence degree is at most one (`essFiniteType_and_trdeg_le_one`).

These are general facts that are not in Mathlib. They can go upstream.
-/

open WithZero IsDedekindDomain Polynomial Cardinal

namespace Valuation

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K] {Γ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀]

/-- A valuation that is at most one on the image of `A` is at most one on each element that is integral over `A`. -/
theorem le_one_of_isIntegral (w : Valuation K Γ₀) (hle : ∀ a : A, w (algebraMap A K a) ≤ 1)
    {x : K} (hx : IsIntegral A x) : w x ≤ 1 := by
  let O := w.integer
  let : Algebra A O := ((algebraMap A K).codRestrict O fun a => hle a).toAlgebra
  have : IsScalarTower A O K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (Valuation.integer.integers w).mem_of_integral (hx.tower_top (A := O))

/-- The elements of `B` where `w < 1`, for a valuation `w` that is at most one on `B`. -/
def ltOneIdeal {B : Type*} [CommRing B] [Algebra B K] (w : Valuation K Γ₀)
    (hle : ∀ b : B, w (algebraMap B K b) ≤ 1) : Ideal B where
  carrier := {b | w (algebraMap B K b) < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact w.map_add_lt ha hb
  zero_mem' := by simp
  smul_mem' c b hb := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
    calc w (algebraMap B K c) * w (algebraMap B K b) ≤ 1 * w (algebraMap B K b) :=
          mul_le_mul_left (hle c) _
      _ < 1 := by rwa [one_mul]

/-- An element is in `ltOneIdeal w hle` when its valuation is less than one. -/
theorem mem_ltOneIdeal {B : Type*} [CommRing B] [Algebra B K] (w : Valuation K Γ₀)
    (hle : ∀ b : B, w (algebraMap B K b) ≤ 1) (b : B) :
    b ∈ ltOneIdeal w hle ↔ w (algebraMap B K b) < 1 := Iff.rfl

/-- The ideal `ltOneIdeal w hle` is prime. -/
theorem ltOneIdeal_isPrime {B : Type*} [CommRing B] [Algebra B K] (w : Valuation K Γ₀)
    (hle : ∀ b : B, w (algebraMap B K b) ≤ 1) : (ltOneIdeal w hle).IsPrime := by
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have h1 : (1 : B) ∈ ltOneIdeal w hle := h ▸ Submodule.mem_top
    rw [mem_ltOneIdeal, map_one, map_one] at h1
    exact lt_irrefl _ h1
  · rw [mem_ltOneIdeal, map_mul, map_mul] at hab
    by_contra h
    push Not at h
    rw [mem_ltOneIdeal, mem_ltOneIdeal, not_lt, not_lt] at h
    rw [le_antisymm (hle a) h.1, le_antisymm (hle b) h.2, one_mul] at hab
    exact lt_irrefl _ hab

end Valuation

namespace IsDedekindDomain

variable {B K : Type*} [CommRing B] [IsDedekindDomain B] [Field K] [Algebra B K] [IsFractionRing B K]

/-- Let `B` be a Dedekind domain with fraction field `K`. Two normalized discrete valuations of `K` that are at most one on `B` and have the same nonzero centre `{b | w b < 1}` in `B` are equal. Both are the valuation of the localization of `B` at the centre, which is a discrete valuation ring. -/
theorem valuation_eq_of_ltOneIdeal_eq {w w' : Valuation K ℤᵐ⁰}
    (hw : ∀ c : B, w (algebraMap B K c) ≤ 1) (hw' : ∀ c : B, w' (algebraMap B K c) ≤ 1)
    (hπ : ∃ π, w π = exp (-1)) (hπ' : ∃ π, w' π = exp (-1))
    (hne : Valuation.ltOneIdeal w hw ≠ ⊥)
    (h : Valuation.ltOneIdeal w hw = Valuation.ltOneIdeal w' hw') : w = w' := by
  let Q := Valuation.ltOneIdeal w hw
  have : Q.IsPrime := Valuation.ltOneIdeal_isPrime w hw
  have hQ : Q.primeCompl ≤ nonZeroDivisors B := Q.primeCompl_le_nonZeroDivisors
  let R := Localization.subalgebra K Q.primeCompl hQ
  have : IsLocalization.AtPrime R Q := Localization.subalgebra.isLocalization_subalgebra _ _ hQ
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hne R
  have key : ∀ (v : Valuation K ℤᵐ⁰) (hv : ∀ c : B, v (algebraMap B K c) ≤ 1),
      (∃ π, v π = exp (-1)) → Valuation.ltOneIdeal v hv = Q → ∀ x, v x = (Ring.ordFrac R x)⁻¹ := by
    intro v hle hvπ hv x
    have hmk : ∀ r : R, ∃ (a : B) (s : Q.primeCompl),
        algebraMap R K r = algebraMap B K a * (algebraMap B K s)⁻¹ ∧
        (r ∈ IsLocalRing.maximalIdeal R ↔ a ∈ Q) := by
      intro r
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl r
      refine ⟨a, s, ?_, IsLocalization.AtPrime.mk'_mem_maximal_iff R Q a s⟩
      have hs0 : algebraMap B K s ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hQ s.2)
      rw [eq_mul_inv_iff_mul_eq₀ hs0, IsScalarTower.algebraMap_apply B R K s, ← map_mul,
        IsLocalization.mk'_spec, ← IsScalarTower.algebraMap_apply]
    have hs : ∀ s : Q.primeCompl, v (algebraMap B K s) = 1 := by
      intro s
      refine le_antisymm (hle s) (not_lt.mp fun h => s.2 ?_)
      have hm : (s : B) ∈ Valuation.ltOneIdeal v hle := h
      rwa [hv] at hm
    refine IsDiscreteValuationRing.valuation_eq_ordFrac_inv v (fun r => ?_) (fun r hr => ?_) hvπ x
    · obtain ⟨a, s, he, -⟩ := hmk r
      rw [he, map_mul, map_inv₀, hs, inv_one, mul_one]
      exact hle a
    · obtain ⟨a, s, he, ha⟩ := hmk r
      rw [he, map_mul, map_inv₀, hs, inv_one, mul_one, ← Valuation.mem_ltOneIdeal _ hle]
      rw [hv]
      exact ha.mp hr
  exact Valuation.ext fun x => (key w hw hπ rfl x).trans (key w' hw' hπ' h.symm x).symm

/-- Let `B` be a Dedekind domain with fraction field `K`, and let `b ≠ 0` in `B`. There are finitely many normalized discrete valuations of `K` that are at most one on `B` and less than one at `b`. -/
theorem finite_valuation_lt_one {b : B} (hb : b ≠ 0) :
    {w : Valuation K ℤᵐ⁰ | (∀ c : B, w (algebraMap B K c) ≤ 1) ∧ (∃ π, w π = exp (-1)) ∧
      w (algebraMap B K b) < 1}.Finite := by
  set S := {w : Valuation K ℤᵐ⁰ | (∀ c : B, w (algebraMap B K c) ≤ 1) ∧ (∃ π, w π = exp (-1)) ∧
      w (algebraMap B K b) < 1}
  let P : S → HeightOneSpectrum B := fun w =>
    { asIdeal := Valuation.ltOneIdeal w.1 w.2.1
      isPrime := Valuation.ltOneIdeal_isPrime w.1 w.2.1
      ne_bot := fun h => hb <| by
        have hm : b ∈ Valuation.ltOneIdeal w.1 w.2.1 := w.2.2.2
        rwa [h, Ideal.mem_bot] at hm }
  have hP : ∀ w, P w ∈ {v : HeightOneSpectrum B | v.asIdeal ∣ Ideal.span {b}} := fun w =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr w.2.2.2)
  have hinj : Function.Injective (fun w => (⟨P w, hP w⟩ :
      {v : HeightOneSpectrum B | v.asIdeal ∣ Ideal.span {b}})) := by
    intro w w' h
    have hI : (P w).asIdeal = (P w').asIdeal := congrArg (fun v => v.1.asIdeal) h
    exact Subtype.ext (valuation_eq_of_ltOneIdeal_eq w.2.1 w'.2.1 w.2.2.1 w'.2.2.1 (P w).ne_bot hI)
  have := Ideal.finite_factors (I := Ideal.span {b}) (by
    rwa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])
  rw [← Set.finite_coe_iff] at this ⊢
  exact Finite.of_injective _ hinj

end IsDedekindDomain


namespace Valuation

/-- Let `K` be a field of transcendence degree at most one over a field `k` of characteristic zero, and suppose that `K` is essentially of finite type over `k`. Let `t ≠ 0` in `K`. There are finitely many normalized discrete valuations of `K` that are trivial on `k` and less than one at `t`. -/
theorem finite_lt_one_of_trdeg_le_one {k K : Type*} [Field k] [CharZero k] [Field K]
    [Algebra k K] [Algebra.EssFiniteType k K] (htr : Algebra.trdeg k K ≤ 1) {t : K} (ht : t ≠ 0) :
    {w : Valuation K ℤᵐ⁰ | (∀ a : k, a ≠ 0 → w (algebraMap k K a) = 1) ∧ (∃ π, w π = exp (-1)) ∧
      w t < 1}.Finite := by
  have hk : ∀ w : Valuation K ℤᵐ⁰, (∀ a : k, a ≠ 0 → w (algebraMap k K a) = 1) →
      ∀ a : k, w (algebraMap k K a) ≤ 1 := fun w hw a => by
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
      exact zero_le
    · exact (hw a ha).le
  by_cases halg : IsAlgebraic k t
  · refine Set.finite_empty.subset fun w hw' => ?_
    obtain ⟨hw, -, hlt⟩ := hw'
    have hinv := w.le_one_of_isIntegral (hk w hw) (IsAlgebraic.inv_iff.mpr halg).isIntegral
    have h1 : w (t * t⁻¹) < 1 := by
      rw [map_mul]
      calc w t * w t⁻¹ ≤ w t * 1 := mul_le_mul_right hinv _
        _ < 1 := by rwa [mul_one]
    rw [mul_inv_cancel₀ ht, map_one] at h1
    exact lt_irrefl _ h1
  let : Algebra k[X] K := (aeval t).toRingHom.toAlgebra
  have htr' : Transcendental k t := halg
  have hinj : Function.Injective (algebraMap k[X] K) := transcendental_iff_injective.mp htr'
  have : FaithfulSMul k[X] K := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : IsScalarTower k k[X] K := IsScalarTower.of_algebraMap_eq fun c => (aeval_C t c).symm
  have hb : IsTranscendenceBasis k (fun _ : Unit => t) :=
    (algebraicIndependent_unique_type_iff.mpr htr').isTranscendenceBasis_of_lift_trdeg_le_of_finite
      (by simpa using htr)
  have : Algebra.IsAlgebraic (Algebra.adjoin k {t}) K := by
    have h := hb.isAlgebraic
    rwa [Set.range_const] at h
  have hmem : ∀ p : k[X], aeval t p ∈ Algebra.adjoin k {t} := fun p => by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨p, rfl⟩
  let f : k[X] →+* Algebra.adjoin k {t} := ((aeval t).codRestrict _ hmem).toRingHom
  have : Algebra.IsAlgebraic k[X] K := by
    refine Algebra.IsAlgebraic.of_ringHom_of_comp_eq f (RingHom.id K) ?_ Function.injective_id
      (RingHom.ext fun p => rfl)
    rintro ⟨s, hs⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hs
    obtain ⟨p, rfl⟩ := hs
    exact ⟨p, rfl⟩
  let F := FractionRing k[X]
  let : Algebra F K := FractionRing.liftAlgebra k[X] K
  have : Algebra.IsAlgebraic F K :=
    Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective k[X] F)
  have : Algebra.EssFiniteType k[X] K := Algebra.EssFiniteType.of_comp k k[X] K
  have : Algebra.EssFiniteType F K := Algebra.EssFiniteType.of_comp k[X] F K
  have : FiniteDimensional F K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let B := integralClosure k[X] K
  have : IsFractionRing B K :=
    integralClosure.isFractionRing_of_algebraic fun x hx => hinj (by rw [hx, map_zero])
  have hpoly : ∀ w : Valuation K ℤᵐ⁰, (∀ a : k, w (algebraMap k K a) ≤ 1) → w t ≤ 1 →
      ∀ p : k[X], w (algebraMap k[X] K p) ≤ 1 := fun w hw hwt p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact w.map_add_le hp hq
    | monomial n c =>
      change w (aeval t (monomial n c)) ≤ 1
      rw [aeval_monomial, map_mul, map_pow]
      exact mul_le_one' (hw c) (pow_le_one' hwt n)
  have hb0 : algebraMap k[X] B X ≠ 0 := fun h => ht <| by
    have h1 := congrArg (algebraMap B K) h
    rw [map_zero, ← IsScalarTower.algebraMap_apply] at h1
    change aeval t X = 0 at h1
    rwa [aeval_X] at h1
  refine (finite_valuation_lt_one (K := K) hb0).subset fun w hw' => ?_
  obtain ⟨hw, hπ, hlt⟩ := hw'
  refine ⟨fun c => ?_, hπ, ?_⟩
  · exact w.le_one_of_isIntegral (hpoly w (hk w hw) hlt.le) c.2
  · rw [← IsScalarTower.algebraMap_apply]
    change w (aeval t X) < 1
    rwa [aeval_X]

end Valuation

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Let `K` be a field over `k`, and let `ρ : k[X₀, X₁] → K` be a map of `k`-algebras. Suppose that each element of `K` is a quotient `ρ a / ρ b`, and that `ρ` sends a nonzero polynomial to zero. Then `K` is essentially of finite type over `k`, and its transcendence degree over `k` is at most one. -/
theorem essFiniteType_and_trdeg_le_one (ρ : MvPolynomial (Fin 2) k →ₐ[k] K)
    (hsurj : ∀ z : K, ∃ a b, ρ b ≠ 0 ∧ z * ρ b = ρ a) {g : MvPolynomial (Fin 2) k} (hg : g ≠ 0)
    (hρg : ρ g = 0) : Algebra.EssFiniteType k K ∧ Algebra.trdeg k K ≤ 1 := by
  classical
  let x : Fin 2 → K := fun i => ρ (MvPolynomial.X i)
  have hρ : ∀ p, ρ p ∈ Algebra.adjoin k (Set.range x) := fun p => by
    rw [Algebra.adjoin_range_eq_range_aeval, MvPolynomial.aeval_unique ρ]
    exact ⟨p, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [Algebra.essFiniteType_iff]
    refine ⟨Finset.univ.image x, fun z => ?_⟩
    obtain ⟨a, b, hb, hz⟩ := hsurj z
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact ⟨ρ b, hρ b, hb.isUnit, hz ▸ hρ a⟩
  · have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K := by
      refine ⟨fun z => ?_⟩
      obtain ⟨a, b, hb, hz⟩ := hsurj z
      refine ⟨C ⟨ρ b, hρ b⟩ * X - C ⟨ρ a, hρ a⟩, fun h => hb ?_, ?_⟩
      · have := congrArg (Polynomial.coeff · 1) h
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, 
          Polynomial.coeff_C, one_ne_zero, ite_false, sub_zero, Polynomial.coeff_zero] at this
        exact congrArg Subtype.val this
      · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C]
        change ρ b * z - ρ a = 0
        rw [mul_comm, hz, sub_self]
    by_contra h
    push Not at h
    have h2 : lift.{u_2} #(Fin 2) ≤ lift.{0} (Algebra.trdeg k K) := by
      rw [mk_fin, lift_natCast, lift_uzero]
      have h3 := Order.succ_le_of_lt h
      rwa [← Nat.cast_one, Cardinal.succ_natCast, Nat.cast_one, one_add_one_eq_two] at h3
    have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k x h2
    refine hg (hb.1 ?_)
    change MvPolynomial.aeval (ρ ∘ MvPolynomial.X) g = MvPolynomial.aeval (ρ ∘ MvPolynomial.X) 0
    rw [← MvPolynomial.aeval_unique ρ, hρg, map_zero]
