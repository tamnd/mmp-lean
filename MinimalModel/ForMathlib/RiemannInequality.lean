/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.FundamentalIdentity
import MinimalModel.ForMathlib.ValuationSimpleExtension

/-!
# The Riemann inequality for a function field of one variable

Let `k` be an algebraically closed field of characteristic zero, and let `K` be a field over `k` of transcendence degree at most one that is essentially of finite type over `k`. A place of `K` is a valuation of `K` with values in `ℤᵐ⁰` that is trivial on `k` and takes the value `exp (-1)` (`Valuation.PlaceOver`). This file proves these facts.

* A field `k(t)` with `t` transcendental over `k` is essentially of finite type over `k`, and its transcendence degree is at most one (`essFiniteType_and_trdeg_le_one_of_adjoin_eq_top`). So the facts below hold for `k(t)`.
* Let `x ≠ 0`. The value `log (w x)` is zero at all places `w` but a finite number (`Valuation.PlaceOver.finite_support_log`), and the sum of these values is zero (`Valuation.PlaceOver.finsum_log_eq_zero`). This is the statement that a principal divisor has degree zero. It follows from the fundamental identity for `x` and for `x⁻¹`.
* Let `A` be a function on the places with finite support. The Riemann-Roch space `L(A)` is the `k`-subspace of the elements `x` with `w x ≤ exp (A w)` at each place `w` (`Valuation.PlaceOver.rrSpace`). In additive terms, the order of `x` at `w` is at least `-A w`. If the degree `∑ A w` is negative, then `L(A) = 0` (`Valuation.PlaceOver.rrSpace_eq_bot`).
* The Riemann inequality. If `K` has an element that is transcendental over `k`, then `L(A)` has finite dimension, and the dimension is at most `∑ A w + 1` (`Valuation.PlaceOver.finrank_rrSpace_le`).

The proof of the inequality is an induction on the degree. Take a place `P`, and let `A'` be `A` minus one at `P`. The residue field of `P` is `k`. So two elements of `L(A)` that are not in `L(A')` differ by a constant factor modulo `L(A')` (`Valuation.PlaceOver.exists_sub_smul_mem_rrSpace`). Thus the dimension of `L(A)` is at most one more than the dimension of `L(A')`.

These are general facts that are not in Mathlib. They can go upstream.
-/

open WithZero
open scoped Polynomial

/-- Let `y < exp a` in `ℤᵐ⁰`. Then `y ≤ exp (a - 1)`. -/
theorem WithZero.le_exp_sub_one_of_lt {y : ℤᵐ⁰} {a : ℤ} (h : y < exp a) : y ≤ exp (a - 1) := by
  by_cases hy : y = 0
  · rw [hy]
    exact zero_le
  · have h1 := (log_lt_iff_lt_exp hy).mpr h
    exact (log_le_iff_le_exp hy).mp (by omega)

/-- Let `t` be transcendental over `k` with `k(t) = K`. Then `K` is essentially of finite type over `k`, and its transcendence degree over `k` is at most one. -/
theorem essFiniteType_and_trdeg_le_one_of_adjoin_eq_top {k K : Type*} [Field k] [Field K]
    [Algebra k K] {t : K} (ht : Transcendental k t) (hgen : IntermediateField.adjoin k {t} = ⊤) :
    Algebra.EssFiniteType k K ∧ Algebra.trdeg k K ≤ 1 := by
  have hι : ∀ p : k[X], MvPolynomial.aeval ![t, 0]
      (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) p) = Polynomial.aeval t p :=
    fun p => by
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
      simp
  refine essFiniteType_and_trdeg_le_one (MvPolynomial.aeval ![t, 0]) (fun z => ?_)
    (MvPolynomial.X_ne_zero (1 : Fin 2)) (by simp)
  have hz : z ∈ IntermediateField.adjoin k {t} := by
    rw [hgen]
    exact IntermediateField.mem_top
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k z).mp hz
  by_cases hs : Polynomial.aeval t s = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [hrs, hs, div_zero, zero_mul, map_zero]
  · refine ⟨Polynomial.aeval (MvPolynomial.X 0) r, Polynomial.aeval (MvPolynomial.X 0) s,
      by rwa [hι], ?_⟩
    rw [hι, hι, hrs, div_mul_cancel₀ _ hs]

namespace Valuation

/-- The places of a field `K` over a field `k`: the valuations of `K` with values in `ℤᵐ⁰` that are trivial on `k` and take the value `exp (-1)`. -/
abbrev PlaceOver (k K : Type*) [Field k] [Field K] [Algebra k K] : Type _ :=
  {w : Valuation K ℤᵐ⁰ // (∀ a : k, a ≠ 0 → w (algebraMap k K a) = 1) ∧ ∃ π, w π = exp (-1)}

namespace PlaceOver

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A place is at most one on the image of `k`. -/
theorem le_one_algebraMap (w : PlaceOver k K) (c : k) : w.1 (algebraMap k K c) ≤ 1 :=
  w.1.algebraMap_le_one w.2.1 c

/-- The Riemann-Roch space `L(A)` of a function `A` on the places: the elements `x` with `w x ≤ exp (A w)` at each place `w`. In additive terms, the order of `x` at `w` is at least `-A w`. -/
def rrSpace (A : PlaceOver k K → ℤ) : Submodule k K where
  carrier := {x | ∀ w : PlaceOver k K, w.1 x ≤ exp (A w)}
  add_mem' {x y} hx hy w := (w.1.map_add x y).trans (max_le (hx w) (hy w))
  zero_mem' w := by
    rw [map_zero]
    exact zero_le
  smul_mem' c x hx w := by
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (le_one_algebraMap w c)).trans (hx w)

theorem mem_rrSpace {A : PlaceOver k K → ℤ} {x : K} :
    x ∈ rrSpace A ↔ ∀ w : PlaceOver k K, w.1 x ≤ exp (A w) :=
  Iff.rfl

/-- The step of the Riemann inequality. Let `P` be a place with residue field `k`, and let `A'` be `A` minus one at `P`. Let `x₀` be in `L(A)` but not in `L(A')`. Then each `x` in `L(A)` is a multiple `c x₀` modulo `L(A')`. -/
theorem exists_sub_smul_mem_rrSpace {P : PlaceOver k K}
    (hres : ∀ y, P.1 y ≤ 1 → ∃ c : k, P.1 (y - algebraMap k K c) < 1)
    {A A' : PlaceOver k K → ℤ} (hP : A' P = A P - 1) (hne : ∀ w, w ≠ P → A' w = A w)
    {x₀ x : K} (hx₀ : x₀ ∈ rrSpace A) (hx₀' : x₀ ∉ rrSpace A') (hx : x ∈ rrSpace A) :
    ∃ c : k, x - c • x₀ ∈ rrSpace A' := by
  have h0 : x₀ ≠ 0 := by
    rintro rfl
    exact hx₀' (rrSpace A').zero_mem
  have hP0 : P.1 x₀ = exp (A P) := by
    refine le_antisymm (mem_rrSpace.mp hx₀ P)
      (not_lt.mp fun h => hx₀' (mem_rrSpace.mpr fun w => ?_))
    by_cases hw : w = P
    · rw [hw, hP]
      exact le_exp_sub_one_of_lt h
    · rw [hne w hw]
      exact mem_rrSpace.mp hx₀ w
  have hy : P.1 (x / x₀) ≤ 1 := by
    rw [map_div₀, hP0]
    by_cases hx0 : x = 0
    · rw [hx0, map_zero, zero_div]
      exact zero_le
    · have hlog := (log_le_iff_le_exp ((Valuation.ne_zero_iff _).mpr hx0)).mpr
        (mem_rrSpace.mp hx P)
      rw [← exp_log ((Valuation.ne_zero_iff _).mpr hx0), ← exp_sub, exp_le_one_iff]
      omega
  obtain ⟨c, hc⟩ := hres _ hy
  refine ⟨c, mem_rrSpace.mpr fun w => ?_⟩
  by_cases hw : w = P
  · have heq : x - c • x₀ = (x / x₀ - algebraMap k K c) * x₀ := by
      rw [Algebra.smul_def, sub_mul, div_mul_cancel₀ _ h0]
    rw [hw, hP, heq, map_mul, hP0]
    by_cases hz : P.1 (x / x₀ - algebraMap k K c) = 0
    · rw [hz, zero_mul]
      exact zero_le
    · have hlt : log (P.1 (x / x₀ - algebraMap k K c)) < 0 := by
        rw [log_lt_iff_lt_exp hz, exp_zero]
        exact hc
      rw [← exp_log hz, ← exp_add, exp_le_exp]
      omega
  · rw [hne w hw]
    exact mem_rrSpace.mp ((rrSpace A).sub_mem hx ((rrSpace A).smul_mem c hx₀)) w

section FunctionField

variable [IsAlgClosed k] [CharZero k] [Algebra.EssFiniteType k K]

/-- Let `K` have transcendence degree at most one over `k`, and let `x ≠ 0`. Then `log (w x)` is zero at all places `w` but a finite number. -/
theorem finite_support_log (htr : Algebra.trdeg k K ≤ 1) {x : K} (hx : x ≠ 0) :
    (Function.support fun w : PlaceOver k K => log (w.1 x)).Finite := by
  have hinj : Function.Injective (Subtype.val : PlaceOver k K → Valuation K ℤᵐ⁰) :=
    Subtype.val_injective
  refine (((finite_lt_one_of_trdeg_le_one htr hx).union
    (finite_lt_one_of_trdeg_le_one htr (inv_ne_zero hx))).preimage hinj.injOn).subset
      fun w hw => ?_
  have hw' : log (w.1 x) ≠ 0 := hw
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq]
  rcases lt_trichotomy (w.1 x) 1 with h | h | h
  · exact Or.inl ⟨w.2.1, w.2.2, h⟩
  · rw [h, log_one] at hw'
    exact absurd rfl hw'
  · refine Or.inr ⟨w.2.1, w.2.2, ?_⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h

/-- A principal divisor has degree zero. Let `K` have transcendence degree at most one over `k`, and let `x ≠ 0`. The sum of the values `log (w x)` over the places `w` is zero. -/
theorem finsum_log_eq_zero (htr : Algebra.trdeg k K ≤ 1) {x : K} (hx : x ≠ 0) :
    ∑ᶠ w : PlaceOver k K, log (w.1 x) = 0 := by
  by_cases halg : IsAlgebraic k x
  · have h : ∀ w : PlaceOver k K, log (w.1 x) = 0 := fun w => by
      have hw0 : w.1 x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      have h1 := w.1.le_one_of_isIntegral (le_one_algebraMap w) halg.isIntegral
      have h2 := w.1.le_one_of_isIntegral (le_one_algebraMap w)
        (IsAlgebraic.inv_iff.mpr halg).isIntegral
      rw [map_inv₀] at h2
      rw [le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.mpr hw0)).mp h2), log_one]
    rw [finsum_congr h, finsum_zero]
  · have ht : Transcendental k x := halg
    have ht' : Transcendental k x⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
    have hadj : IntermediateField.adjoin k {x⁻¹} = IntermediateField.adjoin k {x} := le_antisymm
      (IntermediateField.adjoin_simple_le_iff.mpr
        (inv_mem (IntermediateField.mem_adjoin_simple_self k x)))
      (IntermediateField.adjoin_simple_le_iff.mpr (by
        simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k x⁻¹)))
    have hP := finsum_pole_eq_finrank htr ht
    have hZ := finsum_pole_eq_finrank htr ht'
    rw [hadj] at hZ
    have hfin := finite_support_log htr hx
    have hf : (Function.support fun w : PlaceOver k K =>
        if 1 < w.1 x then log (w.1 x) else 0).Finite := hfin.subset fun w hw => by
      have hw' : (if 1 < w.1 x then log (w.1 x) else 0) ≠ 0 := hw
      show log (w.1 x) ≠ 0
      split_ifs at hw'
      · exact hw'
      · exact absurd rfl hw'
    have hg : (Function.support fun w : PlaceOver k K =>
        if 1 < w.1 x⁻¹ then log (w.1 x⁻¹) else 0).Finite := hfin.subset fun w hw => by
      have hw' : (if 1 < w.1 x⁻¹ then log (w.1 x⁻¹) else 0) ≠ 0 := hw
      show log (w.1 x) ≠ 0
      split_ifs at hw'
      · rwa [map_inv₀, log_inv, neg_ne_zero] at hw'
      · exact absurd rfl hw'
    have hfg : ∀ w : PlaceOver k K, log (w.1 x) =
        (if 1 < w.1 x then log (w.1 x) else 0) - if 1 < w.1 x⁻¹ then log (w.1 x⁻¹) else 0 := by
      intro w
      obtain ⟨n, hn⟩ : ∃ n : ℤ, w.1 x = exp n :=
        ⟨log (w.1 x), (exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm⟩
      rw [map_inv₀, hn, inv_exp, log_exp, log_exp]
      simp only [one_lt_exp_iff]
      split_ifs <;> omega
    have key : ∑ᶠ w : PlaceOver k K, log (w.1 x) =
        (∑ᶠ w : PlaceOver k K, if 1 < w.1 x then log (w.1 x) else 0) -
          ∑ᶠ w : PlaceOver k K, if 1 < w.1 x⁻¹ then log (w.1 x⁻¹) else 0 := by
      rw [← finsum_sub_distrib (f := fun w : PlaceOver k K =>
        if 1 < w.1 x then log (w.1 x) else 0) (g := fun w : PlaceOver k K =>
          if 1 < w.1 x⁻¹ then log (w.1 x⁻¹) else 0) hf hg]
      exact finsum_congr hfg
    rw [key, hP, hZ, sub_self]

/-- Let `K` have transcendence degree at most one over `k`. If the degree `∑ A w` is negative, then `L(A) = 0`. -/
theorem rrSpace_eq_bot (htr : Algebra.trdeg k K ≤ 1) {A : PlaceOver k K → ℤ}
    (hA : (Function.support A).Finite) (hdeg : ∑ᶠ w, A w < 0) : rrSpace A = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
  by_contra hx0
  have hle : (fun w : PlaceOver k K => log (w.1 x)) ≤ A := fun w =>
    (log_le_iff_le_exp ((Valuation.ne_zero_iff _).mpr hx0)).mpr (mem_rrSpace.mp hx w)
  have h := finsum_le_finsum (f := fun w : PlaceOver k K => log (w.1 x)) (g := A)
    (finite_support_log htr hx0) hA hle
  rw [finsum_log_eq_zero htr hx0] at h
  omega

/-- The Riemann inequality. Let `K` have transcendence degree at most one over `k`, with an element `t` that is transcendental over `k`. Let `A` have finite support. Then `L(A)` has finite dimension over `k`, and the dimension is at most `∑ A w + 1`. -/
theorem finrank_rrSpace_le (htr : Algebra.trdeg k K ≤ 1) {t : K} (ht : Transcendental k t)
    {A : PlaceOver k K → ℤ} (hA : (Function.support A).Finite) :
    FiniteDimensional k (rrSpace A) ∧
      Module.finrank k (rrSpace A) ≤ ((∑ᶠ w, A w) + 1).toNat := by
  classical
  obtain ⟨P₀, hP₁, hP₂, -, hres₀⟩ := exists_lt_one_of_transcendental htr ht
  obtain ⟨P, hres⟩ : ∃ P : PlaceOver k K,
      ∀ y, P.1 y ≤ 1 → ∃ c : k, P.1 (y - algebraMap k K c) < 1 :=
    ⟨⟨P₀, hP₁, hP₂⟩, hres₀⟩
  suffices h : ∀ n : ℕ, ∀ A : PlaceOver k K → ℤ, (Function.support A).Finite →
      (∑ᶠ w, A w) + 1 ≤ n → FiniteDimensional k (rrSpace A) ∧ Module.finrank k (rrSpace A) ≤ n from
    h _ A hA (by omega)
  intro n
  induction n with
  | zero =>
    intro A hA hn
    rw [rrSpace_eq_bot htr hA (by omega)]
    exact ⟨inferInstance, by simp⟩
  | succ n ih =>
    intro A hA hn
    have hS : (Function.support (Pi.single P (1 : ℤ))).Finite :=
      (Set.finite_singleton P).subset fun w hw => by
        by_contra h
        exact hw (Pi.single_eq_of_ne h 1)
    have hA' : (Function.support fun w => A w - Pi.single P (1 : ℤ) w).Finite :=
      (hA.union (Set.finite_singleton P)).subset fun w hw => by
        by_cases h : w = P
        · exact Or.inr h
        · refine Or.inl fun hAw => hw ?_
          show A w - Pi.single P (1 : ℤ) w = 0
          rw [Pi.single_eq_of_ne h, hAw, sub_zero]
    have hsum : ∑ᶠ w, (A w - Pi.single P (1 : ℤ) w) = (∑ᶠ w, A w) - 1 := by
      rw [finsum_sub_distrib (f := A) (g := Pi.single P (1 : ℤ)) hA hS,
        finsum_eq_single (Pi.single P (1 : ℤ)) P fun w hw => Pi.single_eq_of_ne hw 1,
        Pi.single_eq_same]
    obtain ⟨hfin, hrank⟩ := ih (fun w => A w - Pi.single P (1 : ℤ) w) hA' (by rw [hsum]; omega)
    haveI := hfin
    have hP : A P - Pi.single P (1 : ℤ) P = A P - 1 := by
      rw [Pi.single_eq_same]
    have hne : ∀ w, w ≠ P → A w - Pi.single P (1 : ℤ) w = A w := fun w hw => by
      rw [Pi.single_eq_of_ne hw, sub_zero]
    by_cases hex : ∃ x₀ ∈ rrSpace A, x₀ ∉ rrSpace fun w => A w - Pi.single P (1 : ℤ) w
    · obtain ⟨x₀, hx₀, hx₀'⟩ := hex
      have h0 : x₀ ≠ 0 := by
        rintro rfl
        exact hx₀' (Submodule.zero_mem _)
      have hsub : rrSpace A ≤ (rrSpace fun w => A w - Pi.single P (1 : ℤ) w) ⊔ k ∙ x₀ :=
        fun x hx => by
          obtain ⟨c, hc⟩ := exists_sub_smul_mem_rrSpace (P := P) (A := A)
            (A' := fun w => A w - Pi.single P (1 : ℤ) w) hres hP hne hx₀ hx₀' hx
          have h := Submodule.add_mem_sup hc
            (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self x₀))
          rwa [sub_add_cancel] at h
      refine ⟨Submodule.finiteDimensional_of_le hsub, ?_⟩
      calc Module.finrank k (rrSpace A)
          ≤ Module.finrank k ↥((rrSpace fun w => A w - Pi.single P (1 : ℤ) w) ⊔ k ∙ x₀) :=
            Submodule.finrank_mono hsub
        _ ≤ Module.finrank k (rrSpace fun w => A w - Pi.single P (1 : ℤ) w) +
              Module.finrank k (k ∙ x₀) :=
            Submodule.finrank_add_le_finrank_add_finrank _ _
        _ ≤ n + 1 := by
          rw [finrank_span_singleton h0]
          omega
    · have hle : rrSpace A ≤ rrSpace fun w => A w - Pi.single P (1 : ℤ) w :=
        fun x hx => Classical.byContradiction fun h => hex ⟨x, hx, h⟩
      exact ⟨Submodule.finiteDimensional_of_le hle,
        (Submodule.finrank_mono hle).trans (by omega)⟩

end FunctionField

end PlaceOver

end Valuation
