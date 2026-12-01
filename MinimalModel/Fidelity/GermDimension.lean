/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.GermDimension
import MinimalModel.Fidelity.GermComponents

/-!
# Fidelity: the dimension of a germ

Checks `MinimalModel/ForMathlib/GermDimension.lean` on two examples. It does not state S59
`KahlerThreefoldMMP`.

* The cross `z₀ z₁ = 0` in `ℂ{z₀, z₁}` has dimension one (`ringKrullDim_cross`). The
  minimal primes of `(z₀ z₁)` are the two axes `(z₀)` and `(z₁)` (`minimalPrimes_cross`), and
  each has dimension one (`ringKrullDim_axis`), so the maximum over the components is the
  dimension.
* The cusp `w ^ 2 = z ^ 3` in `ℂ{z, w}` has dimension one (`ringKrullDim_cusp`), and near the
  origin it is the closure of the points near which it is the graph of an analytic map of `z`
  (`cusp_subset_closure_graph`), so the Krull dimension is the dimension as a manifold at a dense
  set of points. The cusp is singular at the origin, so this is not a statement at the origin.
-/

open ConvergentPowerSeries Filter Topology

noncomputable section

/-- The ring `ℂ{z₀, z₁}` of convergent power series in two variables. -/
local notation "𝒪₂" => ConvergentPowerSeries (Fin 2) ℂ

/-- The ring `ℂ{z, w}` of convergent power series in two variables, split as `Fin 1 ⊕ Fin 1`. -/
local notation "𝒪₁₁" => ConvergentPowerSeries (Fin 1 ⊕ Fin 1) ℂ

namespace MinimalModel

/-- A nonzero series without constant term cuts `ℂ{z₀, z₁}` down to Krull dimension one. -/
theorem ringKrullDim_quotient_span_singleton_eq_one {σ : Type*} [Fintype σ]
    (hσ : Fintype.card σ = 2) {f : ConvergentPowerSeries σ ℂ} (hf0 : f ≠ 0)
    (hf : f ∈ IsLocalRing.maximalIdeal (ConvergentPowerSeries σ ℂ)) :
    ringKrullDim (ConvergentPowerSeries σ ℂ ⧸ Ideal.span {f}) = 1 := by
  have h := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hf0) hf
  rw [ringKrullDim_eq_card, hσ] at h
  generalize ringKrullDim (ConvergentPowerSeries σ ℂ ⧸ Ideal.span {f}) = d at h ⊢
  induction d using WithBot.recBotCoe with
  | bot => simp at h
  | coe e =>
    have h1 : e + 1 = 2 := WithBot.coe_injective h
    induction e using ENat.recTopCoe with
    | top => simp at h1
    | coe e =>
      have h2 : e + 1 = 2 := by exact_mod_cast h1
      obtain rfl : e = 1 := by omega
      rfl

/-! ## The cross `z₀ z₁ = 0` -/

theorem X_ne_zero (i : Fin 2) : (X i : 𝒪₂) ≠ 0 :=
  (prime_X i).ne_zero

/-- Each axis `zᵢ = 0` has dimension one. -/
theorem ringKrullDim_axis (i : Fin 2) :
    ringKrullDim (𝒪₂ ⧸ Ideal.span {(X i : 𝒪₂)}) = 1 :=
  ringKrullDim_quotient_span_singleton_eq_one (Fintype.card_fin 2) (X_ne_zero i)
    (X_mem_maximalIdeal i)

/-- The cross `z₀ z₁ = 0` has dimension one. -/
theorem ringKrullDim_cross :
    ringKrullDim (𝒪₂ ⧸
      vanishingIdeal (zeroSet fun _ : Unit => (X 0 * X 1 : 𝒪₂))) = 1 := by
  rw [ringKrullDim_quotient_vanishingIdeal_zeroSet, Set.range_const]
  exact ringKrullDim_quotient_span_singleton_eq_one (Fintype.card_fin 2)
    (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (Ideal.mul_mem_right _ _ (X_mem_maximalIdeal 0))

/-- The axis `(zᵢ)` is not contained in the other axis `(zⱼ)`: otherwise the zero set of `zⱼ`
would lie near the origin in that of `zᵢ`. -/
theorem X_not_mem_span_X {i j : Fin 2} (hij : i ≠ j) :
    (X i : 𝒪₂) ∉ Ideal.span {(X j : 𝒪₂)} := by
  intro h
  refine not_eventually_zeroSet_X_subset hij (eventually_zeroSet_subset_of_mem_radical fun _ => ?_)
  rw [Set.range_const]
  exact Ideal.le_radical h

/-- **The components of the cross.** The minimal primes of `(z₀ z₁)` are `(z₀)` and `(z₁)`. A
prime that contains `z₀ z₁` contains `z₀` or `z₁`, and neither axis contains the other. -/
theorem minimalPrimes_cross :
    (Ideal.span (Set.range fun _ : Unit => (X 0 * X 1 : 𝒪₂))).minimalPrimes =
      {Ideal.span {X 0}, Ideal.span {X 1}} := by
  rw [Set.range_const]
  have hprime : ∀ i : Fin 2, (Ideal.span {(X i : 𝒪₂)}).IsPrime :=
    fun i => (Ideal.span_singleton_prime (prime_X i).ne_zero).mpr (prime_X i)
  have hle : ∀ i : Fin 2, Ideal.span {(X 0 * X 1 : 𝒪₂)} ≤
      Ideal.span {X i} := fun i => by
    rw [Ideal.span_singleton_le_span_singleton]
    fin_cases i
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  have hmem : ∀ q : Ideal 𝒪₂, q.IsPrime →
      Ideal.span {(X 0 * X 1 : 𝒪₂)} ≤ q →
        ∃ i : Fin 2, Ideal.span {(X i : 𝒪₂)} ≤ q := fun q hq hIq => by
    rcases hq.mem_or_mem (hIq (Ideal.mem_span_singleton_self _)) with h | h
    · exact ⟨0, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)⟩
    · exact ⟨1, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)⟩
  have hmin : ∀ i : Fin 2, Ideal.span {(X i : 𝒪₂)} ∈
      (Ideal.span {(X 0 * X 1 : 𝒪₂)}).minimalPrimes := fun i => by
    refine ⟨⟨hprime i, hle i⟩, fun q ⟨hq, hIq⟩ hqi => ?_⟩
    obtain ⟨j, hj⟩ := hmem q hq hIq
    by_cases hij : j = i
    · exact hij ▸ hj
    · exact absurd (hqi (hj (Ideal.mem_span_singleton_self _))) (X_not_mem_span_X hij)
  ext q
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨i, hi⟩ := hmem q hq.1.1 hq.1.2
    have hqi : q = Ideal.span {X i} := le_antisymm (hq.2 ⟨hprime i, hle i⟩ hi) hi
    fin_cases i
    · exact Or.inl hqi
    · exact Or.inr hqi
  · rcases hq with rfl | rfl
    · exact hmin 0
    · exact hmin 1

/-- The dimension of the cross is the maximum over its two components, each of dimension one. -/
theorem ringKrullDim_cross_components :
    ∀ p ∈ (Ideal.span (Set.range fun _ : Unit =>
      (X 0 * X 1 : 𝒪₂))).minimalPrimes,
      ringKrullDim (𝒪₂ ⧸ p) = 1 := by
  rw [minimalPrimes_cross]
  rintro p (rfl | rfl)
  · exact ringKrullDim_axis 0
  · exact ringKrullDim_axis 1

/-! ## The cusp -/

/-- The cusp `w ^ 2 = z ^ 3` has dimension one: `z` is a Noether normalization of the cusp ideal. -/
theorem ringKrullDim_cusp :
    ringKrullDim (𝒪₁₁ ⧸ vanishingIdeal (zeroSet fun _ : Unit =>
      (X (Sum.inr 0) ^ 2 - X (Sum.inl 0) ^ 3 : 𝒪₁₁))) = 1 := by
  rw [ringKrullDim_quotient_vanishingIdeal_zeroSet, Set.range_const, ← evalInl_cuspPoly]
  exact_mod_cast isNoetherNormalization_cuspIdeal.ringKrullDim_quotient

/-- Near the origin, the cusp is the closure of the points near which it is the graph of an analytic
function of `z`, over a neighbourhood of `z` in `ℂ`. -/
theorem cusp_subset_closure_graph :
    ∃ (U : Set (Fin 1 → ℂ)) (W : Set (Fin 1 → ℂ)) (V : Set (Fin 1 ⊕ Fin 1 → ℂ)),
      IsOpen U ∧ 0 ∈ U ∧ IsOpen W ∧ 0 ∈ W ∧ IsGermRep cuspIdeal U W V ∧
      V ⊆ closure {z ∈ V | ∃ φ : (Fin 1 → ℂ) → Fin 1 → ℂ,
        AnalyticAt ℂ φ (z ∘ Sum.inl) ∧ ∀ᶠ z' in 𝓝 z, z' ∈ V ↔ z' ∘ Sum.inr = φ (z' ∘ Sum.inl)} :=
  have : cuspIdeal.IsPrime := isPrime_cuspIdeal
  (ringKrullDim_eq_and_dense_graph isNoetherNormalization_cuspIdeal).2

end MinimalModel

end
