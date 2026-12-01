/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.GermComponents
import MinimalModel.Fidelity.GermPrimitive

/-!
# Fidelity: the irreducible components of a germ

Checks `MinimalModel/ForMathlib/GermComponents.lean` on two examples. It does not state S59
`KahlerThreefoldMMP`.

* The cross `z₀ z₁ = 0` in `ℂ{z₀, z₁}` is near the origin the union of the two axes
  (`eventually_mem_zeroSet_cross_iff`). Each axis is an irreducible germ (`isIrreducibleGerm_X`),
  and neither axis lies in the other near the origin (`not_eventually_zeroSet_X_subset`). So the
  cross is not irreducible (`not_isIrreducibleGerm_cross`) and has two components.
* The cusp `w ^ 2 = z ^ 3` in `ℂ{z, w}` is an irreducible germ (`isIrreducibleGerm_cusp`), since
  the cusp ideal is prime. The germ is singular, so irreducibility is not smoothness.
-/

open ConvergentPowerSeries Polynomial Filter Topology
open MvPowerSeries (sumAt)

noncomputable section

namespace MinimalModel

/-! ## The cross `z₀ z₁ = 0` -/

/-- A property that holds near the origin of `ℂ²` holds at a point `t eᵢ` of a coordinate axis with
`t ≠ 0`. -/
theorem exists_single_of_eventually {P : (Fin 2 → ℂ) → Prop} (h : ∀ᶠ z in 𝓝 0, P z) (i : Fin 2) :
    ∃ t : ℂ, t ≠ 0 ∧ P (Pi.single i t) := by
  have hc : Tendsto (fun t : ℂ => (Pi.single i t : Fin 2 → ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous fun t : ℂ => (Pi.single i t : Fin 2 → ℂ) :=
      continuous_pi fun j => by
        by_cases hj : j = i
        · subst hj
          simp only [Pi.single_eq_same]
          exact continuous_id
        · simpa [Pi.single_apply, hj] using continuous_const
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((hc.eventually h).and self_mem_nhdsWithin).exists
  exact ⟨t, ht0, ht⟩

/-- The coordinate `zᵢ` is a prime of `ℂ{z₀, z₁}`. -/
theorem prime_X (i : Fin 2) : Prime (X i : ConvergentPowerSeries (Fin 2) ℂ) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (irreducible_of_coeff_single_ne_zero (i := i) (by simp [ConvergentPowerSeries.coe_X])
      (by simp [ConvergentPowerSeries.coe_X]))

/-- Each coordinate axis `zᵢ = 0` is an irreducible germ, since `(zᵢ)` is prime. -/
theorem isIrreducibleGerm_X (i : Fin 2) :
    IsIrreducibleGerm fun _ : Unit => (X i : ConvergentPowerSeries (Fin 2) ℂ) := by
  have : (Ideal.span {(X i : ConvergentPowerSeries (Fin 2) ℂ)}).IsPrime :=
    (Ideal.span_singleton_prime (prime_X i).ne_zero).mpr (prime_X i)
  exact isIrreducibleGerm_of_isPrime (by rw [Set.range_const])

/-- Near the origin, the cross `z₀ z₁ = 0` is the union of the two axes. -/
theorem eventually_mem_zeroSet_cross_iff :
    ∀ᶠ z in 𝓝 0, z ∈ zeroSet (fun _ : Unit => (X 0 * X 1 : ConvergentPowerSeries (Fin 2) ℂ)) ↔
      z ∈ zeroSet (fun _ : Unit => (X 0 : ConvergentPowerSeries (Fin 2) ℂ)) ∨
        z ∈ zeroSet (fun _ : Unit => (X 1 : ConvergentPowerSeries (Fin 2) ℂ)) := by
  filter_upwards [eventually_sumAt_mul (X 0 : ConvergentPowerSeries (Fin 2) ℂ) (X 1)] with z hz
  simp only [zeroSet, Set.mem_ofPred_eq, forall_const, hz, sumAt_X', mul_eq_zero]

/-- Neither axis lies in the other near the origin: the point `t eᵢ` with `t ≠ 0` is on the axis
`zⱼ = 0` but not on `zᵢ = 0`. -/
theorem not_eventually_zeroSet_X_subset {i j : Fin 2} (hij : i ≠ j) :
    ¬ ∀ᶠ z in 𝓝 0, z ∈ zeroSet (fun _ : Unit => (X j : ConvergentPowerSeries (Fin 2) ℂ)) →
      z ∈ zeroSet (fun _ : Unit => (X i : ConvergentPowerSeries (Fin 2) ℂ)) := by
  intro h
  obtain ⟨t, ht, hP⟩ := exists_single_of_eventually h i
  simp only [zeroSet, Set.mem_ofPred_eq, forall_const, sumAt_X'] at hP
  exact ht (by simpa using hP (by simp [hij.symm]))

/-- The cross `z₀ z₁ = 0` is not an irreducible germ: it lies in the union of the two axes but in
neither of them. -/
theorem not_isIrreducibleGerm_cross :
    ¬ IsIrreducibleGerm fun _ : Unit => (X 0 * X 1 : ConvergentPowerSeries (Fin 2) ℂ) := by
  rintro ⟨-, H⟩
  have hU := eventually_mem_zeroSet_cross_iff.mono fun z hz => hz.mp
  rcases H _ _ hU with h | h
  · refine not_eventually_zeroSet_X_subset (i := 0) (j := 1) (by decide) ?_
    filter_upwards [h, eventually_mem_zeroSet_cross_iff] with z h1 h2 hz
    exact h1 (h2.mpr (Or.inr hz))
  · refine not_eventually_zeroSet_X_subset (i := 1) (j := 0) (by decide) ?_
    filter_upwards [h, eventually_mem_zeroSet_cross_iff] with z h1 h2 hz
    exact h1 (h2.mpr (Or.inl hz))

/-! ## The cusp -/

/-- The cusp `w ^ 2 = z ^ 3` is an irreducible germ, since the cusp ideal is prime. -/
theorem isIrreducibleGerm_cusp :
    IsIrreducibleGerm fun _ : Unit =>
      (X (Sum.inr 0) ^ 2 - X (Sum.inl 0) ^ 3 : ConvergentPowerSeries (Fin 1 ⊕ Fin 1) ℂ) := by
  rw [isIrreducibleGerm_iff, Set.range_const, ← evalInl_cuspPoly]
  change cuspIdeal.radical.IsPrime
  rw [isPrime_cuspIdeal.radical]
  exact isPrime_cuspIdeal

end MinimalModel

end
