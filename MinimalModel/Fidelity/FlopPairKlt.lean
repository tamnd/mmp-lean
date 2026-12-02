/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.FlopStep
import MinimalModel.Fidelity.FlopSpaceKlt
import MinimalModel.Fidelity.LogLc

/-!
# The pairs of the flop are klt

This file shows that the two pairs `(X, ¾ D₂ + ¾ D₄)` and `(X, ¾ D₁ + ¾ D₃)` of the flop of `MinimalModel/Fidelity/FlopStep.lean` are klt. With this, the flop is an instance of the hypotheses of S30 (`KltFlips`), and the flop `(X, ¾ D₁ + ¾ D₃)` with `g = f ≫ τ` is an instance of its conclusion.

The method is the klt criterion of `MinimalModel/Fidelity/LogLc.lean` (`Pair.isKlt_of_kltGeneratedAt`). The threefold `X` is smooth, each torus divisor `Dₓ` is a coordinate plane `Tₗ = 0` of each chart that meets it, and the boundary has coefficients `¾ < 1`.

* On the chart `c`, the form `dT₀ ∧ dT₁ ∧ dT₂` of the chart `0` is `u` times the form of the chart `c`, and the canonical divisor `K = -3 D₃ - 3 D₄` is the divisor of `u` on the chart (`MinimalModel.exists_flopSpaceCanonical_factor`). This collects the six cases of `MinimalModel/Fidelity/FlopSpaceKlt.lean`.
* On the chart `c`, the boundary `¾ Dₐ + ¾ D_b` is `∑ δₗ div(Tₗ)` with `δₗ = ¾` when the plane `Tₗ = 0` is `Dₐ` or `D_b`, and `δₗ = 0` otherwise (`MinimalModel.flopBoundary_apply_divisor`).
* So the condition `Pair.IsKltGeneratedAt` holds at each point, with the coordinates of a chart through the point (`MinimalModel.flopPair_isKltGeneratedAt`). The coefficients of the boundary are at most `¾` (`MinimalModel.flopBoundary_lt_one`), and `X` has the Hartogs property at each point. So the pairs are klt (`MinimalModel.flopPairA_isKlt`, `MinimalModel.flopPairB_isKlt`).
* F4 for S30: the flop satisfies the hypotheses of `KltFlips` (`MinimalModel.flopPairModelA_kltFlips_hyp`), and the flop `(X, ¾ D₁ + ¾ D₃)` satisfies its conclusion (`MinimalModel.flopPairModelA_kltFlips_concl`).
-/

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The canonical divisor on the charts -/

section Factor

/-- On the chart `0` the factor is `u = 1`. -/
theorem flopSpaceCanonical_K_divisor_zero (Q : PrimeDivisor (affineSpace k 3)) :
    (flopSpaceCanonical k).K ((flopSpaceChart k 0).divisor Q) =
      ordAt (1 : FF (flopSpace k)) ((flopSpaceChart k 0).divisor Q) := by
  rw [ordAt_one, flopSpaceCanonical_K_apply,
    Finsupp.single_eq_of_ne' (flopTorusPrime_ne_divisor (Or.inl rfl) Q),
    Finsupp.single_eq_of_ne' (flopTorusPrime_ne_divisor (Or.inr rfl) Q)]
  all_goals ring

/-- On the chart `1` the factor is `u = S₂⁻³`. -/
theorem flopSpaceCanonical_K_divisor_one (Q : PrimeDivisor (affineSpace k 3)) :
    (flopSpaceCanonical k).K ((flopSpaceChart k 1).divisor Q) =
      ordAt (((flopSpaceChart k 1).coord 2)⁻¹ ^ 3) ((flopSpaceChart k 1).divisor Q) := by
  rw [flopSpaceCanonical_K_apply, single_flopTorusPrime_divisor 1 2 3 rfl Q,
    single_flopTorusPrime_divisor_eq_zero 1 4 (by decide) Q, ordAt_flopCoord_inv_pow]
  all_goals ring

/-- On the chart `2` the factor is `u = -R₂⁻³`. -/
theorem flopSpaceCanonical_K_divisor_two (Q : PrimeDivisor (affineSpace k 3)) :
    (flopSpaceCanonical k).K ((flopSpaceChart k 2).divisor Q) =
      ordAt (-((flopSpaceChart k 2).coord 2)⁻¹ ^ 3) ((flopSpaceChart k 2).divisor Q) := by
  have hi := flopCoord_inv_pow_ne_zero (k := k) 2 2
  rw [flopSpaceCanonical_K_apply, single_flopTorusPrime_divisor_eq_zero 2 3 (by decide) Q,
    single_flopTorusPrime_divisor 2 2 4 rfl Q, ordAt_neg_flop hi, ordAt_flopCoord_inv_pow]
  all_goals ring

/-- On the chart `3` the factor is `u = W₁⁻³ W₂⁻³`. -/
theorem flopSpaceCanonical_K_divisor_three (Q : PrimeDivisor (affineSpace k 3)) :
    (flopSpaceCanonical k).K ((flopSpaceChart k 3).divisor Q) =
      ordAt (((flopSpaceChart k 3).coord 1)⁻¹ ^ 3 * ((flopSpaceChart k 3).coord 2)⁻¹ ^ 3)
        ((flopSpaceChart k 3).divisor Q) := by
  have h1 := flopCoord_inv_pow_ne_zero (k := k) 3 1
  have h2 := flopCoord_inv_pow_ne_zero (k := k) 3 2
  rw [flopSpaceCanonical_K_apply, single_flopTorusPrime_divisor 3 1 3 rfl Q,
    single_flopTorusPrime_divisor 3 2 4 rfl Q, ordAt_mul h1 h2, ordAt_flopCoord_inv_pow,
    ordAt_flopCoord_inv_pow]

/-- On the chart `4` the factor is `u = -V₂⁻³`. -/
theorem flopSpaceCanonical_K_divisor_four (Q : PrimeDivisor (affineSpace k 3)) :
    (flopSpaceCanonical k).K ((flopSpaceChart k 4).divisor Q) =
      ordAt (-((flopSpaceChart k 4).coord 2)⁻¹ ^ 3) ((flopSpaceChart k 4).divisor Q) := by
  have hi := flopCoord_inv_pow_ne_zero (k := k) 4 2
  rw [flopSpaceCanonical_K_apply, single_flopTorusPrime_divisor_eq_zero 4 3 (by decide) Q,
    single_flopTorusPrime_divisor 4 2 4 rfl Q, ordAt_neg_flop hi, ordAt_flopCoord_inv_pow]
  all_goals ring

/-- On the chart `5` the factor is `u = -U₁⁻³ U₂⁻³`. -/
theorem flopSpaceCanonical_K_divisor_five (Q : PrimeDivisor (affineSpace k 3)) :
    (flopSpaceCanonical k).K ((flopSpaceChart k 5).divisor Q) =
      ordAt (-(((flopSpaceChart k 5).coord 1)⁻¹ ^ 3 * ((flopSpaceChart k 5).coord 2)⁻¹ ^ 3))
        ((flopSpaceChart k 5).divisor Q) := by
  have h1 := flopCoord_inv_pow_ne_zero (k := k) 5 1
  have h2 := flopCoord_inv_pow_ne_zero (k := k) 5 2
  rw [flopSpaceCanonical_K_apply, single_flopTorusPrime_divisor 5 1 3 rfl Q,
    single_flopTorusPrime_divisor 5 2 4 rfl Q, ordAt_neg_flop (mul_ne_zero h1 h2),
    ordAt_mul h1 h2, ordAt_flopCoord_inv_pow, ordAt_flopCoord_inv_pow]

/-- On each chart `c`, the form `dT₀ ∧ dT₁ ∧ dT₂` of the chart `0` is `u` times the form of the chart `c`, and the canonical divisor is the divisor of `u` on the chart. -/
theorem exists_flopSpaceCanonical_factor (c : Fin 6) :
    ∃ u : FF (flopSpace k), u ≠ 0 ∧
      (flopSpaceChart k 0).form (flopSpace_dim k) = u • (flopSpaceChart k c).form (flopSpace_dim k) ∧
      ∀ Q : PrimeDivisor (affineSpace k 3), (flopSpaceCanonical k).K ((flopSpaceChart k c).divisor Q) =
        ordAt u ((flopSpaceChart k c).divisor Q) := by
  fin_cases c
  · exact ⟨1, one_ne_zero, (one_smul _ _).symm, flopSpaceCanonical_K_divisor_zero⟩
  · exact ⟨_, flopCoord_inv_pow_ne_zero 1 2, flopForm_zero_eq_one, flopSpaceCanonical_K_divisor_one⟩
  · exact ⟨_, neg_ne_zero.mpr (flopCoord_inv_pow_ne_zero 2 2), flopForm_zero_eq_two,
      flopSpaceCanonical_K_divisor_two⟩
  · exact ⟨_, mul_ne_zero (flopCoord_inv_pow_ne_zero 3 1) (flopCoord_inv_pow_ne_zero 3 2),
      flopForm_zero_eq_three, flopSpaceCanonical_K_divisor_three⟩
  · exact ⟨_, neg_ne_zero.mpr (flopCoord_inv_pow_ne_zero 4 2), flopForm_zero_eq_four,
      flopSpaceCanonical_K_divisor_four⟩
  · exact ⟨_, neg_ne_zero.mpr (mul_ne_zero (flopCoord_inv_pow_ne_zero 5 1)
      (flopCoord_inv_pow_ne_zero 5 2)), flopForm_zero_eq_five, flopSpaceCanonical_K_divisor_five⟩

end Factor

/-! ## The boundary on the charts -/

section Boundary

/-- The coefficient of `r Dₓ` at a prime divisor of the chart `c` is the sum of `r` times the coefficients of the planes `Tₗ = 0` that are `Dₓ`. -/
theorem single_real_flopTorusPrime_divisor (c : Fin 6) (x : Fin 5) (r : ℝ)
    (Q : PrimeDivisor (affineSpace k 3)) :
    Finsupp.single (flopTorusPrime k x) r ((flopSpaceChart k c).divisor Q) =
      ∑ l : Fin 3, (if flopIdx c l = x then r else 0) *
        ((Finsupp.single (AffSpace.coordDivisor k 3 l) (1 : ℤ) Q : ℤ) : ℝ) := by
  have h : Finsupp.single (flopTorusPrime k x) r ((flopSpaceChart k c).divisor Q) =
      r * ((Finsupp.single (flopTorusPrime k x) (1 : ℤ) ((flopSpaceChart k c).divisor Q) : ℤ) : ℝ) := by
    classical
    rw [Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp
  rw [h, single_flopTorusPrime_apply, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

/-- On the chart `c`, the boundary `¾ Dₐ + ¾ D_b` is `∑ δₗ div(Tₗ)`, with `δₗ = ¾` when the plane `Tₗ = 0` is `Dₐ` or `D_b`, and `δₗ = 0` otherwise. -/
theorem flopBoundary_apply_divisor {a b : Fin 5} (hab : a ≠ b) (c : Fin 6)
    (Q : PrimeDivisor (affineSpace k 3)) :
    (Finsupp.single (flopTorusPrime k a) (3 / 4 : ℝ) + Finsupp.single (flopTorusPrime k b) (3 / 4) :
        PrimeDivisor (flopSpace k) →₀ ℝ) ((flopSpaceChart k c).divisor Q) =
      ∑ l : Fin 3, (if flopIdx c l = a ∨ flopIdx c l = b then (3 / 4 : ℝ) else 0) *
        ((Finsupp.single (AffSpace.coordDivisor k 3 l) (1 : ℤ) Q : ℤ) : ℝ) := by
  rw [Finsupp.add_apply, single_real_flopTorusPrime_divisor, single_real_flopTorusPrime_divisor,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h1 : flopIdx c l = a
  · have h2 : ¬flopIdx c l = b := fun h2 => hab (h1.symm.trans h2)
    rw [if_pos h1, if_neg h2, if_pos (Or.inl h1)]
    ring
  · by_cases h2 : flopIdx c l = b
    · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2)]
      ring
    · rw [if_neg h1, if_neg h2, if_neg (not_or.mpr ⟨h1, h2⟩)]
      ring

/-- The coefficients of the boundary `¾ Dₐ + ¾ D_b` are less than one. -/
theorem flopBoundary_lt_one {a b : Fin 5} (hab : a ≠ b) (P : PrimeDivisor (flopSpace k)) :
    (Finsupp.single (flopTorusPrime k a) (3 / 4 : ℝ) +
      Finsupp.single (flopTorusPrime k b) (3 / 4) : PrimeDivisor (flopSpace k) →₀ ℝ) P < 1 := by
  classical
  rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with h1 h2
  · exact absurd (flopTorusPrime_injective (h1.trans h2.symm)) hab
  all_goals norm_num

end Boundary

/-! ## The klt criterion on the charts -/

section Klt

/-- Let the canonical divisor of `P` be `K = -3 D₃ - 3 D₄`. On the chart `c`, let the form `dT₀ ∧ dT₁ ∧ dT₂` be `u` times the form of the chart, with `K` the divisor of `u`, and let the boundary be `∑ δₗ div(Tₗ)` with `δₗ < 1`. Then the condition `IsKltGeneratedAt` holds at each point of the chart, with the coordinates `Tₗ`. -/
theorem flopPair_isKltGeneratedAt_of_chart {P : Pair (flopSpace k)}
    (hK : P.K = flopSpaceCanonical k) {c : Fin 6} {u : FF (flopSpace k)} (hu : u ≠ 0)
    (hω : (flopSpaceChart k 0).form (flopSpace_dim k) = u • (flopSpaceChart k c).form (flopSpace_dim k))
    (huK : ∀ Q : PrimeDivisor (affineSpace k 3),
      (flopSpaceCanonical k).K ((flopSpaceChart k c).divisor Q) =
        ordAt u ((flopSpaceChart k c).divisor Q))
    {δ : Fin 3 → ℝ} (hδ : ∀ l, δ l < 1)
    (hΔ : ∀ Q : PrimeDivisor (affineSpace k 3), P.Δ ((flopSpaceChart k c).divisor Q) =
      ∑ l : Fin 3, δ l * ((Finsupp.single (AffSpace.coordDivisor k 3 l) (1 : ℤ) Q : ℤ) : ℝ))
    {x : (flopSpace k).toScheme} (hx : x ∈ Set.range (flopSpaceChart k c).hom) :
    P.IsKltGeneratedAt x := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨u, hu, fun i => (flopSpaceChart k c).coord (finCongr (flopSpace_dim k) i),
    fun i => flopCoord_ne_zero c _, fun i => (flopSpaceChart k c).coord_mem _ y,
    fun i => δ (finCongr (flopSpace_dim k) i), fun i => hδ _, ?_, fun Q hQ => ?_⟩
  · rw [hK]
    exact hω
  · obtain ⟨Q', rfl⟩ := (flopSpaceChart k c).exists_eq_divisor
      (hQ.mem_open (flopSpaceChart k c).hom.isOpenEmbedding.isOpen_range ⟨y, rfl⟩)
    have hs : ∑ i : Fin (flopSpace k).dim, δ (finCongr (flopSpace_dim k) i) *
        ((ordAt ((flopSpaceChart k c).coord (finCongr (flopSpace_dim k) i))
          ((flopSpaceChart k c).divisor Q') : ℤ) : ℝ) =
        ∑ l : Fin 3, δ l * ((ordAt ((flopSpaceChart k c).coord l)
          ((flopSpaceChart k c).divisor Q') : ℤ) : ℝ) :=
      Equiv.sum_comp (finCongr (flopSpace_dim k)) fun l => δ l *
        ((ordAt ((flopSpaceChart k c).coord l) ((flopSpaceChart k c).divisor Q') : ℤ) : ℝ)
    rw [hs, Pair.KΔ, hK, Finsupp.add_apply, hΔ, Divisor.toReal, Finsupp.mapRange_apply, huK]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [ordAt_flopCoord_divisor]

/-- Let the pair `P` have the canonical divisor `K = -3 D₃ - 3 D₄` and the boundary `¾ Dₐ + ¾ D_b`. Then the condition `IsKltGeneratedAt` holds at each point. -/
theorem flopPair_isKltGeneratedAt {P : Pair (flopSpace k)} (hK : P.K = flopSpaceCanonical k)
    {a b : Fin 5} (hab : a ≠ b)
    (hΔ : P.Δ = Finsupp.single (flopTorusPrime k a) (3 / 4) + Finsupp.single (flopTorusPrime k b) (3 / 4))
    (x : (flopSpace k).toScheme) : P.IsKltGeneratedAt x := by
  obtain ⟨c, hc⟩ := exists_mem_range_flopSpaceChart k x
  obtain ⟨u, hu, hω, huK⟩ := exists_flopSpaceCanonical_factor (k := k) c
  refine flopPair_isKltGeneratedAt_of_chart hK hu hω huK
    (δ := fun l => if flopIdx c l = a ∨ flopIdx c l = b then (3 / 4 : ℝ) else 0)
    (fun l => by split_ifs <;> norm_num) (fun Q => ?_) hc
  rw [hΔ]
  exact flopBoundary_apply_divisor hab c Q

/-- Let the pair `P` have the canonical divisor `K = -3 D₃ - 3 D₄` and the boundary `¾ Dₐ + ¾ D_b`. Then `P` is klt. -/
theorem flopPair_isKlt {P : Pair (flopSpace k)} (hK : P.K = flopSpaceCanonical k)
    {a b : Fin 5} (hab : a ≠ b)
    (hΔ : P.Δ = Finsupp.single (flopTorusPrime k a) (3 / 4) + Finsupp.single (flopTorusPrime k b) (3 / 4)) :
    IsKlt P :=
  P.isKlt_of_kltGeneratedAt (fun Q => by rw [hΔ]; exact flopBoundary_lt_one hab Q)
    (flopPair_isKltGeneratedAt hK hab hΔ) (isHartogsAt_flopSpace k)

/-- The source `(X, ¾ D₂ + ¾ D₄)` of the flop is klt. -/
theorem flopPairA_isKlt : IsKlt (flopPairA k) :=
  flopPair_isKlt (P := flopPairA k) rfl (a := 2) (b := 4) (by decide) rfl

/-- The target `(X, ¾ D₁ + ¾ D₃)` of the flop is klt. -/
theorem flopPairB_isKlt : IsKlt (flopPairB k) :=
  flopPair_isKlt (P := flopPairB k) rfl (a := 1) (b := 3) (by decide) rfl

end Klt

/-! ## F4 for S30 -/

section KltFlips

variable [CharZero k]

/-- F4 for S30: let `k` have characteristic zero. The flop satisfies the hypotheses of `KltFlips`. The pair `(X, ¾ D₂ + ¾ D₄)` is klt, and its contraction `f` to the cone `Z` is a flipping contraction: a small extremal contraction over `k` to a projective variety, with `-(K + Δ)` ample over `Z`. -/
theorem flopPairModelA_kltFlips_hyp :
    IsKlt (flopPairModelA k).P ∧
      (flopStepData k).f ≫ (flopStepData k).Z.str = (flopPairModelA k).X.str ∧
      IsProjective (flopStepData k).Z ∧ IsContraction (flopStepData k).f ∧
      IsSmallHom (flopStepData k).f ∧
      IsExtremalContraction (flopPairModelA k).I (flopStepData k).f ∧
      IsRAmpleOver (-(flopPairModelA k).P.KΔ) (flopStepData k).f :=
  ⟨flopPairA_isKlt, (flopStepData k).over_f, isProjective_flopBase,
    (flopStepData k).contraction_f, isSmallHom_flopContraction, (flopStepData k).extremal,
    (flopStepData k).negative⟩

/-- F4 for S30: let `k` have characteristic zero. The flop satisfies the conclusion of `KltFlips`, with the klt pair `(X, ¾ D₁ + ¾ D₃)` and `g = f ≫ τ`. -/
theorem flopPairModelA_kltFlips_concl :
    IsKlt (flopPairModelB k).P ∧
      ∃ (B : PairModel k) (g : B.X.toScheme ⟶ (flopStepData k).Z.toScheme),
        g ≫ (flopStepData k).Z.str = B.X.str ∧ IsContraction g ∧ IsSmallHom g ∧
          IsRAmpleOver B.P.KΔ g ∧ IsStrictTransform (flopPairModelA k) B (flopStepData k).f g :=
  ⟨flopPairB_isKlt, flopPairModelB k, (flopStepData k).g, (flopStepData k).over_g,
    (flopStepData k).contraction_g, (flopStepData k).small_g, (flopStepData k).positive,
    (flopStepData k).strict⟩

end KltFlips

end MinimalModel
