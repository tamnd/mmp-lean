/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectiveLineF2
import MinimalModel.Fidelity.ProjectiveLinePrincipal
import MinimalModel.Fidelity.TerminationLowDim

/-!
# Fidelity: the checks F2, F3 and F4 of S21, S23 and S24

Checks F2, F3 and F4 of spec 06.3 for the statements S21 (`TerminationPseffLc4`), S23 (`TerminationScalingBig`) and S24 (`TerminationBigLe5`) of milestone S1. The main model is the projective line with three points of coefficient `⅘`, over an algebraically closed field `k` of characteristic zero.

* The pair `(ℙ¹, ⅘ [∞] + ⅘ [0] + ⅘ [1])` (`threePointPair`) is klt, since its coefficients are `⅘ < 1` (`threePointPair_isKlt`). Its boundary has degree `12/5` and `K + Δ` has degree `2/5`. The differences `[r] - [∞]` are principal, so `Δ` is `ℝ`-linearly equivalent to `12/5 [∞]` and `K + Δ` to `2/5 [∞]`. So `Δ` and `K + Δ` are big, and `K + Δ` is pseudo-effective and nef (`threePointPair_isBig_Δ`, `threePointPair_isBig_KΔ`, `threePointPair_isPseudoEffective`, `threePointModel_isNef_KΔ`).
* No step starts at a model whose only curve is its generic point (`not_isMMPStep_of_forall_eq_genericPoint`): the contraction is an isomorphism over a nonempty open set `U`, so the generic point is over `U`, and the contraction sends the generic point and a closed point to the same point. So no step starts at the model of `ℙ¹` (`not_isMMPStep_threePointModel`).
* F2 for S23 and S24: the model of `ℙ¹` with `C = 0` meets all the hypotheses of S23 and its conclusion (`threePointModel_terminationScalingBig`). It has dimension `1 ≤ 5`, it is klt, `K + Δ` is big, `K + Δ` is pseudo-effective with `Δ` big, and it has no infinite program, so it is an instance of S24 (`threePointModel_terminationBigLe5`).
* F2 for S21, partial: the model of `ℙ¹` is lc, `K + Δ` is pseudo-effective and it has no infinite sequence of flips, but it has dimension 1 (`threePointModel_pseffLc`). The model `(ℙ⁴, 0)` has dimension 4, it is lc and it has no infinite sequence of flips, but `K = -5 H` is not pseudo-effective (`projectiveSpacePairModel_lc4_noFlips`). An lc pair of dimension 4 with `K + Δ` pseudo-effective is not in Lean, so the check F2 of S21 is not done.
* F3: S20 in dimension 4 implies S21 (`termination_four_terminationPseffLc4`). S25 in each dimension implies S23, because a step with scaling is a step (`terminationScalingBig_of_terminationBig`), and S25 in each dimension at most 5 implies S24 (`terminationBigLe5_of_terminationBig`). With "some program is finite" in place of "each sequence is finite", S21 and S24 hold with the program of length zero (`terminationPseffLc4SomeProgram`, `terminationBigLe5SomeProgram`). A pair with a coefficient above `1` is not klt (`not_isKlt_of_one_lt`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## Steps with scaling and klt pairs -/

section General

/-- A step with scaling is a step of the program. -/
theorem IsScalingStep.isMMPStep {A B : PairModel k} {C : Divisor ℝ A.X} {C' : Divisor ℝ B.X}
    (h : IsScalingStep A B C C') : IsMMPStep A B :=
  let ⟨s, _⟩ := h; ⟨s⟩

/-- F3 for S23 and S24: a pair with a coefficient of `Δ` above `1` is not klt. -/
theorem not_isKlt_of_one_lt {X : NormalVariety k} {P : Pair X} {Q : PrimeDivisor X}
    (hQ : 1 < P.Δ Q) : ¬ IsKlt P :=
  fun h => absurd (h.1 Q) (not_lt.mpr hQ.le)

/-- Let `A` be a model whose only curve is its generic point. Then no step of a program starts at `A`. The contraction `f` of a step is an isomorphism over a nonempty open set `U`, so some point is over `U`, and the generic point, which is the contracted curve, is over `U`. The contraction sends the curve and a closed point of its closure to the same point of `U`, which is a contradiction. -/
theorem not_isMMPStep_of_forall_eq_genericPoint {A B : PairModel k}
    (h : ∀ C : Curve A.X, C.1 = genericPoint A.X.toScheme) : ¬ IsMMPStep A B := by
  rintro ⟨s⟩
  obtain ⟨C₀, hC₀, -⟩ := s.extremal
  obtain ⟨U, ⟨z, hz⟩, hUi⟩ := s.birational_f
  haveI := hUi
  obtain ⟨x, hx⟩ : ∃ x, x ∈ s.f ⁻¹ᵁ U := ⟨_, ((inv (s.f ∣_ U)).base ⟨z, hz⟩).2⟩
  have hC : C₀.1 ∈ s.f ⁻¹ᵁ U := by
    rw [h C₀]
    exact (genericPoint_specializes x).mem_open (s.f ⁻¹ᵁ U).isOpen hx
  have hzU : s.f.base C₀.1 ∈ U := hC
  -- a point of the closure of `C₀`
  have hmin : ¬ IsMin C₀.1 := by
    rw [← height_eq_zero, C₀.2]
    exact one_ne_zero
  obtain ⟨p, hp⟩ := not_isMin_iff.mp hmin
  have hpz : s.f.base p = s.f.base C₀.1 := by
    have h1 : s.f.base C₀.1 ⤳ s.f.base p := hp.le.map s.f.continuous
    rw [specializes_iff_mem_closure, hC₀.closure_eq] at h1
    exact h1
  have hpU : s.f.base p ∈ U := hpz ▸ hzU
  have h2 := (s.f ∣_ U).isOpenEmbedding.injective (a₁ := ⟨p, hpU⟩) (a₂ := ⟨C₀.1, hzU⟩)
    (Subtype.ext ((morphismRestrict_base_coe s.f U ⟨p, hpU⟩).trans
      (hpz.trans (morphismRestrict_base_coe s.f U ⟨C₀.1, hzU⟩).symm)))
  exact hp.ne (congrArg Subtype.val h2)

end General

/-! ## The projective line with three points -/

section ThreePoints

/-- The points `0` and `1` of the affine line are distinct prime divisors. -/
theorem pointDivisor_zero_ne_one : pointDivisor (0 : k) ≠ pointDivisor 1 := by
  intro h
  have h1 : (toPrime (pointAt (0 : k))).asIdeal = (toPrime (pointAt (1 : k))).asIdeal :=
    congrArg (fun Q : PrimeDivisor (affineLine k) => (toPrime Q.1).asIdeal) h
  rw [toPrime_pointAt, toPrime_pointAt] at h1
  have h2 : Polynomial.X - Polynomial.C (1 : k) ∈ Ideal.span {Polynomial.X - Polynomial.C (0 : k)} := by
    rw [h1]
    exact Ideal.mem_span_singleton_self _
  rw [Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot] at h2
  simp at h2

/-- The point `r` of the chart `0` of `ℙ¹` as a prime divisor `[r]`. -/
def p1Point (r : k) : PrimeDivisor (projectiveLine k) := chartDivisor 0 (pointDivisor r)

/-- `[∞] ≠ [r]`. -/
theorem infinity_ne_p1Point (r : k) : infinity k ≠ p1Point r := infinity_ne_chartDivisor_zero _

/-- `[0] ≠ [1]`. -/
theorem p1Point_zero_ne_one : p1Point (0 : k) ≠ p1Point 1 :=
  (chartDivisor_injective 0).ne pointDivisor_zero_ne_one

variable (k) in
/-- The boundary `⅘ [∞] + ⅘ [0] + ⅘ [1]` of `ℙ¹`. -/
def threePointBoundary : Divisor ℝ (projectiveLine k) :=
  Finsupp.single (infinity k) (4 / 5) + Finsupp.single (p1Point 0) (4 / 5) +
    Finsupp.single (p1Point 1) (4 / 5)

variable (k) in
/-- The pair `(ℙ¹, ⅘ [∞] + ⅘ [0] + ⅘ [1])` with the canonical divisor `-2 [∞]`. -/
def threePointPair : Pair (projectiveLine k) where
  K := projectiveLineCanonical k
  Δ := threePointBoundary k
  nonneg := add_nonneg (add_nonneg (Finsupp.single_nonneg.mpr (by norm_num))
    (Finsupp.single_nonneg.mpr (by norm_num))) (Finsupp.single_nonneg.mpr (by norm_num))
  rCartier := isRCartier_projectiveLine _

variable (k) in
/-- The pair `(ℙ¹, ⅘ [∞] + ⅘ [0] + ⅘ [1])` with the intersection numbers of `ℙ¹`. -/
def threePointModel : PairModel k where
  X := projectiveLine k
  P := threePointPair k
  I := intersectionDataProjectiveLine k
  projective := isProjective_projectiveLine

/-- The pair `(ℙ¹, ⅘ [∞] + ⅘ [0] + ⅘ [1])` is klt: its coefficients are at most `⅘`, since the three points are distinct. -/
theorem threePointPair_isKlt : IsKlt (threePointPair k) := by
  have h0 := infinity_ne_p1Point (0 : k)
  have h1 := infinity_ne_p1Point (1 : k)
  have h01 := p1Point_zero_ne_one (k := k)
  refine isKlt_of_dim_eq_one (projectiveLine_dim k) fun Q => ?_
  change (Finsupp.single (infinity k) (4 / 5 : ℝ) + Finsupp.single (p1Point 0) (4 / 5) +
    Finsupp.single (p1Point 1) (4 / 5) : Divisor ℝ (projectiveLine k)) Q < 1
  by_cases hi : infinity k = Q
  · subst hi
    norm_num [Finsupp.single_apply, h0.symm, h1.symm]
  by_cases ha : p1Point (0 : k) = Q
  · subst ha
    norm_num [Finsupp.single_apply, h0, h01.symm]
  by_cases hb : p1Point (1 : k) = Q
  · subst hb
    norm_num [Finsupp.single_apply, h1, h01]
  norm_num [Finsupp.single_apply, hi, ha, hb]

variable (k) in
/-- The divisor `⅘ ([0] - [∞]) + ⅘ ([1] - [∞])`, a combination of principal divisors. -/
def threePointDiff : Divisor ℝ (projectiveLine k) :=
  (4 / 5 : ℝ) • Divisor.toReal (Finsupp.single (p1Point (0 : k)) (1 : ℤ) - Finsupp.single (infinity k) 1) +
    (4 / 5 : ℝ) • Divisor.toReal (Finsupp.single (p1Point (1 : k)) (1 : ℤ) - Finsupp.single (infinity k) 1)

variable (k) in
/-- The divisor `⅘ ([0] - [∞]) + ⅘ ([1] - [∞])` is `ℝ`-linearly equivalent to zero, since `[r] - [∞]` is the divisor of `t - r`. -/
theorem threePointDiff_mem_span :
    threePointDiff k ∈ Submodule.span ℝ (Divisor.toReal '' {E : Divisor ℤ (projectiveLine k) | IsPrincipal E}) :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨P1lin k 0, isDivOn_P1lin 0⟩, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨P1lin k 1, isDivOn_P1lin 1⟩, rfl⟩))

variable (k) in
/-- `Δ - 12/5 [∞] = ⅘ ([0] - [∞]) + ⅘ ([1] - [∞])`. -/
theorem threePointPair_Δ_sub :
    (threePointPair k).Δ - (12 / 5 : ℝ) • Divisor.toReal (Finsupp.single (infinity k) (1 : ℤ)) =
      threePointDiff k := by
  ext Q
  simp only [threePointDiff, threePointPair, threePointBoundary, Divisor.toReal,
    Finsupp.mapRange_apply, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
    Int.cast_sub, Finsupp.single_apply]
  split_ifs <;> norm_num

variable (k) in
/-- `K + Δ - 2/5 [∞] = ⅘ ([0] - [∞]) + ⅘ ([1] - [∞])`, with `K = -2 [∞]`. -/
theorem threePointPair_KΔ_sub :
    (threePointPair k).KΔ - (2 / 5 : ℝ) • Divisor.toReal (Finsupp.single (infinity k) (1 : ℤ)) =
      threePointDiff k := by
  ext Q
  simp only [threePointDiff, Pair.KΔ, threePointPair, threePointBoundary, projectiveLineCanonical_K,
    Divisor.toReal, Finsupp.mapRange_apply, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
    Int.cast_sub, Finsupp.single_apply]
  split_ifs <;> norm_num

variable (k) in
/-- The boundary `Δ` is big: it is `ℝ`-linearly equivalent to the ample divisor `12/5 [∞]`. -/
theorem threePointPair_isBig_Δ : IsBig (threePointPair k).Δ :=
  ⟨_, 0, isAmple_smul_infinity (by norm_num : (0 : ℝ) < 12 / 5), le_rfl, by
    rw [RLinEquiv, add_zero, threePointPair_Δ_sub]
    exact threePointDiff_mem_span k⟩

variable (k) in
/-- `K + Δ` is big: it is `ℝ`-linearly equivalent to the ample divisor `2/5 [∞]`. -/
theorem threePointPair_isBig_KΔ : IsBig (threePointPair k).KΔ :=
  ⟨_, 0, isAmple_smul_infinity (by norm_num : (0 : ℝ) < 2 / 5), le_rfl, by
    rw [RLinEquiv, add_zero, threePointPair_KΔ_sub]
    exact threePointDiff_mem_span k⟩

variable (k) in
/-- `K + Δ` is pseudo-effective: `K + Δ + ε [∞]` is `ℝ`-linearly equivalent to the ample divisor `(2/5 + ε) [∞]`. -/
theorem threePointPair_isPseudoEffective : IsPseudoEffective (threePointPair k).KΔ :=
  ⟨_, isAmple_infinity, fun ε hε => ⟨_, 0, isAmple_smul_infinity (add_pos (by norm_num : (0 : ℝ) < 2 / 5) hε),
    le_rfl, by
      have h : (threePointPair k).KΔ + ε • Divisor.toReal (Finsupp.single (infinity k) (1 : ℤ)) -
          ((2 / 5 + ε) • Divisor.toReal (Finsupp.single (infinity k) (1 : ℤ)) + 0) =
          (threePointPair k).KΔ - (2 / 5 : ℝ) • Divisor.toReal (Finsupp.single (infinity k) (1 : ℤ)) := by
        rw [add_zero, add_smul]
        abel
      rw [RLinEquiv, h, threePointPair_KΔ_sub]
      exact threePointDiff_mem_span k⟩⟩

variable (k) in
/-- No step of a program starts at the model of `ℙ¹`, since its only curve is its generic point. -/
theorem not_isMMPStep_threePointModel (B : PairModel k) : ¬ IsMMPStep (threePointModel k) B :=
  not_isMMPStep_of_forall_eq_genericPoint fun C =>
    eq_genericPoint_of_height_eq_one coheight_eq_one_of_ne_genericPoint C.2

variable (k) in
/-- The model of `ℙ¹` has no infinite program. -/
theorem not_hasInfiniteProgram_threePointModel : ¬ HasInfiniteProgram (threePointModel k) := by
  rintro ⟨model, h0, hs⟩
  have h := hs 0
  rw [h0] at h
  exact not_isMMPStep_threePointModel k _ h

variable (k) in
/-- `K + Δ` is nef: on `ℙ¹` the intersection number with the only curve is the degree, and a big divisor of `ℙ¹` has a degree at least zero. -/
theorem threePointModel_isNef_KΔ [IsAlgClosed k] :
    IsNef (threePointModel k).I (threePointModel k).P.KΔ := fun _ =>
  (threePointPair_isBig_KΔ k).curveDegree_nonneg_projectiveLine

end ThreePoints

/-! ## S21: pseudo-effective lc 4-folds -/

section Pseff

variable (k) in
/-- F3 for S21: S20 in dimension 4 implies S21, which adds the hypothesis that `K + Δ` is pseudo-effective. -/
theorem termination_four_terminationPseffLc4 [IsAlgClosed k] [CharZero k] (h : Termination k 4) : TerminationPseffLc4 k :=
  fun A hA hlc _ => h A hA hlc

variable (k) in
/-- S21 with "some program from `A` is finite" in place of "each sequence of flips from `A` is finite". -/
def TerminationPseffLc4SomeProgram : Prop :=
  ∀ A : PairModel k, A.X.dim = 4 → IsLc A.P → IsPseudoEffective A.P.KΔ → ∃ p : Program A, p.len ≠ ⊤

variable (k) in
/-- F3 for S21: the variant with "some program" holds, with the program of length zero. -/
theorem terminationPseffLc4SomeProgram : TerminationPseffLc4SomeProgram k :=
  fun A _ _ _ => exists_finite_program A

variable (k) in
/-- F2 for S21, partial: the model `(ℙ¹, ⅘ [∞] + ⅘ [0] + ⅘ [1])` is lc, `K + Δ` is pseudo-effective, and it has no infinite sequence of flips. It has dimension 1, not 4. -/
theorem threePointModel_pseffLc :
    (threePointModel k).X.dim = 1 ∧ IsLc (threePointModel k).P ∧
      IsPseudoEffective (threePointModel k).P.KΔ ∧ ¬ HasInfiniteFlips (threePointModel k) :=
  ⟨projectiveLine_dim k, (threePointPair_isKlt (k := k)).isLc, threePointPair_isPseudoEffective k,
    fun h => not_hasInfiniteProgram_threePointModel k h.hasInfiniteProgram⟩

variable (k) in
/-- F2 for S21, partial: the model `(ℙ⁴, 0)` has dimension 4, it is lc, and it has no infinite sequence of flips. Its divisor `K + Δ = -5 H` is not pseudo-effective, so it is not an instance of S21. -/
theorem projectiveSpacePairModel_lc4_noFlips [IsAlgClosed k] [CharZero k] :
    (projectiveSpacePairModel k 3).X.dim = 4 ∧ IsLc (projectiveSpacePairModel k 3).P ∧
      ¬ HasInfiniteFlips (projectiveSpacePairModel k 3) :=
  ⟨projectiveSpacePairModel_dim, projectiveSpacePair_isLc,
    fun h => not_hasInfiniteProgram_projectiveSpacePairModel h.hasInfiniteProgram⟩

end Pseff

/-! ## S23 and S24: a big boundary -/

section Big

variable (k) in
/-- F2 for S23: the model `(ℙ¹, ⅘ [∞] + ⅘ [0] + ⅘ [1])` with `C = 0` meets all the hypotheses of S23. `ℙ¹` is `ℚ`-factorial, the pair is klt, `Δ` is big, `C = 0` is effective, `(ℙ¹, Δ + C)` is klt, and `K + Δ + C` is nef. Each sequence of models that starts at it has no step with scaling, since no step starts at it, so the conclusion holds. -/
theorem threePointModel_terminationScalingBig [IsAlgClosed k] :
    IsQFactorial (threePointModel k).X ∧ IsKlt (threePointModel k).P ∧
      IsBig (threePointModel k).P.Δ ∧ (0 : Divisor ℝ (threePointModel k).X) ≤ 0 ∧
      (∃ P' : Pair (threePointModel k).X, P'.K = (threePointModel k).P.K ∧
        P'.Δ = (threePointModel k).P.Δ + 0 ∧ IsKlt P') ∧
      IsNef (threePointModel k).I ((threePointModel k).P.KΔ + 0) ∧
      ∀ (model : ℕ → PairModel k) (C : ∀ i, Divisor ℝ (model i).X), model 0 = threePointModel k →
        ¬ ∀ i, IsScalingStep (model i) (model (i + 1)) (C i) (C (i + 1)) := by
  refine ⟨fun D => ⟨1, one_pos, isCartier_projectiveLine _⟩, threePointPair_isKlt,
    threePointPair_isBig_Δ k, le_rfl, ⟨threePointPair k, rfl, (add_zero _).symm, threePointPair_isKlt⟩,
    ?_, fun model C h0 hs => ?_⟩
  · rw [add_zero]
    exact threePointModel_isNef_KΔ k
  · have h := (hs 0).isMMPStep
    rw [h0] at h
    exact not_isMMPStep_threePointModel k _ h

variable (k) in
/-- F3 for S23: S25 in each dimension implies S23. A sequence of steps with scaling is a program, and S25 says that no infinite program starts at a klt pair with `Δ` big. -/
theorem terminationScalingBig_of_terminationBig [IsAlgClosed k] [CharZero k] (h : ∀ n, TerminationBig k n) :
    TerminationScalingBig k :=
  fun model _ _ hklt hbig _ _ _ hs =>
    h _ (model 0) rfl hklt (Or.inl hbig) ⟨model, rfl, fun i => (hs i).isMMPStep⟩

variable (k) in
/-- F2 for S24: the model `(ℙ¹, ⅘ [∞] + ⅘ [0] + ⅘ [1])` has dimension `1 ≤ 5`, it is klt, `K + Δ` is big, `K + Δ` is pseudo-effective and `Δ` is big, and it has no infinite program. -/
theorem threePointModel_terminationBigLe5 :
    (threePointModel k).X.dim ≤ 5 ∧ IsKlt (threePointModel k).P ∧
      IsBig (threePointModel k).P.KΔ ∧
      (IsPseudoEffective (threePointModel k).P.KΔ ∧ IsBig (threePointModel k).P.Δ) ∧
      ¬ HasInfiniteProgram (threePointModel k) :=
  ⟨(projectiveLine_dim k).trans_le (by norm_num), threePointPair_isKlt, threePointPair_isBig_KΔ k,
    ⟨threePointPair_isPseudoEffective k, threePointPair_isBig_Δ k⟩,
    not_hasInfiniteProgram_threePointModel k⟩

variable (k) in
/-- F3 for S24: S25 in each dimension at most 5 implies S24. Each of the three cases of S24 has `Δ` big or `K + Δ` big. -/
theorem terminationBigLe5_of_terminationBig [IsAlgClosed k] [CharZero k] (h : ∀ n ≤ 5, TerminationBig k n) :
    TerminationBigLe5 k :=
  fun A hA hklt hb => h _ hA A rfl hklt (by
    rcases hb with hb | ⟨-, hb⟩ | ⟨-, hb⟩
    · exact Or.inr hb
    · exact Or.inl hb
    · exact Or.inl hb)

variable (k) in
/-- S24 with "some program from `A` is finite" in place of "each sequence of steps from `A` is finite". -/
def TerminationBigLe5SomeProgram : Prop :=
  ∀ A : PairModel k, A.X.dim ≤ 5 → IsKlt A.P →
    (IsBig A.P.KΔ ∨ (IsPseudoEffective A.P.KΔ ∧ IsBig A.P.Δ) ∨ (A.X.dim = 4 ∧ IsBig A.P.Δ)) →
    ∃ p : Program A, p.len ≠ ⊤

variable (k) in
/-- F3 for S24: the variant with "some program" holds, with the program of length zero. -/
theorem terminationBigLe5SomeProgram : TerminationBigLe5SomeProgram k :=
  fun A _ _ _ => exists_finite_program A

end Big

end MinimalModel
