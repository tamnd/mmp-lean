/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.TerminationBig
import MinimalModel.Statements.Models

/-!
# Fidelity: the checks F2, F3 and F4 of S25, S26 and S35

Checks F2, F3 and F4 of spec 06.3 for the statements S25 (`TerminationBig`), S26 (`LcFlips`) and S35 (`MoriFibreSpaceOutput`) of milestone S1, over an algebraically closed field `k` of characteristic zero.

* F2 for S25: the pair `(ℙ¹, ⅘ [∞] + ⅘ [0] + ⅘ [1])` of `TerminationBig.lean` has dimension 1, it is klt, `Δ` is big and it has no infinite program (`threePointModel_terminationBig`). S25 holds in dimension zero, since a model of dimension zero has no curves (`terminationBig_zero`).
* F3 for S25: with "some program is finite" in place of "each sequence of steps is finite", S25 holds with the program of length zero (`terminationBigSomeProgram`). S25 implies S23 and S24 (`terminationScalingBig_of_terminationBig`, `terminationBigLe5_of_terminationBig` in `TerminationBig.lean`).
* F2 for S26: the flop `(X, ¾ D₂ + ¾ D₄)` of `FlopStep.lean` is klt, so lc, and it is an instance of the hypotheses and of the conclusion of S26 (`flopPairModelA_lcFlips`).
* F3 for S26: S26 implies S30, since a klt pair is lc (`kltFlips_of_lcFlips`). Without the condition that `K_B + Δ_B` is ample over `Z`, the statement holds with `B = A` and `g = f` (`lcFlipsNoAmple`).
* The degree on `ℙ²`: an ample divisor of `ℙ²` has a positive degree, and so has a big divisor, and a pseudo-effective divisor has a degree at least zero (`IsAmple.planeDegreeReal_pos`, `IsBig.planeDegreeReal_pos`, `IsPseudoEffective.planeDegreeReal_nonneg`). So `K = -3 L` of `ℙ²` is not pseudo-effective (`projectivePlanePair_not_isPseudoEffective`).
* F2 for S35: `(ℙ², 0)` is `ℚ`-factorial and klt, `K` is not pseudo-effective, and the program of length zero ends with a Mori fibre space, `ℙ²` over `Spec k` (`projectivePlanePairModel_moriFibreSpaceOutput`).
* F3 for S35: with "ends with a minimal model" in place of "ends with a Mori fibre space", the statement is false on `(ℙ², 0)`: no step starts at `(ℙ², 0)`, so each finite program has length zero, and `(ℙ², 0)` is not minimal (`not_moriFibreSpaceOutputMinimal`).
-/

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## S25 -/

section TerminationBig

variable (k) in
/-- F2 for S25: the model `(ℙ¹, ⅘ [∞] + ⅘ [0] + ⅘ [1])` has dimension 1, it is klt, `Δ` is big, and it has no infinite program. -/
theorem threePointModel_terminationBig :
    (threePointModel k).X.dim = 1 ∧ IsKlt (threePointModel k).P ∧
      (IsBig (threePointModel k).P.Δ ∨ IsBig (threePointModel k).P.KΔ) ∧
      ¬ HasInfiniteProgram (threePointModel k) :=
  ⟨projectiveLine_dim k, threePointPair_isKlt, Or.inl (threePointPair_isBig_Δ k),
    not_hasInfiniteProgram_threePointModel k⟩

variable (k) in
/-- F2 for S25, partial: S25 holds in dimension zero. A model of dimension zero has no curves, so no step starts at it. -/
theorem terminationBig_zero [IsAlgClosed k] [CharZero k] : TerminationBig k 0 :=
  fun _ hA _ _ => not_hasInfiniteProgram_of_isEmpty (isEmpty_curve_of_dim_eq_zero hA)

variable (k) in
/-- S25 with "some program from `A` is finite" in place of "each sequence of steps from `A` is finite". -/
def TerminationBigSomeProgram (n : ℕ) : Prop :=
  ∀ A : PairModel k, A.X.dim = n → IsKlt A.P → (IsBig A.P.Δ ∨ IsBig A.P.KΔ) →
    ∃ p : Program A, p.len ≠ ⊤

variable (k) in
/-- F3 for S25: the variant with "some program" holds, with the program of length zero. -/
theorem terminationBigSomeProgram (n : ℕ) : TerminationBigSomeProgram k n :=
  fun A _ _ _ => exists_finite_program A

end TerminationBig

/-! ## S26 -/

section LcFlips

variable [CharZero k]

variable (k) in
/-- F2 for S26: let `k` have characteristic zero. The flop satisfies the hypotheses and the conclusion of `LcFlips`. The pair `(X, ¾ D₂ + ¾ D₄)` is klt, so lc, its contraction `f` to the cone `Z` is a flipping contraction, and the flip is the klt pair `(X, ¾ D₁ + ¾ D₃)` with `g = f ≫ τ`. -/
theorem flopPairModelA_lcFlips :
    IsLc (flopPairModelA k).P ∧
      (flopStepData k).f ≫ (flopStepData k).Z.str = (flopPairModelA k).X.str ∧
      IsProjective (flopStepData k).Z ∧ IsContraction (flopStepData k).f ∧
      IsSmallHom (flopStepData k).f ∧
      IsExtremalContraction (flopPairModelA k).I (flopStepData k).f ∧
      IsRAmpleOver (-(flopPairModelA k).P.KΔ) (flopStepData k).f ∧
      ∃ (B : PairModel k) (g : B.X.toScheme ⟶ (flopStepData k).Z.toScheme),
        g ≫ (flopStepData k).Z.str = B.X.str ∧ IsContraction g ∧ IsSmallHom g ∧
          IsRAmpleOver B.P.KΔ g ∧ IsStrictTransform (flopPairModelA k) B (flopStepData k).f g := by
  obtain ⟨hklt, h1, h2, h3, h4, h5, h6⟩ := flopPairModelA_kltFlips_hyp (k := k)
  exact ⟨hklt.isLc, h1, h2, h3, h4, h5, h6, (flopPairModelA_kltFlips_concl (k := k)).2⟩

variable (k) in
/-- F3 for S26: S26 implies S30, since a klt pair is lc. -/
theorem kltFlips_of_lcFlips [IsAlgClosed k] (h : LcFlips k) : KltFlips k :=
  fun A hA => h A hA.isLc

end LcFlips

variable (k) in
/-- S26 without the condition that `K_B + Δ_B` is ample over `Z`. -/
def LcFlipsNoAmple : Prop :=
  ∀ A : PairModel k, IsLc A.P → ∀ (Z : NormalVariety k) (f : A.X.toScheme ⟶ Z.toScheme),
    f ≫ Z.str = A.X.str → IsProjective Z → IsContraction f → IsSmallHom f →
    IsExtremalContraction A.I f → IsRAmpleOver (-A.P.KΔ) f →
    ∃ (B : PairModel k) (g : B.X.toScheme ⟶ Z.toScheme), g ≫ Z.str = B.X.str ∧
      IsContraction g ∧ IsSmallHom g ∧ IsStrictTransform A B f g

variable (k) in
/-- F3 for S26: without the condition that `K_B + Δ_B` is ample over `Z`, the statement is trivial. The pair `A` and the contraction `f` are a solution. -/
theorem lcFlipsNoAmple : LcFlipsNoAmple k :=
  fun A _ _ f hf _ hc hs _ _ => ⟨A, f, hf, hc, hs, fun Q => ⟨Q, rfl, rfl⟩⟩

/-! ## The degree of pseudo-effective divisors of `ℙ²` -/

section PlaneDegree

/-- An ample divisor of `ℙ²` has a positive degree: it is `ℝ`-linearly equivalent to a positive combination of relatively ample divisors, which have positive degrees. -/
theorem IsAmple.planeDegreeReal_pos {D : Divisor ℝ (projectivePlane k)} (h : IsAmple D) :
    0 < planeDegreeReal k D := by
  obtain ⟨N, r, A, hN, hr, hA, hlin⟩ := h
  rw [hlin.planeDegreeReal_eq, map_sum]
  refine Finset.sum_pos (fun i _ => ?_) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
  rw [map_smul, planeDegreeReal_toReal, smul_eq_mul]
  exact mul_pos (hr i) (by exact_mod_cast planeDegree_pos_of_isRelAmple (hA i))

/-- A big divisor of `ℙ²` has a positive degree. -/
theorem IsBig.planeDegreeReal_pos {D : Divisor ℝ (projectivePlane k)} (h : IsBig D) :
    0 < planeDegreeReal k D := by
  obtain ⟨A, E, hA, hE, hlin⟩ := h
  rw [hlin.planeDegreeReal_eq, map_add]
  exact add_pos_of_pos_of_nonneg hA.planeDegreeReal_pos (planeDegreeReal_nonneg hE)

/-- A pseudo-effective divisor of `ℙ²` has a degree at least zero. -/
theorem IsPseudoEffective.planeDegreeReal_nonneg {D : Divisor ℝ (projectivePlane k)}
    (h : IsPseudoEffective D) : 0 ≤ planeDegreeReal k D := by
  obtain ⟨A, hA, hbig⟩ := h
  have ha := hA.planeDegreeReal_pos
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h1 := (hbig _ (div_pos hδ ha)).planeDegreeReal_pos
  rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ δ ha.ne'] at h1
  linarith

/-- `K = -3 L` of `ℙ²` is not pseudo-effective, since its degree is `-3 < 0`. -/
theorem projectivePlanePair_not_isPseudoEffective :
    ¬ IsPseudoEffective (projectivePlanePair k).KΔ := fun h => by
  have h0 := h.planeDegreeReal_nonneg
  rw [planeDegreeReal_projectivePlanePair_KΔ] at h0
  norm_num at h0

end PlaneDegree

/-! ## S35 -/

section MoriFibreSpaceOutput

variable [IsAlgClosed k] [CharZero k]

/-- F2 for S35: let `k` be algebraically closed of characteristic zero. The model `(ℙ², 0)` is `ℚ`-factorial, since each divisor of `ℙ²` is Cartier, it is klt, and `K` is not pseudo-effective. The program of length zero ends with a Mori fibre space, `ℙ²` over `Spec k`. -/
theorem projectivePlanePairModel_moriFibreSpaceOutput :
    IsQFactorial (projectivePlanePairModel k).X ∧ IsKlt (projectivePlanePairModel k).P ∧
      ¬ IsPseudoEffective (projectivePlanePairModel k).P.KΔ ∧
      ∃ p : Program (projectivePlanePairModel k), ∃ n : ℕ, p.len = n ∧ IsMoriFibreSpace (p.model n) :=
  ⟨fun _ => ⟨1, one_pos, isCartier_projectivePlane _⟩, projectivePlanePair_isKlt,
    projectivePlanePair_not_isPseudoEffective, Program.trivial _, 0, by simp [Program.trivial],
    projectivePlanePairModel_isMoriFibreSpace⟩

variable (k) in
/-- S35 with "ends with a minimal model" in place of "ends with a Mori fibre space". -/
def MoriFibreSpaceOutputMinimal : Prop :=
  ∀ A : PairModel k, IsQFactorial A.X → IsKlt A.P → ¬ IsPseudoEffective A.P.KΔ →
    ∃ p : Program A, ∃ n : ℕ, p.len = n ∧ IsMinimal (p.model n)

variable (k) in
/-- F3 for S35: let `k` be algebraically closed of characteristic zero. The variant with "ends with a minimal model" is false on `(ℙ², 0)`. No step starts at `(ℙ², 0)`, so a finite program from it has length zero and ends at `(ℙ², 0)`, which is not minimal. -/
theorem not_moriFibreSpaceOutputMinimal : ¬ MoriFibreSpaceOutputMinimal k := by
  intro h
  obtain ⟨hq, hklt, hpsef, -⟩ := projectivePlanePairModel_moriFibreSpaceOutput (k := k)
  obtain ⟨p, n, hn, hmin⟩ := h _ hq hklt hpsef
  have hp : p.model n = projectivePlanePairModel k := by
    cases n with
    | zero => exact p.start
    | succ m =>
      exfalso
      have h0 := p.step 0 (by rw [hn]; exact_mod_cast Nat.succ_pos m)
      rw [p.start] at h0
      exact not_isMMPStep_projectivePlanePairModel _ h0
  rw [hp] at hmin
  exact projectivePlanePairModel_not_isMinimal hmin

end MoriFibreSpaceOutput

end MinimalModel
