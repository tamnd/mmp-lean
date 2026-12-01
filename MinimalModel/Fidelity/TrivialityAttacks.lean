/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.KleimanVariants
import MinimalModel.Fidelity.ProjectiveLineF2
import MinimalModel.Fidelity.ProjectiveLinePrincipal

/-!
# Fidelity check F4: the triviality attacks on the statements of milestone S0

Check F4 of spec 06.3 attacks each statement as a refuter: it tries to prove the statement for a trivial reason, such as an empty type, a predicate that holds for each input, a zero cone of curves or hypotheses that cannot hold together. A trivial proof would be a failed check. The table in `docs/fidelity/F4.md` lists the attacks on the fourteen statements of milestone S0 and the reason why each fails. This file gives the Lean lemmas that block the attacks that the earlier checks F2 and F3 do not already block. The file `TrivialityAttacksMld.lean` gives those for S49 and S50.

* S04 and S11: a cone decomposition with no rays forces `K + Δ` to be nef (`isMinimal_of_coneDecomposition_isEmpty`). `(ℙ², 0)` is not minimal, so each cone decomposition of `(ℙ², 0)` has a ray (`projectivePlanePairModel_coneDecomposition_nonempty`).
* S10: a morphism that is injective on points has no fibre equal to the closure of a curve, because a curve is not a closed point (`Curve.not_isClosed` and `preimage_singleton_ne_closure_of_injective`). So the identity of `X` does not meet the conclusion of S10 (`castelnuovo_conclusion_not_id`).
* S20 and S22: the step data of a program has a contraction that is not an isomorphism (`MMPStepData.not_isIso_f`). So a model is not a step of itself through the identity, and no sequence of steps is infinite for that trivial reason.
* S40 and S41: on `ℙ¹`, an `ℝ`-effective divisor and a semiample divisor have a degree at least zero (`IsREffective.curveDegree_nonneg_projectiveLine` and `IsSemiample.curveDegree_nonneg_projectiveLine`). So `K_{ℙ¹}`, of degree `-2`, is not `ℝ`-effective, not semiample and not pseudo-effective (`projectiveLinePair_not_isREffective`, `projectiveLinePair_not_isSemiample` and `projectiveLinePair_not_isPseudoEffective`). The predicates of the conclusions of S40 and S41 do not hold for each divisor.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## S04 and S11: a cone decomposition with no rays -/

/-- The class of each curve is in the cone of curves. -/
theorem IntersectionData.curveClass_mem_coneOfCurves {X : NormalVariety k} (I : IntersectionData X)
    (C : Curve X) : I.curveClass C ∈ I.coneOfCurves :=
  subset_closure (Submodule.subset_span ⟨C, rfl⟩)

/-- F4 for S04 and S11: the second clause of a cone decomposition with an empty family of rays says that `K + Δ` is nonnegative on the cone of curves. So `K + Δ` is nef. The attack that proves the cone theorem with no rays works only on minimal models. -/
theorem isMinimal_of_coneDecomposition_isEmpty {A : PairModel k} {ι : Type u} [IsEmpty ι]
    (C : ι → Curve A.X)
    (h : ∀ z, z ∈ A.I.coneOfCurves ↔ ∃ y ∈ A.I.coneOfCurves, 0 ≤ y A.P.KΔR ∧
      ∃ (s : Finset ι) (t : ι → ℝ), (∀ i, 0 ≤ t i) ∧ z = y + ∑ i ∈ s, t i • A.I.curveClass (C i)) :
    IsMinimal A := by
  intro c
  obtain ⟨y, -, hy, s, t, -, hz⟩ := (h _).mp (A.I.curveClass_mem_coneOfCurves c)
  rw [Finset.eq_empty_of_isEmpty s, Finset.sum_empty, add_zero] at hz
  change 0 ≤ A.I.curveClass c A.P.KΔR
  rw [hz]
  exact hy

/-- F4 for S04 and S11: a model that is not minimal has a ray in each cone decomposition. -/
theorem nonempty_of_coneDecomposition_of_not_isMinimal {A : PairModel k} (hA : ¬ IsMinimal A)
    {ι : Type u} (C : ι → Curve A.X)
    (h : ∀ z, z ∈ A.I.coneOfCurves ↔ ∃ y ∈ A.I.coneOfCurves, 0 ≤ y A.P.KΔR ∧
      ∃ (s : Finset ι) (t : ι → ℝ), (∀ i, 0 ≤ t i) ∧ z = y + ∑ i ∈ s, t i • A.I.curveClass (C i)) :
    Nonempty ι := by
  by_contra hι
  rw [not_nonempty_iff] at hι
  exact hA (isMinimal_of_coneDecomposition_isEmpty C h)

/-- F4 for S04 and S11: each cone decomposition of `(ℙ², 0)`, a klt smooth projective surface, has a ray. -/
theorem projectivePlanePairModel_coneDecomposition_nonempty [CharZero k] {ι : Type u}
    (C : ι → Curve (projectivePlanePairModel k).X)
    (h : ∀ z, z ∈ (projectivePlanePairModel k).I.coneOfCurves ↔
      ∃ y ∈ (projectivePlanePairModel k).I.coneOfCurves,
        0 ≤ y (projectivePlanePairModel k).P.KΔR ∧ ∃ (s : Finset ι) (t : ι → ℝ), (∀ i, 0 ≤ t i) ∧
          z = y + ∑ i ∈ s, t i • (projectivePlanePairModel k).I.curveClass (C i)) :
    Nonempty ι :=
  nonempty_of_coneDecomposition_of_not_isMinimal projectivePlanePairModel_not_isMinimal C h

/-! ## S10: the identity does not contract a curve -/

/-- A curve is not a closed point: the closed points have height zero. -/
theorem Curve.not_isClosed {X : NormalVariety k} (C : Curve X) :
    ¬ IsClosed ({C.1} : Set X.toScheme) := by
  intro h
  have hmin : IsMin C.1 := fun b hb => by
    have hb' : b ∈ closure ({C.1} : Set X.toScheme) := specializes_iff_mem_closure.mp hb
    rw [h.closure_eq, Set.mem_singleton_iff] at hb'
    rw [hb']
  have h0 : height C.1 = 0 := Order.height_eq_zero.mpr hmin
  have h1 := C.2
  rw [h0] at h1
  exact zero_ne_one h1

/-- F4 for S10: a morphism that is injective on points has no fibre equal to the closure of a curve `e`. The fibre would be `{e}`, and `e` would be a closed point. -/
theorem preimage_singleton_ne_closure_of_injective {X : NormalVariety k} {Y : Scheme.{u}}
    (f : X.toScheme ⟶ Y) (hf : Function.Injective f.base) (e : X.toScheme) (he : height e = 1)
    (p : Y) : f.base ⁻¹' {p} ≠ closure {e} := by
  intro h
  refine Curve.not_isClosed ⟨e, he⟩ ?_
  have hsub : closure ({e} : Set X.toScheme) ⊆ {e} := by
    intro b hb
    have he' : e ∈ f.base ⁻¹' {p} := h ▸ subset_closure rfl
    rw [← h] at hb
    exact hf (hb.trans he'.symm)
  change IsClosed ({e} : Set X.toScheme)
  rw [← (hsub.antisymm subset_closure : closure ({e} : Set X.toScheme) = {e})]
  exact isClosed_closure

/-- F4 for S10: the identity of `X`, with any point `p`, does not meet the fibre clause of the conclusion of S10 for a curve `E`. -/
theorem castelnuovo_conclusion_not_id {X : NormalVariety k} (E : PrimeDivisor X) (hE : height E.1 = 1)
    (p : X.toScheme) : (𝟙 X.toScheme : X.toScheme ⟶ X.toScheme).base ⁻¹' {p} ≠ closure {E.1} :=
  preimage_singleton_ne_closure_of_injective _ (fun a b h => by simpa using h) E.1 hE p

/-! ## S20 and S22: a step of a program is not an isomorphism -/

/-- F4 for S20 and S22: the contraction of a step of a program is not an isomorphism. It contracts a curve `C₀` to a closed point, and an isomorphism maps no curve to a closed point. -/
theorem MMPStepData.not_isIso_f {A B : PairModel k} (s : MMPStepData A B) : ¬ IsIso s.f := by
  intro hiso
  obtain ⟨C₀, hC₀, -⟩ := s.extremal
  let φ := TopCat.homeoOfIso (asIso s.f.base)
  have h : IsClosed (φ '' {C₀.1}) := by
    rw [Set.image_singleton]
    exact hC₀
  exact Curve.not_isClosed C₀ (φ.isClosed_image.mp h)

/-! ## S40 and S41: semiample and `ℝ`-effective divisors on `ℙ¹` -/

section ProjectiveLine

variable [IsAlgClosed k]

/-- A free divisor of `ℙ¹` has a degree at least zero: a section of it gives an effective divisor `E` with `E - D` principal. -/
theorem curveDegree_nonneg_of_isFree {D : Divisor ℤ (projectiveLine k)} (h : IsFree D) :
    0 ≤ curveDegree (hη := height_genericPoint_projectiveLine) D := by
  obtain ⟨φ, E, hdiv, hE, -⟩ := h.2 (infinityPoint k)
  have h0 := curveDegree_eq_zero_of_isPrincipal ⟨φ, hdiv⟩
  rw [curveDegree_sub_projectiveLine, sub_eq_zero] at h0
  rw [← h0]
  exact curveDegree_nonneg_of_nonneg fun P => hE P

/-- A semiample divisor of `ℙ¹` has a degree at least zero. -/
theorem IsSemiample.curveDegree_nonneg_projectiveLine {D : Divisor ℝ (projectiveLine k)}
    (h : IsSemiample D) : 0 ≤ curveDegree (hη := height_genericPoint_projectiveLine) D := by
  obtain ⟨N, r, A, hr, hA, hlin⟩ := h
  rw [hlin.curveDegree_eq, ← degreeP1_apply, map_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [map_smul, degreeP1_apply, curveDegree_toReal, smul_eq_mul]
  obtain ⟨m, hm, hfree⟩ := hA i
  have h1 := curveDegree_nonneg_of_isFree hfree
  rw [curveDegree_smul] at h1
  exact mul_nonneg (hr i) (by exact_mod_cast nonneg_of_mul_nonneg_right h1 (by exact_mod_cast hm))

/-- An `ℝ`-effective divisor of `ℙ¹` has a degree at least zero. -/
theorem IsREffective.curveDegree_nonneg_projectiveLine {D : Divisor ℝ (projectiveLine k)}
    (h : IsREffective D) : 0 ≤ curveDegree (hη := height_genericPoint_projectiveLine) D := by
  obtain ⟨E, hE, hlin⟩ := h
  rw [hlin.curveDegree_eq]
  exact curveDegree_nonneg_of_nonneg fun P => hE P

variable (k) in
/-- `K + Δ = K_{ℙ¹}` of the pair `(ℙ¹, 0)` has degree `-2`. -/
theorem curveDegree_projectiveLinePair_KΔ :
    curveDegree (hη := height_genericPoint_projectiveLine) (projectiveLinePair k).KΔ = -2 := by
  simp only [Pair.KΔ, projectiveLinePair, add_zero, projectiveLineCanonical_K, Divisor.toReal,
    Finsupp.mapRange_single, curveDegree_single_projectiveLine]
  norm_num

variable (k) in
/-- F4 for S41: `K_{ℙ¹}` is not `ℝ`-effective. So the conclusion of S41 does not hold for each divisor. -/
theorem projectiveLinePair_not_isREffective : ¬ IsREffective (projectiveLinePair k).KΔ := fun h => by
  have := h.curveDegree_nonneg_projectiveLine
  rw [curveDegree_projectiveLinePair_KΔ] at this
  norm_num at this

variable (k) in
/-- F4 for S40: `K_{ℙ¹}` is not semiample. So the conclusion of S40 does not hold for each divisor. -/
theorem projectiveLinePair_not_isSemiample : ¬ IsSemiample (projectiveLinePair k).KΔ := fun h => by
  have := h.curveDegree_nonneg_projectiveLine
  rw [curveDegree_projectiveLinePair_KΔ] at this
  norm_num at this

variable (k) in
/-- F4 for S33 and S41: `K_{ℙ¹}` is not pseudo-effective. So the hypothesis of S33 and S41 does not hold for each divisor. -/
theorem projectiveLinePair_not_isPseudoEffective : ¬ IsPseudoEffective (projectiveLinePair k).KΔ :=
  not_isPseudoEffective_of_curveDegree_neg (by rw [curveDegree_projectiveLinePair_KΔ]; norm_num)

variable (k) in
/-- F4 for S40: `K_{ℙ¹}` is not nef, as `K · ℙ¹ = -2`. So the hypothesis of S40 does not hold for each divisor. The model `(ℙ¹, [0] + [∞])` is lc of dimension one with `K + Δ` nef (`projectiveLineLcModel_isMinimal`), so the hypothesis holds for some model. -/
theorem projectiveLinePairModel_not_isMinimal : ¬ IsMinimal (projectiveLinePairModel k) := fun h => by
  obtain ⟨C⟩ : Nonempty (Curve (projectiveLine k)) :=
    ⟨⟨genericPoint (projectiveLine k).toScheme, height_genericPoint_projectiveLine⟩⟩
  have h1 := h C
  change 0 ≤ (intersectionDataProjectiveLine k).dot (projectiveLinePair k).KΔ C at h1
  rw [intersectionDataProjectiveLine_dot, curveDegree_projectiveLinePair_KΔ] at h1
  norm_num at h1

end ProjectiveLine

end MinimalModel
