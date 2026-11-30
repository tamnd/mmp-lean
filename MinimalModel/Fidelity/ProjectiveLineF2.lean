/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectiveLineDegree
import MinimalModel.Fidelity.Centre
import MinimalModel.Fidelity.Milestone0

/-!
# Fidelity: the checks F2 of S04 and S33 on the projective line

Check F2 of spec 06.3 asks for an instance of the hypotheses of each statement. The earlier instances of S04 and S33 are on the point `Spec k`, which has no curves. This file gives instances on the projective line `ℙ¹` over an algebraically closed field, which has a curve with `K · C = -2`.

* F2 for S04: the model `(ℙ¹, 0)` is a projective klt pair, and the conclusion of the cone theorem holds for it, with the only curve `C` of `ℙ¹` (`projectiveLinePairModel_coneTheorem`). The cone of curves is the ray of `[C]` (`mem_ray_of_mem_coneOfCurves`), and `(K + Δ) · C = -2 < 0`.
* F2 for S33 in dimension one: the model `(ℙ¹, [0] + [∞])` is a projective lc pair of dimension one, and `K + Δ = [0] - [∞]` is the divisor of `X₁ / X₀`, so it is pseudo-effective. It is nef, so the model is a minimal model of itself (`projectiveLineLcModel_minimalModelConj`).

The file `MinimalModel/Fidelity/ProjectiveLineFoliation.lean` has the check F2 for S60 with the foliation `T_X` of `ℙ¹`.

The general lemmas are that each `ℝ`-divisor of `ℙ¹` is `ℝ`-Cartier (`isRCartier_projectiveLine`) and that each positive multiple of `[∞]` is ample (`isAmple_smul_infinity`).
-/

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## Divisors of the projective line -/

/-- Each `ℝ`-divisor of `ℙ¹` is `ℝ`-Cartier, because each divisor of `ℙ¹` is Cartier. -/
theorem isRCartier_projectiveLine (D : Divisor ℝ (projectiveLine k)) : IsRCartier D := by
  induction D using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add D D' hD hD' => exact Submodule.add_mem _ hD hD'
  | single P r =>
    have h : Finsupp.single P r = r • Divisor.toReal (Finsupp.single P (1 : ℤ)) := by
      rw [Divisor.toReal, Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, Int.cast_one,
        mul_one]
    rw [h]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨_, isCartier_projectiveLine _, rfl⟩)

/-- Each positive multiple of `[∞]` is ample on `ℙ¹`. -/
theorem isAmple_smul_infinity {ε : ℝ} (hε : 0 < ε) :
    IsAmple (ε • Divisor.toReal (Finsupp.single (infinity k) (1 : ℤ))) :=
  ⟨1, fun _ => ε, fun _ => Finsupp.single (infinity k) 1, one_pos, fun _ => hε,
    fun _ => isRelAmple_infinity, by
      rw [RLinEquiv, Fin.sum_univ_one, sub_self]
      exact Submodule.zero_mem _⟩

/-- The divisor `[∞]` is ample on `ℙ¹`. -/
theorem isAmple_infinity : IsAmple (Divisor.toReal (Finsupp.single (infinity k) (1 : ℤ))) := by
  have h := isAmple_smul_infinity (k := k) one_pos
  rwa [one_smul] at h

/-- The prime divisors `[0]` and `[∞]` of `ℙ¹` are distinct. -/
theorem zeroP1_ne_infinity : zeroP1 k ≠ infinity k :=
  (infinity_ne_chartDivisor_zero (zeroDivisor k)).symm

variable (k) in
/-- The divisor `[∞]` as an `ℝ`-Cartier divisor. -/
def infinityRC : RCartier (projectiveLine k) :=
  ⟨Divisor.toReal (Finsupp.single (infinity k) (1 : ℤ)), isRCartier_projectiveLine _⟩

/-- The pair `(ℙ¹, 0)` is klt. -/
theorem projectiveLinePair_isKlt : IsKlt (projectiveLinePair k) :=
  isKlt_of_dim_eq_one (projectiveLine_dim k) fun Q => by
    rw [show (projectiveLinePair k).Δ = 0 from rfl, Finsupp.zero_apply]
    exact zero_lt_one

/-! ## The lc pair `(ℙ¹, [0] + [∞])` -/

variable (k) in
/-- The pair `(ℙ¹, [0] + [∞])` with the canonical divisor `-2 [∞]`. -/
def projectiveLineLcPair : Pair (projectiveLine k) where
  K := projectiveLineCanonical k
  Δ := Finsupp.single (zeroP1 k) 1 + Finsupp.single (infinity k) 1
  nonneg := add_nonneg (Finsupp.single_nonneg.mpr zero_le_one) (Finsupp.single_nonneg.mpr zero_le_one)
  rCartier := isRCartier_projectiveLine _

variable (k) in
/-- The projective line with the pair `(ℙ¹, [0] + [∞])` and its intersection numbers. -/
def projectiveLineLcModel : PairModel k where
  X := projectiveLine k
  P := projectiveLineLcPair k
  I := intersectionDataProjectiveLine k
  projective := isProjective_projectiveLine

/-- The divisor `[0] - [∞]` of `X₁ / X₀` as an `ℝ`-divisor. -/
theorem toReal_divisor_P1coord :
    Divisor.toReal (Finsupp.single (zeroP1 k) (1 : ℤ) - Finsupp.single (infinity k) 1) =
      Finsupp.single (zeroP1 k) 1 + Finsupp.single (infinity k) (-1) := by
  ext P
  simp only [Divisor.toReal, Finsupp.mapRange_apply, Finsupp.coe_sub, Pi.sub_apply,
    Finsupp.coe_add, Pi.add_apply]
  by_cases h0 : zeroP1 k = P <;> by_cases h1 : infinity k = P <;>
    simp [h0, h1]

/-- For the pair `(ℙ¹, [0] + [∞])`, `K + Δ = -2 [∞] + [0] + [∞] = [0] - [∞]`. -/
theorem projectiveLineLcPair_KΔ :
    (projectiveLineLcPair k).KΔ = Finsupp.single (zeroP1 k) 1 + Finsupp.single (infinity k) (-1) := by
  have h : Finsupp.single (infinity k) (-1 : ℝ) =
      Finsupp.single (infinity k) (-2) + Finsupp.single (infinity k) 1 := by
    rw [← Finsupp.single_add]
    norm_num
  change Divisor.toReal (Finsupp.single (infinity k) (-2 : ℤ)) +
    (Finsupp.single (zeroP1 k) 1 + Finsupp.single (infinity k) 1) = _
  simp only [Divisor.toReal, Finsupp.mapRange_single, Int.cast_neg, Int.cast_ofNat]
  rw [h]
  abel

/-- The pair `(ℙ¹, [0] + [∞])` is lc: its coefficients are at most one. -/
theorem projectiveLineLcPair_isLc : IsLc (projectiveLineLcPair k) :=
  isLc_of_dim_eq_one (projectiveLine_dim k) fun Q => by
    change (Finsupp.single (zeroP1 k) (1 : ℝ) + Finsupp.single (infinity k) 1 :
      PrimeDivisor (projectiveLine k) →₀ ℝ) Q ≤ 1
    by_cases h0 : zeroP1 k = Q
    · subst h0
      simp [zeroP1_ne_infinity.symm]
    · by_cases h1 : infinity k = Q <;> simp [h0, h1]

/-- For the pair `(ℙ¹, [0] + [∞])`, `K + Δ` is pseudo-effective: it is the divisor of `X₁ / X₀`, so `K + Δ + ε [∞]` is `ℝ`-linearly equivalent to the ample divisor `ε [∞]`. -/
theorem projectiveLineLcPair_isPseudoEffective : IsPseudoEffective (projectiveLineLcPair k).KΔ :=
  ⟨_, isAmple_infinity, fun _ hε => ⟨_, 0, isAmple_smul_infinity hε, le_rfl, by
    rw [RLinEquiv, add_zero, add_sub_cancel_right, projectiveLineLcPair_KΔ, ← toReal_divisor_P1coord]
    exact Submodule.subset_span ⟨_, ⟨P1coord k, isDivOn_P1coord⟩, rfl⟩⟩⟩

/-! ## The cone of curves of the projective line -/

variable [IsAlgClosed k]

/-- The class of the only curve of `ℙ¹` takes the value one on `[∞]`. -/
theorem curveClass_infinityRC (C : Curve (projectiveLine k)) :
    (intersectionDataProjectiveLine k).curveClass C (infinityRC k) = 1 := by
  change curveDegree (hη := height_genericPoint_projectiveLine)
    (Divisor.toReal (Finsupp.single (infinity k) (1 : ℤ))) = 1
  rw [Divisor.toReal, Finsupp.mapRange_single, curveDegree_single_projectiveLine, Int.cast_one]

/-- The cone of curves of `ℙ¹` is the ray of the class of its only curve. -/
theorem mem_ray_of_mem_coneOfCurves (C : Curve (projectiveLine k)) {z : CurveSpace (projectiveLine k)}
    (hz : z ∈ (intersectionDataProjectiveLine k).coneOfCurves) :
    z ∈ ray ((intersectionDataProjectiveLine k).curveClass C) := by
  set c := (intersectionDataProjectiveLine k).curveClass C with hc_def
  have hc : c (infinityRC k) = 1 := curveClass_infinityRC C
  have hclosed : IsClosed (ray c) := by
    have h : ray c = (⋂ D, {y : CurveSpace (projectiveLine k) | y D = y (infinityRC k) * c D}) ∩
        {y | 0 ≤ y (infinityRC k)} := by
      ext y
      simp only [ray, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨fun D => ?_, ?_⟩
        · rw [Pi.smul_apply, Pi.smul_apply, hc, smul_eq_mul, smul_eq_mul, mul_one]
        · rwa [Pi.smul_apply, hc, smul_eq_mul, mul_one]
      · rintro ⟨h1, h2⟩
        exact ⟨y (infinityRC k), h2, funext fun D => by rw [h1 D, Pi.smul_apply, smul_eq_mul]⟩
    rw [h]
    exact (isClosed_iInter fun D => isClosed_eq (continuous_apply D)
      ((continuous_apply (infinityRC k)).mul continuous_const)).inter
      (isClosed_le (continuous_const : Continuous fun _ : CurveSpace (projectiveLine k) => (0 : ℝ))
        (continuous_apply (infinityRC k)))
  have hr : Set.range (intersectionDataProjectiveLine k).curveClass = {c} := by
    ext y
    refine ⟨?_, fun hy => ⟨C, hy.symm⟩⟩
    rintro ⟨C', rfl⟩
    rw [Subsingleton.elim C' C]
    rfl
  have hsub : (Submodule.span (Nonneg ℝ) (Set.range (intersectionDataProjectiveLine k).curveClass) :
      Set (CurveSpace (projectiveLine k))) ⊆ ray c := by
    intro y hy
    rw [hr] at hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨a.1, a.2, rfl⟩
  exact closure_minimal hsub hclosed hz

/-! ## F2 for S04 -/

/-- The conclusion of the cone theorem holds for `(ℙ¹, 0)`, with the only curve `C` of `ℙ¹`: the cone of curves is the ray of `[C]`, the ray is extremal and `(K + Δ) · C = -2 < 0`. -/
theorem projectiveLinePairModel_coneDecomposition :
    ConeDecomposition (projectiveLinePairModel k) := by
  let C0 : Curve (projectiveLine k) := default
  have hneg : (projectiveLinePairModel k).I.dot (projectiveLinePairModel k).P.KΔ C0 < 0 := by
    change (intersectionDataProjectiveLine k).dot ((projectiveLineCanonical k).K.toReal + 0) C0 < 0
    rw [add_zero, dot_projectiveLineCanonical]
    norm_num
  have hmem : (intersectionDataProjectiveLine k).curveClass C0 ∈
      (intersectionDataProjectiveLine k).coneOfCurves :=
    subset_closure (Submodule.subset_span ⟨C0, rfl⟩)
  refine ⟨PUnit.{u + 1}, inferInstance, fun _ => C0, fun _ => hneg, fun z => ⟨fun hz => ?_, ?_⟩,
    fun _ => ⟨⟨(intersectionDataProjectiveLine k).curveClass C0, hmem, ?_, ?_⟩, rfl⟩,
    fun _ _ _ _ => Set.toFinite _⟩
  · obtain ⟨t, ht, rfl⟩ := mem_ray_of_mem_coneOfCurves C0 hz
    refine ⟨0, (intersectionDataProjectiveLine k).coneOfCurves.zero_mem, le_rfl, Finset.univ,
      fun _ => t, fun _ => ht, ?_⟩
    rw [zero_add, Finset.univ_unique, Finset.sum_singleton]
    rfl
  · rintro ⟨y, hy, -, s, t, ht, rfl⟩
    refine (intersectionDataProjectiveLine k).coneOfCurves.add_mem hy
      ((intersectionDataProjectiveLine k).coneOfCurves.sum_mem fun i _ => ?_)
    exact (intersectionDataProjectiveLine k).coneOfCurves.smul_mem (ht i) hmem
  · intro h0
    have h1 := congrFun h0 (infinityRC k)
    rw [curveClass_infinityRC] at h1
    exact one_ne_zero h1
  · intro a b ha hb _
    exact ⟨mem_ray_of_mem_coneOfCurves C0 ha, mem_ray_of_mem_coneOfCurves C0 hb⟩

/-- F2 for S04: the model `(ℙ¹, 0)` is a projective klt pair, and the conclusion of the cone theorem holds for it. -/
theorem projectiveLinePairModel_coneTheorem :
    IsKlt (projectiveLinePairModel k).P ∧ ConeDecomposition (projectiveLinePairModel k) :=
  ⟨projectiveLinePair_isKlt, projectiveLinePairModel_coneDecomposition⟩

/-! ## F2 for S33 -/

/-- The model `(ℙ¹, [0] + [∞])` is minimal: `K + Δ = [0] - [∞]` has degree zero, so it is nef. -/
theorem projectiveLineLcModel_isMinimal : IsMinimal (projectiveLineLcModel k) :=
    fun (C : Curve (projectiveLine k)) => by
  change 0 ≤ (intersectionDataProjectiveLine k).dot (projectiveLineLcPair k).KΔ C
  rw [intersectionDataProjectiveLine_dot, projectiveLineLcPair_KΔ, curveDegree_add,
    curveDegree_single_projectiveLine, curveDegree_single_projectiveLine]
  norm_num

/-- F2 for S33 in dimension one: the model `(ℙ¹, [0] + [∞])` is a projective lc pair of dimension one with `K + Δ` pseudo-effective, and it is a minimal model of itself. -/
theorem projectiveLineLcModel_minimalModelConj :
    (projectiveLineLcModel k).X.dim = 1 ∧ IsLc (projectiveLineLcModel k).P ∧
      IsPseudoEffective (projectiveLineLcModel k).P.KΔ ∧
        ∃ B, IsMinimalModel (projectiveLineLcModel k) B :=
  ⟨projectiveLine_dim k, projectiveLineLcPair_isLc, projectiveLineLcPair_isPseudoEffective,
    _, isMinimalModel_self projectiveLineLcPair_isLc projectiveLineLcModel_isMinimal⟩

end MinimalModel
