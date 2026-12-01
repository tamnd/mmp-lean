/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectivePlaneF2
import MinimalModel.Fidelity.ProjectiveSpaceCanonical
import MinimalModel.ForMathlib.AdjoinSimpleTop

/-!
# Fidelity: the check F2 of S09 on the projective plane

Check F2 of spec 06.3 asks for an instance of the hypotheses of each statement. This file gives an instance of S09 (`LengthOfExtremalRays`) on the projective plane `ℙ²` over a field `k` of characteristic zero. The model is `(ℙ², 0)` with the canonical divisor `K = -3 L` (`projectivePlanePairModel`).

* The projective plane `ℙ²` is the projective space `ℙⁿ⁺¹` with `n = 1`, and its charts are the charts of `ℙ²` as a projective space. Both definitions give the same scheme. So the Hartogs property of `ℙⁿ⁺¹` holds on `ℙ²` (`isHartogsAt_projectivePlane`). The canonical divisor of `ℙ²` is the canonical divisor of `ℙⁿ⁺¹` with `n = 1` (`projectivePlaneCanonical_eq`), because the line `X₀ = 0` is the hyperplane `X₀ = 0`. So the pair `(ℙ², 0)` is klt (`projectivePlanePair_isKlt`).
* The line `L` given by `X₁ = 0` is a rational curve (`lineCurve_isRational`). On `L`, the function `u = X₀ / X₂` is transcendental over `k`, and each function on `L` is a quotient of two polynomials in `u`.
* The cone of curves of `ℙ²` is the ray of `[L]`. So each extremal ray is the ray of `[L]` (`ray_generator_eq_projectivePlane`), and the ray of `[L]` is an extremal ray with `K · L = -3 < 0` (`lineExtremalRay`).
* F2 for S09: the pair `(ℙ², 0)` is klt, it has a `K`-negative extremal ray, and the conclusion of S09 holds for each `K`-negative extremal ray, with the curve `L`. The length is `-K · L = 3 ≤ 4 = 2 dim ℙ²` (`projectivePlanePairModel_lengthOfExtremalRays`).

The general facts about a field `k(u)` are in `MinimalModel/ForMathlib/AdjoinSimpleTop.lean`.
-/

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The pair `(ℙ², 0)` is klt -/

section Klt

/-- The projective plane has the Hartogs property at each point: a rational function with no pole along the prime divisors through `x` is regular at `x`. The projective plane is the projective space `ℙⁿ⁺¹` with `n = 1`. -/
theorem isHartogsAt_projectivePlane (x : (projectivePlane k).toScheme) : IsHartogsAt x :=
  isHartogsAt_projectiveSpace (n := 2) x

/-- The line `X₀ = 0` of `ℙ²` is the hyperplane `X₀ = 0` of `ℙⁿ⁺¹` with `n = 1`. -/
theorem planeLine_zero_eq_hyperplane : planeLine k 0 = hyperplane k 1 0 :=
  (eq_planeLine_of_notMem (hyperplane_notMem (k := k) (n := 1) 0)).symm

/-- The form `dT₀ ∧ dT₁` of the chart `0` of `ℙ²` is the form of the chart `0` of `ℙⁿ⁺¹` with `n = 1`. -/
theorem planeChartForm_zero_eq_spaceChartForm : planeChartForm k 0 = spaceChartForm k 2 0 := by
  rw [planeChartForm, planeWedge, spaceChartForm, spaceWedge_eq]
  congr 1
  funext i
  change KaehlerDifferential.D k _ (![planeCoord k 0 0, planeCoord k 0 1] (planeIndex i)) =
    KaehlerDifferential.D k _ (spaceCoord k 2 0 (planeIndex i))
  generalize planeIndex i = m
  fin_cases m <;> rfl

/-- The canonical divisor `-3 L` of `ℙ²` is the canonical divisor of `ℙⁿ⁺¹` with `n = 1`. -/
theorem projectivePlaneCanonical_eq :
    projectivePlaneCanonical k = projectiveSpaceCanonical k 1 := by
  have hK : (projectivePlaneCanonical k).K = (projectiveSpaceCanonical k 1).K := by
    rw [projectivePlaneCanonical_K, planeLine_zero_eq_hyperplane]
    rfl
  have hω : (projectivePlaneCanonical k).ω = (projectiveSpaceCanonical k 1).ω :=
    planeChartForm_zero_eq_spaceChartForm
  generalize projectivePlaneCanonical k = K₁ at hK hω
  generalize projectiveSpaceCanonical k 1 = K₂ at hK hω
  cases K₁
  cases K₂
  cases hK
  cases hω
  rfl

/-- At each point of `ℙ²`, the form of the canonical divisor is a unit times a top form of functions that are regular at the point. -/
theorem projectivePlaneCanonical_isGeneratedAt (x : (projectivePlane k).toScheme) :
    (projectivePlaneCanonical k).IsGeneratedAt x := by
  rw [projectivePlaneCanonical_eq]
  exact projectiveSpaceCanonical_isGeneratedAt (n := 1) x

/-- The pair `(ℙ², 0)` is canonical. -/
theorem projectivePlanePair_isCanonical : IsCanonical (projectivePlanePair k) :=
  (projectivePlanePair k).isCanonical_of_generatedAt rfl projectivePlaneCanonical_isGeneratedAt
    isHartogsAt_projectivePlane

/-- The pair `(ℙ², 0)` is klt. -/
theorem projectivePlanePair_isKlt : IsKlt (projectivePlanePair k) :=
  (projectivePlanePair k).isKlt_of_generatedAt rfl projectivePlaneCanonical_isGeneratedAt
    isHartogsAt_projectivePlane

/-- The pair `(ℙ², 0)` is lc. -/
theorem projectivePlanePair_isLc : IsLc (projectivePlanePair k) :=
  (projectivePlanePair k).isLc_of_generatedAt rfl projectivePlaneCanonical_isGeneratedAt
    isHartogsAt_projectivePlane

end Klt

/-! ## The line is a rational curve -/

section Rational

/-- The line `L` given by `X₁ = 0` is a rational curve. The function `u = X₀ / X₂` on `L` is transcendental over `k`, and each function on `L` is a quotient of two polynomials in `u`. -/
theorem lineCurve_isRational : (lineCurve k).IsRational := by
  let L : (projectivePlane k).toScheme := (lineCurve k).1
  let κ := (projectivePlane k).toScheme.residueField L
  let : Algebra k κ := ((projectivePlane k).toResidueField L).toAlgebra
  let y₂ : (affinePlane k).toScheme := (coordDivisor k 1).1
  have hL2 : chartHom 2 y₂ = L :=
    congrArg Subtype.val (eq_planeChartDivisor_coord_of_notMem (k := k) (j := 2) (l := 1) rfl
      (planeLine_notMem 1)).symm
  let hs : L ⤳ chartHom 2 y₂ := specializes_of_eq hL2.symm
  let ρ : PlaneRing k →+* κ := ((projectivePlane k).toScheme.residue L).hom.comp (chartGerm 2 y₂ hs)
  let u : κ := ρ (X 0)
  let π : PlaneRing k →ₐ[k] Polynomial k := MvPolynomial.aeval ![Polynomial.X, 0]
  have hρ : ∀ f, ρ f = Polynomial.aeval u (π f) := fun f => by
    have h := MvPolynomial.ringHom_ext (f := ρ)
      (g := (Polynomial.aeval u).toRingHom.comp π.toRingHom) (fun c => ?_) (fun i => ?_)
    · exact congrArg (fun g : PlaneRing k →+* κ => g f) h
    · change (projectivePlane k).toScheme.residue L (chartGerm 2 y₂ hs (C c)) =
        Polynomial.aeval u (π (C c))
      rw [residue_chartGerm_C, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.aeval_C]
      rfl
    · fin_cases i
      · change u = Polynomial.aeval u (π (X 0))
        simp [π]
      · change (projectivePlane k).toScheme.residue L (chartGerm 2 y₂ hs (X 1)) =
          Polynomial.aeval u (π (X 1))
        have h1 : π (X 1) = 0 := by simp [π]
        rw [h1, map_zero]
        exact (residue_chartGerm_eq_zero_iff 2 y₂ hL2 (X 1)).mpr (Ideal.subset_span rfl)
  have htrans : ∀ q : Polynomial k, Polynomial.aeval u q = 0 → q = 0 := fun q hq => by
    have hπq : π (Polynomial.aeval (X 0 : PlaneRing k) q) = q := by
      rw [← Polynomial.aeval_algHom_apply]
      simp [π]
    rw [← hπq, ← hρ] at hq
    have hm := (residue_chartGerm_eq_zero_iff 2 y₂ hL2 _).mp hq
    change _ ∈ Ideal.span {X 1} at hm
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hm
    rw [← hπq, hr, map_mul]
    simp [π]
  have hgen : ∀ z : κ, ∃ p q : Polynomial k,
      Polynomial.aeval u q ≠ 0 ∧ z * Polynomial.aeval u q = Polynomial.aeval u p := fun z => by
    obtain ⟨a, b, hb, hab⟩ := exists_residue_chartGerm 2 y₂ hL2 z
    refine ⟨π a, π b, ?_, ?_⟩
    · rw [← hρ]
      exact hb
    · rw [← hρ, ← hρ]
      exact hab
  exact ⟨u, Transcendental.of_forall_aeval_eq_zero htrans,
    IntermediateField.adjoin_simple_eq_top_of_forall hgen⟩

end Rational

/-! ## The extremal rays of the projective plane -/

section Rays

/-- The ray of a positive multiple of `z` is the ray of `z`. -/
theorem ray_smul_of_pos {X : NormalVariety k} {z : CurveSpace X} {t : ℝ} (ht : 0 < t) :
    ray (t • z) = ray z := by
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s * t, mul_nonneg hs ht.le, by rw [smul_smul]⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s / t, div_nonneg hs ht.le, ?_⟩
    rw [smul_smul, div_mul_cancel₀ s ht.ne']

variable [CharZero k]

/-- Each extremal ray of `ℙ²` is the ray of the class of the line `L` given by `X₁ = 0`. -/
theorem ray_generator_eq_projectivePlane (R : ExtremalRay (planeIntersectionData k)) :
    ray R.generator = ray ((planeIntersectionData k).curveClass (lineCurve k)) := by
  obtain ⟨t, ht, hR⟩ := mem_ray_of_mem_coneOfCurves_projectivePlane R.mem
  have ht0 : t ≠ 0 := fun h => R.ne_zero (by rw [hR, h, zero_smul])
  rw [hR, ray_smul_of_pos (lt_of_le_of_ne ht (Ne.symm ht0))]

variable (k) in
/-- The ray of the class of the line `L` given by `X₁ = 0` is an extremal ray of `ℙ²`. -/
def lineExtremalRay : ExtremalRay (planeIntersectionData k) where
  generator := (planeIntersectionData k).curveClass (lineCurve k)
  mem := curveClass_lineCurve_mem_coneOfCurves
  ne_zero h0 := by
    have h1 := congrFun h0 (lineRC k)
    rw [curveClass_lineCurve, degreeClass_lineRC] at h1
    exact one_ne_zero h1
  isExtremal _ _ ha hb _ :=
    ⟨mem_ray_of_mem_coneOfCurves_projectivePlane ha, mem_ray_of_mem_coneOfCurves_projectivePlane hb⟩

/-- The extremal ray of `L` is `K`-negative: `K · L = -3 < 0`. -/
theorem lineExtremalRay_generator_KΔR :
    (lineExtremalRay k).generator (projectivePlanePairModel k).P.KΔR = -3 :=
  dot_projectivePlaneCanonical_lineCurve

end Rays

/-! ## The check F2 of S09 -/

section Length

variable [CharZero k]

/-- The length of the extremal ray of `L` on `(ℙ², 0)` is `-K · L = 3`, and `3 ≤ 4 = 2 dim ℙ²`. -/
theorem neg_dot_lineCurve_le :
    -(projectivePlanePairModel k).I.dot (projectivePlanePairModel k).P.KΔ (lineCurve k) = 3 ∧
      (3 : ℝ) ≤ 2 * ((projectivePlanePairModel k).X.dim : ℝ) := by
  refine ⟨by rw [neg_eq_iff_eq_neg]; exact dot_projectivePlaneCanonical_lineCurve, ?_⟩
  change (3 : ℝ) ≤ 2 * ((projectivePlane k).dim : ℝ)
  rw [projectivePlane_dim]
  norm_num

/-- F2 for S09 (`LengthOfExtremalRays`): the model `(ℙ², 0)` satisfies the hypotheses, and the conclusion holds for it. The pair is klt, and the ray of the class of the line `L` given by `X₁ = 0` is a `K`-negative extremal ray. Each `K`-negative extremal ray is the ray of `[L]`, the curve `L` is rational, and the length is `-K · L = 3 ≤ 4 = 2 dim ℙ²`. -/
theorem projectivePlanePairModel_lengthOfExtremalRays :
    IsKlt (projectivePlanePairModel k).P ∧
      (∃ R : ExtremalRay (projectivePlanePairModel k).I,
        R.generator (projectivePlanePairModel k).P.KΔR < 0) ∧
      (-(projectivePlanePairModel k).I.dot (projectivePlanePairModel k).P.KΔ (lineCurve k) = 3 ∧
        (3 : ℝ) ≤ 2 * ((projectivePlanePairModel k).X.dim : ℝ)) ∧
      ∀ R : ExtremalRay (projectivePlanePairModel k).I,
        R.generator (projectivePlanePairModel k).P.KΔR < 0 →
        ∃ C : Curve (projectivePlanePairModel k).X, C.IsRational ∧
          ray R.generator = ray ((projectivePlanePairModel k).I.curveClass C) ∧
          0 < -(projectivePlanePairModel k).I.dot (projectivePlanePairModel k).P.KΔ C ∧
          -(projectivePlanePairModel k).I.dot (projectivePlanePairModel k).P.KΔ C ≤
            2 * ((projectivePlanePairModel k).X.dim : ℝ) := by
  obtain ⟨h3, h4⟩ := neg_dot_lineCurve_le (k := k)
  refine ⟨projectivePlanePair_isKlt, ⟨lineExtremalRay k, ?_⟩, ⟨h3, h4⟩, fun R _ =>
    ⟨lineCurve k, lineCurve_isRational, ray_generator_eq_projectivePlane R, ?_, ?_⟩⟩
  · rw [lineExtremalRay_generator_KΔR]
    norm_num
  · rw [h3]
    norm_num
  · rw [h3]
    exact h4

end Length

end MinimalModel
