/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.TrivialityAttacks
import MinimalModel.Fidelity.ProjectivePlaneLength
import MinimalModel.Statements.Foundations

/-!
# Fidelity: the checks F2, F3 and F4 of S02, S06 and S07

Checks F2, F3 and F4 of spec 06.3 for the statements S02 (`KawamataViehweg`), S06 (`ContractionTheorem`) and S07 (`RationalityTheorem`) of milestone S1. The models are the point `Spec k` and the projective plane `(ℙ², 0)` over a field `k` of characteristic zero, with the canonical divisor `K = -3 L` and the line `L` given by `X₀ = 0`.

* F2 for S07: `(ℙ², 0)` is klt, `K` is Cartier and not nef, and `L` is ample. For a curve `C` of degree `d`, `(L + t K) · C = (1 - 3 t) d`, so the nef threshold of `K` with respect to `L` is `1 / 3` (`nefThreshold_projectivePlane`). Its denominator is `3 = 1 · (dim ℙ² + 1)` (`projectivePlanePairModel_rationalityTheorem`).
* F3 for S07: the variant with the bound `a · dim X` in place of `a · (dim X + 1)` is false on `ℙ²`, since `1 / 3` has no denominator at most `2` (`not_rationalityTheoremDim`).
* F2 for S06: the whole cone of curves of `ℙ²` is an extremal face (`coneFace`). It is `K`-negative, since it is the ray of `[L]` and `K · L = -3` (`coneFace_isNegative`). The structure morphism `ℙ² → Spec k` is a contraction of this face (`isContractionOfFace_coneFace`, `projectivePlanePairModel_contractionTheorem`).
* F3 for S06: the zero cone of `ℙ²` is an extremal face too (`zeroFace`), and it is `K`-negative for empty reasons. A contraction of it contracts no curve. So the variant of S06 in which the contraction contracts each curve is false (`not_contractionTheoremAll`).
* F2 for S02: the point `Spec k` with the boundary `0`, the identity of `Spec k` as `π` and the divisors `N = 0` and `M = 0` meets the hypotheses of S02 (`pointPair_kawamataViehweg_hypotheses`). The point has no curves and no prime divisors, so the relative conditions hold for empty reasons. This instance is degenerate: `π` has relative dimension zero.
* F4 for S02: on `ℙ²` over `Spec k`, the structure morphism contracts the line `X₁ = 0`, and the intersection numbers of `IsRIntersectionNumber` are the products of the degrees. So `-L` is not nef over `Spec k` (`not_isNefRel_neg_planeLine`), `L` is not numerically trivial over `Spec k` (`not_isNumTrivialRel_planeLine`), and `0` is not big over `Spec k` (`not_isBigRel_zero_projectivePlane`). The relative conditions of S02 do not hold for each divisor.
-/

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## S07: the nef threshold on the projective plane -/

section Rationality

/-- An effective `ℝ`-divisor of `ℙ²` has a degree that is not negative. -/
theorem planeDegreeReal_nonneg {E : Divisor ℝ (projectivePlane k)} (hE : 0 ≤ E) :
    0 ≤ planeDegreeReal k E := by
  unfold planeDegreeReal
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_nonneg fun P _ => smul_nonneg ?_ (Nat.cast_nonneg _)
  simpa using Finsupp.le_def.mp hE P

/-- The degree of `L + t K` on `ℙ²` is `1 - 3 t`, for the line `L` given by `X₀ = 0`. -/
theorem planeDegreeReal_planeLine_add_smul_KΔ (t : ℝ) :
    planeDegreeReal k (Divisor.toReal (Finsupp.single (planeLine k 0) (1 : ℤ)) +
      t • (projectivePlanePair k).KΔ) = 1 - 3 * t := by
  rw [map_add, map_smul, planeDegreeReal_toReal, planeDegree_planeLine,
    planeDegreeReal_projectivePlanePair_KΔ, smul_eq_mul]
  push_cast
  ring

variable [CharZero k]

/-- The canonical divisor of `ℙ²` is not nef: `K · L = -3 < 0`. -/
theorem projectivePlanePair_not_isNef : ¬ IsNef (planeIntersectionData k) (projectivePlanePair k).KΔ := by
  intro h
  have h1 := h (lineCurve k)
  rw [dot_projectivePlaneCanonical_lineCurve] at h1
  norm_num at h1

/-- The nef threshold of `K` with respect to the line `L` given by `X₀ = 0` is `1 / 3`: the divisor `L + t K` is nef exactly when `0 ≤ 1 - 3 t`. -/
theorem nefThreshold_projectivePlane :
    nefThreshold (planeIntersectionData k) (Divisor.toReal (Finsupp.single (planeLine k 0) (1 : ℤ)))
      (projectivePlanePair k).KΔ = 1 / 3 := by
  have hset : {t : ℝ | 0 ≤ t ∧ IsNef (planeIntersectionData k)
      (Divisor.toReal (Finsupp.single (planeLine k 0) (1 : ℤ)) + t • (projectivePlanePair k).KΔ)} =
      Set.Icc 0 (1 / 3) := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_Icc, IsNef, planeIntersectionData_dot,
      planeDegreeReal_planeLine_add_smul_KΔ]
    constructor
    · rintro ⟨h0, h⟩
      refine ⟨h0, ?_⟩
      have h1 := h (lineCurve k)
      rw [planeCurveDegree_lineCurve, Int.cast_one, mul_one] at h1
      linarith
    · rintro ⟨h0, h1⟩
      exact ⟨h0, fun C => mul_nonneg (by linarith) (by exact_mod_cast planeCurveDegree_nonneg C)⟩
  unfold nefThreshold
  rw [hset, csSup_Icc (by norm_num)]

/-- F2 for S07 (`RationalityTheorem`): the model `(ℙ², 0)` with `a = 1` and the line `L` given by `X₀ = 0` as `H` meets the hypotheses, and the conclusion holds for it. The pair is klt, `K` is Cartier and not nef, and `L` is ample. The nef threshold is `1 / 3`, with the denominator `3 = 1 · (dim ℙ² + 1)`. -/
theorem projectivePlanePairModel_rationalityTheorem :
    IsKlt (projectivePlanePairModel k).P ∧
      ¬ IsNef (projectivePlanePairModel k).I (projectivePlanePairModel k).P.KΔ ∧
      (∃ E : Divisor ℤ (projectivePlanePairModel k).X, IsCartier E ∧
        ((1 : ℕ) : ℝ) • (projectivePlanePairModel k).P.KΔ = E.toReal) ∧
      IsRelAmple (Finsupp.single (planeLine k 0) (1 : ℤ)) (projectivePlanePairModel k).X.str ∧
      ∃ u v : ℕ, 0 < v ∧ v ≤ 1 * ((projectivePlanePairModel k).X.dim + 1) ∧
        nefThreshold (projectivePlanePairModel k).I
            (Divisor.toReal (Finsupp.single (planeLine k 0) (1 : ℤ)))
            (projectivePlanePairModel k).P.KΔ / ((1 : ℕ) : ℝ) = (u : ℝ) / v := by
  refine ⟨projectivePlanePair_isKlt, projectivePlanePair_not_isNef,
    ⟨Finsupp.single (planeLine k 0) (-3 : ℤ), isCartier_projectivePlane _,
      by rw [Nat.cast_one, one_smul]; exact projectivePlanePair_KΔ⟩,
    isRelAmple_planeLine, 1, 3, by norm_num, ?_, ?_⟩
  · change 3 ≤ 1 * ((projectivePlane k).dim + 1)
    simp [projectivePlane_dim]
  · change nefThreshold (planeIntersectionData k) _ (projectivePlanePair k).KΔ / ((1 : ℕ) : ℝ) = _
    rw [nefThreshold_projectivePlane]
    norm_num

variable (k)

/-- A wrong variant of S07 (`RationalityTheorem`): the bound `a · dim X` on the denominator in place of `a · (dim X + 1)`. It is false on `ℙ²` (`not_rationalityTheoremDim`). -/
def RationalityTheoremDim [IsAlgClosed k] : Prop :=
  ∀ A : PairModel k, IsKlt A.P → ¬ IsNef A.I A.P.KΔ → ∀ a : ℕ, 0 < a →
    (∃ E : Divisor ℤ A.X, IsCartier E ∧ (a : ℝ) • A.P.KΔ = E.toReal) →
    ∀ H : Divisor ℤ A.X, IsRelAmple H A.X.str →
      ∃ u v : ℕ, 0 < v ∧ v ≤ a * A.X.dim ∧ nefThreshold A.I H.toReal A.P.KΔ / a = (u : ℝ) / v

/-- F3 for S07: the variant with the bound `a · dim X` is false. On `ℙ²` with `a = 1` and `H = L`, the nef threshold is `1 / 3`, and `1 / 3 = u / v` needs `v = 3 u`, so `v ≥ 3 > 2 = dim ℙ²`. So the bound `a · (dim X + 1)` of S07 is sharp on `ℙ²`. -/
theorem not_rationalityTheoremDim [IsAlgClosed k] : ¬ RationalityTheoremDim k := by
  intro h
  obtain ⟨hklt, hnef, hE, hH, -⟩ := projectivePlanePairModel_rationalityTheorem (k := k)
  obtain ⟨u, v, hv, hle, heq⟩ := h (projectivePlanePairModel k) hklt hnef 1 one_pos hE _ hH
  change v ≤ 1 * (projectivePlane k).dim at hle
  rw [projectivePlane_dim] at hle
  change nefThreshold (planeIntersectionData k) _ (projectivePlanePair k).KΔ / ((1 : ℕ) : ℝ) = _ at heq
  rw [nefThreshold_projectivePlane, Nat.cast_one, div_one] at heq
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  rw [eq_div_iff hv'.ne'] at heq
  have h3 : (v : ℝ) = 3 * u := by linarith
  have h3' : v = 3 * u := by exact_mod_cast h3
  omega

end Rationality

/-! ## S06: the contraction of the cone of curves of the projective plane -/

section Contraction

variable [CharZero k]

variable (k) in
/-- The cone of curves of `ℙ²` as an extremal face of itself. -/
def coneFace : ExtremalFace (planeIntersectionData k) where
  carrier := (planeIntersectionData k).coneOfCurves
  le := le_rfl
  isFace _ _ ha hb _ := ⟨ha, hb⟩

variable (k) in
/-- The zero cone of `ℙ²` as an extremal face. The cone of curves of `ℙ²` is the ray of `[L]`, so a sum of two classes of the cone is zero only when both are zero. -/
def zeroFace : ExtremalFace (planeIntersectionData k) where
  carrier := ⊥
  le := bot_le
  isFace a b ha hb hab := by
    obtain ⟨s, hs, rfl⟩ := mem_ray_of_mem_coneOfCurves_projectivePlane ha
    obtain ⟨t, ht, rfl⟩ := mem_ray_of_mem_coneOfCurves_projectivePlane hb
    rw [Submodule.mem_bot, ← add_smul, smul_eq_zero] at hab
    have hst : s + t = 0 := hab.resolve_right curveClass_lineCurve_ne_zero
    have hs0 : s = 0 := by linarith
    have ht0 : t = 0 := by linarith
    subst hs0
    subst ht0
    constructor <;> simp

/-- The cone of curves of `ℙ²` is a `K`-negative face: a nonzero class of it is `t [L]` with `t > 0`, and `K · L = -3`. -/
theorem coneFace_isNegative : (coneFace k).IsNegative (projectivePlanePairModel k).P.KΔR := by
  intro z hz hz0
  obtain ⟨t, ht, rfl⟩ := mem_ray_of_mem_coneOfCurves_projectivePlane hz
  have ht0 : 0 < t := lt_of_le_of_ne ht fun h => hz0 (by rw [← h, zero_smul])
  have h3 : (planeIntersectionData k).curveClass (lineCurve k)
      (projectivePlanePairModel k).P.KΔR = -3 :=
    lineExtremalRay_generator_KΔR
  rw [Pi.smul_apply, smul_eq_mul, h3]
  exact mul_neg_of_pos_of_neg ht0 (by norm_num)

/-- The zero face of `ℙ²` is `K`-negative, because it has no nonzero class. -/
theorem zeroFace_isNegative : (zeroFace k).IsNegative (projectivePlanePairModel k).P.KΔR :=
  fun _ hz hz0 => absurd ((Submodule.mem_bot _).mp hz) hz0

/-- The structure morphism `ℙ² → Spec k` is a contraction of the face `coneFace`: `Spec k` is projective, the morphism is a contraction, and it contracts each curve, whose class is in the cone of curves. -/
theorem isContractionOfFace_coneFace :
    IsContractionOfFace (projectivePlanePairModel k) (coneFace k) (pointVariety k)
      (projectivePlane k).str :=
  ⟨Category.comp_id _, pointVariety_isProjective k, isContraction_projectivePlane_str,
    fun C => iff_of_true (isContracted_projectivePlane_str C)
      ((planeIntersectionData k).curveClass_mem_coneOfCurves C)⟩

/-- F2 for S06 (`ContractionTheorem`): the model `(ℙ², 0)` with the face `coneFace` meets the hypotheses. The pair is klt and the face is `K`-negative. The structure morphism `ℙ² → Spec k` is a contraction of the face, the first part of the conclusion. -/
theorem projectivePlanePairModel_contractionTheorem :
    IsKlt (projectivePlanePairModel k).P ∧
      (coneFace k).IsNegative (projectivePlanePairModel k).P.KΔR ∧
      IsContractionOfFace (projectivePlanePairModel k) (coneFace k) (pointVariety k)
        (projectivePlane k).str :=
  ⟨projectivePlanePair_isKlt, coneFace_isNegative, isContractionOfFace_coneFace⟩

variable (k)

/-- A wrong variant of S06 (`ContractionTheorem`): the contraction of each negative extremal face contracts each curve. It is false on `ℙ²` with the zero face (`not_contractionTheoremAll`). -/
def ContractionTheoremAll [IsAlgClosed k] : Prop :=
  ∀ A : PairModel k, IsKlt A.P → ∀ F : ExtremalFace A.I, F.IsNegative A.P.KΔR →
    ∃ (Z : NormalVariety k) (f : A.X.toScheme ⟶ Z.toScheme), IsContractionOfFace A F Z f ∧
      ∀ C : Curve A.X, IsContracted f C

/-- F3 for S06: the variant in which the contraction contracts each curve is false. On `ℙ²` the zero face is `K`-negative, and a contraction of it contracts a curve only when the class of the curve is zero. The class of a line is not zero. So the condition of S06 that `f` contracts exactly the curves with class in `F` has content. -/
theorem not_contractionTheoremAll [IsAlgClosed k] : ¬ ContractionTheoremAll k := by
  intro h
  obtain ⟨Z, f, ⟨-, -, -, hC⟩, hall⟩ :=
    h (projectivePlanePairModel k) projectivePlanePair_isKlt (zeroFace k) zeroFace_isNegative
  exact curveClass_lineCurve_ne_zero ((Submodule.mem_bot _).mp ((hC (lineCurve k)).mp (hall _)))

end Contraction

/-! ## S02: the point and the relative conditions on the projective plane -/

section Vanishing

variable (k) in
/-- F2 for S02 (`KawamataViehweg`): the point `Spec k` with the boundary `0`, the identity of `Spec k` as `π` and the divisors `N = 0` and `M = 0` meets the hypotheses. The point has no curves and no prime divisors, so the relative conditions hold for empty reasons, and `0` is ample over the point. -/
theorem pointPair_kawamataViehweg_hypotheses :
    IsKlt (pointPair k) ∧ (pointPair k).IsRationalBoundary ∧
      LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of k))) ∧
      (pointVariety k).str ≫ 𝟙 (Spec (CommRingCat.of k)) = (pointVariety k).str ∧
      IsProjectiveHom (X := pointVariety k) (pointVariety k).str ∧
      IsQCartier (0 : Divisor ℤ (pointVariety k)).toRat ∧ IsQCartier (0 : Divisor ℚ (pointVariety k)) ∧
      IsNefRel (0 : Divisor ℚ (pointVariety k)).ratToReal (pointVariety k).str ∧
      IsBigRel (0 : Divisor ℚ (pointVariety k)).ratToReal (pointVariety k).str ∧
      IsNumTrivialRel ((0 : Divisor ℤ (pointVariety k)).toReal - (pointPair k).KΔ -
        (0 : Divisor ℚ (pointVariety k)).ratToReal) (pointVariety k).str :=
  ⟨pointPair_isKlt k, pointPair_isRationalBoundary k,
    MorphismProperty.id_mem @LocallyOfFiniteType _, Category.comp_id _, pointVariety_isProjective k,
    ⟨1, one_pos, 0, isCartier_of_isEmpty _, Subsingleton.elim _ _⟩,
    ⟨1, one_pos, 0, isCartier_of_isEmpty _, Subsingleton.elim _ _⟩,
    fun C => isEmptyElim C,
    ⟨0, 0, isAmple_of_isEmpty (pointVariety_isProjective k) 0, le_rfl, rLinEquiv_of_isEmpty _ _⟩,
    fun C => isEmptyElim C⟩

/-- F4 for S02: on `ℙ²`, the divisor `0` is not big over `Spec k`. A divisor that is ample over `Spec k` has a positive degree, an effective divisor has a degree that is not negative, and `ℝ`-linearly equivalent divisors have the same degree. -/
theorem not_isBigRel_zero_projectivePlane :
    ¬ IsBigRel (0 : Divisor ℝ (projectivePlane k)) (projectivePlane k).str := by
  rintro ⟨A, E, ⟨N, r, B, hN, hr, hB, hlin⟩, hE, hlin0⟩
  have h1 := hlin0.planeDegreeReal_eq
  have h2 := hlin.planeDegreeReal_eq
  rw [map_zero, map_add] at h1
  rw [map_sum] at h2
  have hpos : 0 < ∑ i, planeDegreeReal k (r i • (B i).toReal) := by
    refine Finset.sum_pos (fun i _ => ?_) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
    rw [map_smul, planeDegreeReal_toReal, smul_eq_mul]
    exact mul_pos (hr i) (by exact_mod_cast planeDegree_pos_of_isRelAmple (hB i))
  have hE' := planeDegreeReal_nonneg hE
  linarith

variable [CharZero k]

/-- On `ℙ²`, the line `X₁ = 0` has the intersection number `t` with the divisor `t L`, for the line `L` given by `X₀ = 0`. -/
theorem isRIntersectionNumber_smul_planeLine (t : ℝ) :
    IsRIntersectionNumber (t • Divisor.toReal (Finsupp.single (planeLine k 0) (1 : ℤ))) (lineCurve k) t := by
  have h := isIntersectionNumber_projectivePlane (Finsupp.single (planeLine k 0) (1 : ℤ)) (lineCurve k)
  rw [planeDegree_planeLine, planeCurveDegree_lineCurve, mul_one] at h
  exact ⟨1, fun _ => t, fun _ => Finsupp.single (planeLine k 0) 1, fun _ => 1,
    fun _ => isCartier_projectivePlane _, fun _ => h, by simp, by simp⟩

/-- F4 for S02: on `ℙ²`, the divisor `-L` is not nef over `Spec k`. The structure morphism contracts the line `X₁ = 0`, and its intersection number with `-L` is `-1`. -/
theorem not_isNefRel_neg_planeLine :
    ¬ IsNefRel ((-1 : ℝ) • Divisor.toReal (Finsupp.single (planeLine k 0) (1 : ℤ)))
      (projectivePlane k).str := by
  intro h
  have h1 := h (lineCurve k) (isContracted_projectivePlane_str _) (-1)
    (isRIntersectionNumber_smul_planeLine (-1))
  norm_num at h1

/-- F4 for S02: on `ℙ²`, the divisor `L` is not numerically trivial over `Spec k`. The structure morphism contracts the line `X₁ = 0`, and its intersection number with `L` is `1`. -/
theorem not_isNumTrivialRel_planeLine :
    ¬ IsNumTrivialRel ((1 : ℝ) • Divisor.toReal (Finsupp.single (planeLine k 0) (1 : ℤ)))
      (projectivePlane k).str := by
  intro h
  have h1 := h (lineCurve k) (isContracted_projectivePlane_str _) 1
    (isRIntersectionNumber_smul_planeLine 1)
  norm_num at h1

end Vanishing

end MinimalModel
