/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectivePlaneCurveDegree
import MinimalModel.Fidelity.ProjectivePlaneCanonical
import MinimalModel.Statements.Hypotheses
import MinimalModel.ForMathlib.HeightCoheight

/-!
# Fidelity: the checks F2 and F3 of part 1 of the hypothesis H3 of S5 on `ℙ²`

Check F2 of spec 06.3 asks for an instance of the hypotheses of each statement, and check F3 for a wrong variant that fails. This file does both for part 1 of the named hypothesis `SurfaceIntersectionForm` (H3) of `MinimalModel/Statements/Hypotheses.lean`, the symmetry `P · Q = Q · P` of the intersection form, on the projective plane `ℙ²`. Let `k` be an algebraically closed field of characteristic zero.

* Each prime divisor of `ℙ²` is a curve: its point has height one (`height_primeDivisor_projectivePlane`). The point is below the generic point, of height two. The point lies in a chart, where its prime ideal has height one and so is not maximal.
* For prime divisors `P` and `Q` of `ℙ²`, `P · Q = deg P · deg Q` (`inter_single_projectivePlane`). The intersection number `P · Q` is `deg P` times the degree of the curve `Q`, and the degree of the curve `Q` is the degree of its equation (`planeCurveDegree_eq_primeDegree`).
* F2: the model `(ℙ², 0)` is a smooth surface, and `P · Q = Q · P` for its prime divisors (`surfaceIntersectionForm_symm_projectivePlane`).
* F3: the variant of part 1 that asks `P · Q = 0` for distinct prime divisors is false, by the lines `X₀ = 0` and `X₁ = 0` of `ℙ²`, which meet with `L₀ · L₁ = 1` (`not_surfaceInterDisjoint`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## Prime divisors of `ℙ²` are curves -/

/-- Each prime divisor of `ℙ²` is a curve: its point has height one. Its point is below the generic point, of height two, so its height is at most one. In a chart the point is a prime ideal of height one of `k[T₀, T₁]`, so its coheight in the prime spectrum is one, and a larger prime ideal gives a point of `ℙ²` below it. -/
theorem height_primeDivisor_projectivePlane (P : PrimeDivisor (projectivePlane k)) :
    height P.1 = 1 := by
  have hgen : P.1 < genericPoint (projectivePlane k).toScheme := by
    refine lt_of_le_not_ge (genericPoint_specializes P.1) fun h => ?_
    have heq : P.1 = genericPoint (projectivePlane k).toScheme :=
      (Specializes.antisymm (x := P.1) h (genericPoint_specializes P.1)).eq
    have h1 : coheight P.1 = 1 := P.2
    rw [heq, coheight_eq_zero.mpr fun y _ => genericPoint_specializes y] at h1
    exact zero_ne_one h1
  have hle : height P.1 < 2 := by
    rw [← height_genericPoint_projectivePlane (k := k)]
    refine height_strictMono hgen (lt_of_le_of_lt (height_mono hgen.le) ?_)
    rw [height_genericPoint_projectivePlane]
    exact ENat.natCast_lt_top 2
  obtain ⟨i, hi⟩ := exists_mem_range_planeChart k P.1
  obtain ⟨Q, rfl⟩ := exists_eq_planeChartDivisor i hi
  let p : PrimeSpectrum (PlaneRing k) := toPlanePrime Q.1
  have h1 : height p = 1 :=
    (PrimeSpectrum.height_eq_orderHeight p).symm.trans (height_toPlanePrime Q)
  have hdim : krullDim (PrimeSpectrum (PlaneRing k)) = 2 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (PlaneRing k)).symm.trans
      (topologicalKrullDim_affinePlane k)
  have hsum : height p + coheight p = 2 :=
    WithBot.coe_injective ((PrimeSpectrum.height_add_coheight_of_finiteType k p).trans hdim)
  have hc : coheight p ≠ 0 := fun h0 => by
    rw [h1, h0, add_zero] at hsum
    exact absurd hsum (by norm_num)
  obtain ⟨q, hpq⟩ := not_isMax_iff.mp fun hmax => hc (coheight_eq_zero.mpr hmax)
  let z : (affinePlane k).toScheme := q
  have hsp : (planeChartDivisor i Q).1 ⤳ planeChart k i z :=
    ((PrimeSpectrum.le_iff_specializes p q).mp hpq.le).map (planeChart k i).continuous
  have hne : planeChart k i z ≠ (planeChartDivisor i Q).1 := fun h =>
    hpq.ne' ((planeChart k i).isOpenEmbedding.injective h)
  have hlt : planeChart k i z < (planeChartDivisor i Q).1 :=
    lt_of_le_not_ge hsp fun h => hne (Specializes.antisymm h hsp).eq
  have h0 : 0 < height (planeChartDivisor i Q).1 := height_pos.mpr (not_isMin_iff.mpr ⟨_, hlt⟩)
  generalize height (planeChartDivisor i Q).1 = n at h0 hle ⊢
  induction n using ENat.recTopCoe with
  | top => exact absurd hle (by decide)
  | coe n =>
    norm_cast at h0 hle ⊢
    omega

/-! ## The intersection numbers of prime divisors -/

section Inter

variable [IsAlgClosed k] [CharZero k]

/-- For prime divisors `P` and `Q` of `ℙ²`, the intersection number of `P` with the curve of `Q` is `deg P · deg Q`. -/
theorem dot_single_projectivePlane (P Q : PrimeDivisor (projectivePlane k)) :
    (planeIntersectionData k).dot (Divisor.toReal (Finsupp.single P 1))
        ⟨Q.1, height_primeDivisor_projectivePlane Q⟩ =
      (primeDegree P : ℝ) * primeDegree Q := by
  rw [planeIntersectionData_dot, planeDegreeReal_toReal, planeDegree_single,
    planeCurveDegree_eq_primeDegree]
  push_cast
  ring

/-- For prime divisors `P` and `Q` of `ℙ²`, the intersection number `P · Q` is `deg P · deg Q`. -/
theorem inter_single_projectivePlane (P Q : PrimeDivisor (projectivePlane k)) :
    Surface.inter (planeIntersectionData k) (Divisor.toReal (Finsupp.single P 1))
        (Divisor.toReal (Finsupp.single Q 1)) =
      (primeDegree P : ℝ) * primeDegree Q := by
  have hQ : Divisor.toReal (Finsupp.single Q (1 : ℤ)) = Finsupp.single Q (1 : ℝ) := by
    rw [Divisor.toReal, Finsupp.mapRange_single, Int.cast_one]
  rw [Surface.inter, hQ, Finsupp.sum_single_index (zero_mul _), one_mul,
    dif_pos (height_primeDivisor_projectivePlane Q), dot_single_projectivePlane]

/-- F2 for part 1 of H3 on `ℙ²`: the model `(ℙ², 0)` is a smooth surface, and `P · Q = Q · P` for its prime divisors `P` and `Q`, since both are `deg P · deg Q`. -/
theorem surfaceIntersectionForm_symm_projectivePlane :
    (projectivePlanePairModel k).IsSmoothSurface ∧
      ∀ P Q : PrimeDivisor (projectivePlanePairModel k).X,
        Surface.inter (projectivePlanePairModel k).I (Divisor.toReal (Finsupp.single P 1))
            (Divisor.toReal (Finsupp.single Q 1)) =
          Surface.inter (projectivePlanePairModel k).I (Divisor.toReal (Finsupp.single Q 1))
            (Divisor.toReal (Finsupp.single P 1)) := by
  refine ⟨projectivePlanePairModel_isSmoothSurface, fun P Q => ?_⟩
  change Surface.inter (planeIntersectionData k) _ _ = Surface.inter (planeIntersectionData k) _ _
  rw [inter_single_projectivePlane, inter_single_projectivePlane, mul_comm]

/-- The lines `X₀ = 0` and `X₁ = 0` of `ℙ²` are distinct: the first one lies in the chart `1`, and the second one does not. -/
theorem planeLine_zero_ne_one : planeLine k 0 ≠ planeLine k 1 := fun h => by
  have hL : planeLine k 0 = planeChartDivisor 1 (coordDivisor k 0) :=
    eq_planeChartDivisor_coord_of_notMem (k := k) (j := 1) (l := 0) rfl (planeLine_notMem 0)
  apply planeLine_notMem (k := k) 1
  rw [← h, hL]
  exact ⟨_, rfl⟩

/-- The lines `X₀ = 0` and `X₁ = 0` of `ℙ²` meet: `L₀ · L₁ = 1`. -/
theorem inter_planeLine_zero_one :
    Surface.inter (planeIntersectionData k) (Divisor.toReal (Finsupp.single (planeLine k 0) 1))
      (Divisor.toReal (Finsupp.single (planeLine k 1) 1)) = 1 := by
  have h : ∀ i, primeDegree (planeLine k i) = 1 := fun i => by
    have := planeDegree_planeLine (k := k) i
    rw [planeDegree_single, one_mul] at this
    exact_mod_cast this
  rw [inter_single_projectivePlane, h, h]
  norm_num

end Inter

variable (k) in
/-- A wrong variant of part 1 of H3: distinct prime divisors `P` and `Q` of a smooth projective surface have `P · Q = 0`. -/
def SurfaceInterDisjoint [IsAlgClosed k] : Prop :=
  ∀ A : PairModel k, A.IsSmoothSurface →
    ∀ P Q : PrimeDivisor A.X, P ≠ Q →
      Surface.inter A.I (Divisor.toReal (Finsupp.single P 1)) (Divisor.toReal (Finsupp.single Q 1)) = 0

/-- F3 for part 1 of H3: the variant that asks `P · Q = 0` for distinct prime divisors is false, since the lines `X₀ = 0` and `X₁ = 0` of `ℙ²` have `L₀ · L₁ = 1`. -/
theorem not_surfaceInterDisjoint [IsAlgClosed k] [CharZero k] : ¬ SurfaceInterDisjoint k :=
  fun h => by
    have := h _ projectivePlanePairModel_isSmoothSurface (planeLine k 0) (planeLine k 1)
      planeLine_zero_ne_one
    change Surface.inter (planeIntersectionData k) _ _ = 0 at this
    rw [inter_planeLine_zero_one] at this
    exact one_ne_zero this

end MinimalModel
