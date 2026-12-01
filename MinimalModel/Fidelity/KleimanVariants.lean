/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectivePlaneF2
import MinimalModel.Fidelity.ProjectiveSpaceSections
import MinimalModel.Fidelity.PointStatements
import MinimalModel.ForMathlib.AffineOpenField

/-!
# Fidelity: the check F3 of S01

Check F3 of spec 06.3 asks for a wrong variant of each statement that fails on a model. This file gives two variants of S01 (`KleimanCriterion`). Each variant is S01 with one hypothesis changed, and a model shows that the variant is false. So each hypothesis protects the statement.

* Variant A (`KleimanCriterionNonneg`) is S01 with `0 ≤ z · D` in place of `0 < z · D`. It is false on `ℙ²` with `D = 0` (`not_kleimanCriterionNonneg`). Each class of the cone of curves is zero on `D = 0`, so the condition `0 ≤ z · D` holds. But `D = 0` is not ample (`not_isAmple_zero_projectivePlane`). On the same data, S01 gives the right answer: `D = 0` fails the condition `0 < z · D` at the class `[L] ≠ 0` of a line (`projectivePlane_kleiman_zero`).
* Variant B (`KleimanCriterionWithZero`) is S01 without the condition `z ≠ 0`. It is false on the point with `D = 0` (`not_kleimanCriterionWithZero`). Each divisor on the point is ample, but the class `z = 0` is in the cone of curves, and `0 < 0 · D` is false. On the point, S01 holds (`pointVariety_kleiman`).

The proof that `D = 0` is not ample on `ℙ²` has these steps.

* Each prime divisor of `ℙ²` has a positive degree (`primeDegree_pos`). So an effective divisor of degree zero is zero (`eq_zero_of_planeDegree_eq_zero`).
* The open set `ℙ²` is not affine (`not_isAffineOpen_top_projectivePlane`). Each section on `ℙ²` is a rational function with no pole, so it is a constant. If `ℙ²` were affine, it would have only one point.
* A relatively ample divisor `A` of `ℙ²` has a positive degree (`planeDegree_pos_of_isRelAmple`). A section of a multiple `m A` gives an effective divisor `E` of degree `m deg A`, and the complement of `E` is affine. If `deg A ≤ 0`, then `E = 0`, and `ℙ²` is affine.
* `ℝ`-linearly equivalent divisors of `ℙ²` have the same degree (`RLinEquiv.planeDegreeReal_eq`). An ample divisor is equivalent to a positive combination of relatively ample divisors, so its degree is positive, and `D = 0` is not ample.

The general fact about an affine open set whose ring of sections is a field is in `MinimalModel/ForMathlib/AffineOpenField.lean`.
-/

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The degree of an ample divisor of `ℙ²` -/

section Degree

/-- Each prime divisor of `ℙ²` has a positive degree. A generator of a prime ideal of height one of `k[T₀, T₁]` is not a constant. -/
theorem primeDegree_pos (P : PrimeDivisor (projectivePlane k)) : 0 < primeDegree P := by
  classical
  unfold primeDegree
  split_ifs with h
  · have hQ := span_planeGen h.choose
    have hne : planeGen h.choose ≠ 0 := ne_zero_of_span_eq hQ
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hC := totalDegree_eq_zero_iff_eq_C.mp h0
    have hu : IsUnit (planeGen h.choose) := by
      rw [hC] at hne ⊢
      exact (isUnit_iff_ne_zero.mpr fun h' => hne (by rw [h', map_zero])).map C
    rw [Ideal.span_singleton_eq_top.mpr hu] at hQ
    exact (toPlanePrime h.choose.1).isPrime.ne_top hQ.symm
  · exact one_pos

/-- An effective divisor of `ℙ²` has a degree at least zero. -/
theorem planeDegree_nonneg {E : Divisor ℤ (projectivePlane k)} (hE : ∀ P, 0 ≤ E P) :
    0 ≤ planeDegree k E := by
  rw [planeDegree, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun P _ => smul_nonneg (hE P) (Nat.cast_nonneg _)

/-- An effective divisor of `ℙ²` of degree zero is zero, because each prime divisor has a positive degree. -/
theorem eq_zero_of_planeDegree_eq_zero {E : Divisor ℤ (projectivePlane k)} (hE : ∀ P, 0 ≤ E P)
    (h : planeDegree k E = 0) : E = 0 := by
  rw [planeDegree, Finsupp.linearCombination_apply, Finsupp.sum] at h
  have h' := (Finset.sum_eq_zero_iff_of_nonneg fun P _ =>
    smul_nonneg (hE P) (Nat.cast_nonneg (primeDegree P))).mp h
  ext P
  by_cases hP : P ∈ E.support
  · have h1 := h' P hP
    rw [smul_eq_mul] at h1
    rcases mul_eq_zero.mp h1 with h0 | h0
    · exact h0
    · exact absurd h0 (by exact_mod_cast (primeDegree_pos P).ne')
  · exact Finsupp.notMem_support_iff.mp hP

/-- The projective plane is not affine. Each section on `ℙ²` is a rational function with no pole, so it is a constant. So the ring of sections is the field `k`. An affine scheme with a field of sections has only one point, but `ℙ²` has two different points. -/
theorem not_isAffineOpen_top_projectivePlane :
    ¬ IsAffineOpen (⊤ : (projectivePlane k).toScheme.Opens) := by
  intro hU
  have : Nonempty (⊤ : (projectivePlane k).toScheme.Opens) := ⟨⟨(planeLine k 0).1, trivial⟩⟩
  -- each section on `ℙ²` is a constant
  have hconst : ∀ t : Γ((projectivePlane k).toScheme, ⊤), ∃ c : k,
      (projectivePlane k).toScheme.germToFunctionField ⊤ t = algebraMap k _ c := by
    intro t
    by_cases ht : (projectivePlane k).toScheme.germToFunctionField ⊤ t = 0
    · exact ⟨0, by rw [ht, map_zero]⟩
    · exact exists_eq_algebraMap_of_ordAt_nonneg (n := 1) ht fun P =>
        (mem_stalkSubring_iff P ht).mp
          ⟨_, Scheme.algebraMap_germ_eq_germToFunctionField _ (Set.mem_univ P.1) t⟩
  have hψ : ∀ c : k, (projectivePlane k).toScheme.germToFunctionField ⊤ ((projectivePlane k).toΓ c) =
      algebraMap k _ c := fun _ => rfl
  have hsurj : Function.Surjective (projectivePlane k).toΓ := by
    intro t
    obtain ⟨c, hc⟩ := hconst t
    exact ⟨c, Scheme.germToFunctionField_injective _ _ ((hψ c).trans hc.symm)⟩
  have hfield : IsField Γ((projectivePlane k).toScheme, ⊤) :=
    MulEquiv.isField (Field.toIsField k)
      (RingEquiv.ofBijective _ ⟨(projectivePlane k).toΓ.injective, hsurj⟩).symm
  -- so `ℙ²` has only one point
  have h2 := hU.subsingleton_of_isField hfield (x := (planeLine k 0).1) trivial
    (y := planeChart k 0 (coordDivisor k 0).1) trivial
  exact planeLine_notMem 0 ⟨_, h2.symm⟩

/-- A relatively ample divisor `A` of `ℙ²` over `Spec k` has a positive degree. A section of a multiple `m A` gives an effective divisor `E` of degree `m deg A` whose complement is affine. If `deg A ≤ 0`, then `E = 0` and `ℙ²` is affine. -/
theorem planeDegree_pos_of_isRelAmple {A : Divisor ℤ (projectivePlane k)}
    (h : IsRelAmple A (projectivePlane k).str) : 0 < planeDegree k A := by
  obtain ⟨m, hm, φ, E, hdiv, hE, -, U, hU, hUE⟩ :=
    (h.2 ⊤ (isAffineOpen_top _)).2 (planeLine k 0).1 trivial
  have h0 := planeDegree_eq_zero_of_isDivOn (hdiv.mono fun _ _ => trivial)
  rw [map_sub, map_zsmul, smul_eq_mul, sub_eq_zero] at h0
  have hE' : ∀ P, 0 ≤ E P := fun P => hE P trivial
  have hEd := planeDegree_nonneg hE'
  by_contra hA
  have hE0 : E = 0 := by
    refine eq_zero_of_planeDegree_eq_zero hE' (le_antisymm ?_ hEd)
    rw [h0]
    exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hm.le) (not_lt.mp hA)
  have hUtop : U = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    change y ∈ (U : Set (projectivePlane k).toScheme)
    rw [hUE, hE0]
    exact ⟨trivial, fun _ _ => rfl⟩
  exact not_isAffineOpen_top_projectivePlane (hUtop ▸ hU)

/-- Each `ℝ`-linear combination of principal divisors of `ℙ²` has degree zero. -/
theorem planeDegreeReal_eq_zero_of_mem_span {D : Divisor ℝ (projectivePlane k)}
    (hD : D ∈ Submodule.span ℝ (Divisor.toReal '' {E : Divisor ℤ (projectivePlane k) | IsPrincipal E})) :
    planeDegreeReal k D = 0 := by
  induction hD using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨E, hE, rfl⟩ := hx
    rw [planeDegreeReal_toReal, planeDegree_eq_zero_of_isPrincipal hE, Int.cast_zero]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]

/-- `ℝ`-linearly equivalent divisors of `ℙ²` have the same degree. -/
theorem RLinEquiv.planeDegreeReal_eq {D D' : Divisor ℝ (projectivePlane k)} (h : RLinEquiv D D') :
    planeDegreeReal k D = planeDegreeReal k D' := by
  have h0 := planeDegreeReal_eq_zero_of_mem_span h
  rwa [map_sub, sub_eq_zero] at h0

/-- The divisor zero of `ℙ²` is not ample: an ample divisor is equivalent to a positive combination of relatively ample divisors, so its degree is positive. -/
theorem not_isAmple_zero_projectivePlane : ¬ IsAmple (0 : Divisor ℝ (projectivePlane k)) := by
  rintro ⟨N, r, A, hN, hr, hA, hlin⟩
  have h := hlin.planeDegreeReal_eq
  rw [map_zero, map_sum] at h
  have hpos : 0 < ∑ i, planeDegreeReal k (r i • (A i).toReal) := by
    refine Finset.sum_pos (fun i _ => ?_) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
    rw [map_smul, planeDegreeReal_toReal, smul_eq_mul]
    exact mul_pos (hr i) (by exact_mod_cast planeDegree_pos_of_isRelAmple (hA i))
  exact hpos.ne' h.symm

end Degree

/-! ## The two variants of S01 -/

section Variants

/-- The divisor zero is `ℝ`-Cartier. -/
theorem isRCartier_zero {X : NormalVariety k} : IsRCartier (0 : Divisor ℝ X) :=
  Submodule.zero_mem _

variable [CharZero k]

/-- Each class of the cone of curves of `ℙ²` is zero on the divisor zero. -/
theorem eq_zero_of_mem_coneOfCurves_projectivePlane {z : CurveSpace (projectivePlane k)}
    (hz : z ∈ (planeIntersectionData k).coneOfCurves) : z ⟨0, isRCartier_zero⟩ = 0 := by
  obtain ⟨t, -, rfl⟩ := mem_ray_of_mem_coneOfCurves_projectivePlane hz
  change t * (planeDegreeReal k 0 * planeCurveDegree (lineCurve k)) = 0
  rw [map_zero, zero_mul, mul_zero]

/-- The class `[L]` of a line is not zero, because it takes the value one on a line. -/
theorem curveClass_lineCurve_ne_zero : (planeIntersectionData k).curveClass (lineCurve k) ≠ 0 := by
  intro h0
  have h1 := congrFun h0 (lineRC k)
  rw [curveClass_lineCurve, degreeClass_lineRC] at h1
  exact one_ne_zero h1

/-- S01 gives the right answer on `ℙ²` with `D = 0`: both sides are false. The divisor zero is not ample, and it fails the condition `0 < z · D` at the class `[L] ≠ 0` of a line. -/
theorem projectivePlane_kleiman_zero :
    ¬ IsAmple (0 : Divisor ℝ (projectivePlane k)) ∧
      ¬ ∀ z ∈ (planeIntersectionData k).coneOfCurves, z ≠ 0 → 0 < z ⟨0, isRCartier_zero⟩ :=
  ⟨not_isAmple_zero_projectivePlane, fun h =>
    (h _ curveClass_lineCurve_mem_coneOfCurves curveClass_lineCurve_ne_zero).ne'
      (eq_zero_of_mem_coneOfCurves_projectivePlane curveClass_lineCurve_mem_coneOfCurves)⟩

variable (k)

/-- Variant A of S01: the statement S01 (`KleimanCriterion`) with one hypothesis changed, `0 ≤ z · D` in place of `0 < z · D`. It is false on `ℙ²` with `D = 0` (`not_kleimanCriterionNonneg`). -/
def KleimanCriterionNonneg [IsAlgClosed k] : Prop :=
  ∀ X : NormalVariety k, IsProjective X → ∀ (I : IntersectionData X) (D : Divisor ℝ X)
    (hD : IsRCartier D), IsAmple D ↔ ∀ z ∈ I.coneOfCurves, z ≠ 0 → 0 ≤ z ⟨D, hD⟩

/-- F3 for S01, variant A: S01 with `0 ≤` in place of `0 <` is false. On `ℙ²`, each class of the cone of curves is zero on `D = 0`, so the condition `0 ≤ z · D` holds, but `D = 0` is not ample. So the strict inequality `0 < z · D` protects S01. -/
theorem not_kleimanCriterionNonneg [IsAlgClosed k] : ¬ KleimanCriterionNonneg k := fun h =>
  not_isAmple_zero_projectivePlane ((h (projectivePlane k) isProjective_projectivePlane
    (planeIntersectionData k) 0 isRCartier_zero).mpr fun _ hz _ =>
      (eq_zero_of_mem_coneOfCurves_projectivePlane hz).ge)

omit [CharZero k]

/-- Variant B of S01: the statement S01 (`KleimanCriterion`) with one hypothesis changed, the condition `z ≠ 0` dropped. It is false on the point with `D = 0` (`not_kleimanCriterionWithZero`). -/
def KleimanCriterionWithZero [IsAlgClosed k] : Prop :=
  ∀ X : NormalVariety k, IsProjective X → ∀ (I : IntersectionData X) (D : Divisor ℝ X)
    (hD : IsRCartier D), IsAmple D ↔ ∀ z ∈ I.coneOfCurves, 0 < z ⟨D, hD⟩

/-- F3 for S01, variant B: S01 without the condition `z ≠ 0` is false. On the point, each divisor is ample, but the class `z = 0` is in the cone of curves, and `0 < 0 · D` is false. So the condition `z ≠ 0` protects S01. On the point, S01 itself holds (`pointVariety_kleiman`). -/
theorem not_kleimanCriterionWithZero [IsAlgClosed k] : ¬ KleimanCriterionWithZero k := fun h =>
  lt_irrefl (0 : ℝ) ((h (pointVariety k) (pointVariety_isProjective k) (pointModel k).I 0
    isRCartier_zero).mp (isAmple_of_isEmpty (pointVariety_isProjective k) 0) 0
      (pointModel k).I.coneOfCurves.zero_mem)

end Variants

end MinimalModel
