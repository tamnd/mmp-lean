/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.KleimanVariants
import MinimalModel.Fidelity.ProjectivePlaneSections
import MinimalModel.Fidelity.ProjectivePlaneSymmetry

/-!
# Fidelity: the check F2 of the hypothesis H2 of S5 on `ℙ²`

Check F2 of spec 06.3 asks for an instance of the hypotheses of each statement. This file is step B3b of milestone S5. It gives an instance of the named hypothesis `SurfaceRiemannRoch` (H2) of `MinimalModel/Statements/Hypotheses.lean` on the projective plane `ℙ²`. Let `k` be an algebraically closed field of characteristic zero, and let `L` be the line `X₀ = 0`.

* `SurfaceRiemannRochAt A` is the conclusion of H2 for one model `A`, so that H2 says that it holds for each smooth projective surface (`surfaceRiemannRoch_iff`).
* The canonical divisor `K = -3 L` of `ℙ²` has degree `-3` (`planeDegree_projectivePlaneCanonical`).
* A relatively ample divisor of `ℙ²` has a positive degree (`planeDegree_pos_of_isRelAmple`, in `MinimalModel/Fidelity/KleimanVariants.lean`). So an ample `ℝ`-divisor of `ℙ²` has a positive degree (`planeDegreeReal_pos_of_isAmple`).
* The intersection number of two divisors of `ℙ²` is the product of their degrees (`inter_projectivePlane`). The intersection number of `D` with a curve `C` is `deg D · deg C`, and the degree of the curve `C` is the degree of its equation.
* Let `D` have degree `d`. Then `h⁰(D) + h⁰(K - D) = 1 + d (d + 3) / 2 = 1 + D · (D - K) / 2` (`h0_add_h0_projectivePlane`). By step B3a, `h⁰(D) = C(d + 2, 2)` and `h⁰(K - D) = C(-1 - d, 2)`. One of the two terms is zero, and the other one is `1 + d (d + 3) / 2`.
* Let `d ≥ -2`. Then `h⁰(D) = 1 + D · (D - K) / 2` (`h0_projectivePlane_eq_of_le`). For an ample divisor `H`, the degree of `D + n H` is at least `-2` when `n ≥ |deg D|`.
* F2 for H2: the model `(ℙ², 0)` is a smooth surface, and the conclusion of H2 holds for it with `χ = 1` (`surfaceRiemannRochAt_projectivePlane`).

This is the theorem of Riemann-Roch on `ℙ²` (Hartshorne, Algebraic Geometry, Theorem V.1.6), with `χ(𝒪) = 1` and `K = -3 L` (Hartshorne, Example II.8.20.1).
-/

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The conclusion of H2 for one model -/

section At

/-- The conclusion of H2 (`SurfaceRiemannRoch`) for one model `A`. There is an integer `χ` such that `χ + D · (D - K) / 2 ≤ h⁰(D) + h⁰(K - D)` for each divisor `D`, and `h⁰(D + n H) = χ + (D + n H) · (D + n H - K) / 2` for each ample `H`, each `D` and each large `n`. -/
def SurfaceRiemannRochAt (A : PairModel k) : Prop :=
  ∃ χ : ℤ,
    (∀ D : Divisor ℤ A.X,
      (χ : ℝ) + Surface.inter A.I D.toReal (D - A.P.K.K).toReal / 2 ≤
        (h0 D : ℝ) + h0 (A.P.K.K - D)) ∧
    ∀ H : Divisor ℤ A.X, IsRelAmple H A.X.str → ∀ D : Divisor ℤ A.X, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (h0 (D + (n : ℤ) • H) : ℝ) =
        χ + Surface.inter A.I (D + (n : ℤ) • H).toReal (D + (n : ℤ) • H - A.P.K.K).toReal / 2

/-- H2 says that its conclusion holds for each smooth projective surface. -/
theorem surfaceRiemannRoch_iff [IsAlgClosed k] :
    SurfaceRiemannRoch k ↔ ∀ A : PairModel k, A.IsSmoothSurface → SurfaceRiemannRochAt A :=
  Iff.rfl

end At

/-! ## The degrees of the canonical divisor and of an ample divisor -/

section Degree

/-- The canonical divisor `K = -3 L` of `ℙ²` has degree `-3`. -/
theorem planeDegree_projectivePlaneCanonical : planeDegree k (projectivePlaneCanonical k).K = -3 := by
  rw [projectivePlaneCanonical_K, planeDegree_single, primeDegree_planeLine_zero, Nat.cast_one,
    mul_one]

/-- An ample `ℝ`-divisor of `ℙ²` has a positive degree. It is `ℝ`-linearly equivalent to a positive combination of relatively ample divisors, and each of them has a positive degree. -/
theorem planeDegreeReal_pos_of_isAmple {D : Divisor ℝ (projectivePlane k)} (h : IsAmple D) :
    0 < planeDegreeReal k D := by
  obtain ⟨N, r, A, hN, hr, hA, hlin⟩ := h
  rw [hlin.planeDegreeReal_eq, map_sum]
  refine Finset.sum_pos (fun i _ => ?_) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
  rw [map_smul, planeDegreeReal_toReal, smul_eq_mul]
  exact mul_pos (hr i) (by exact_mod_cast planeDegree_pos_of_isRelAmple (hA i))

end Degree

/-! ## The intersection number of two divisors -/

section Inter

variable [IsAlgClosed k] [CharZero k]

/-- The intersection number `D · E` of two `ℝ`-divisors of `ℙ²` is `deg D · deg E`. For each prime divisor `P`, the intersection number of `D` with the curve `P` is `deg D · deg P`. -/
theorem inter_projectivePlane (D E : Divisor ℝ (projectivePlane k)) :
    Surface.inter (planeIntersectionData k) D E = planeDegreeReal k D * planeDegreeReal k E := by
  have hE : planeDegreeReal k E = E.sum fun P c => c * (primeDegree P : ℝ) := rfl
  rw [hE, Finsupp.mul_sum, Surface.inter]
  refine Finsupp.sum_congr fun P _ => ?_
  have h1 : (planeIntersectionData k).dot D ⟨P.1, height_primeDivisor_projectivePlane P⟩ =
      planeDegreeReal k D * primeDegree P := by
    calc _ = planeDegreeReal k D *
          planeCurveDegree ⟨P.1, height_primeDivisor_projectivePlane P⟩ :=
          planeIntersectionData_dot _ _
      _ = planeDegreeReal k D * primeDegree P := by
          rw [planeCurveDegree_eq_primeDegree P (height_primeDivisor_projectivePlane P),
            Int.cast_natCast]
  rw [dif_pos (height_primeDivisor_projectivePlane P), h1]
  ring

/-- The intersection number `D · E` of two divisors of `ℙ²` is `deg D · deg E`. -/
theorem inter_toReal_projectivePlane (D E : Divisor ℤ (projectivePlane k)) :
    Surface.inter (planeIntersectionData k) D.toReal E.toReal =
      ((planeDegree k D * planeDegree k E : ℤ) : ℝ) := by
  rw [inter_projectivePlane, planeDegreeReal_toReal, planeDegreeReal_toReal, Int.cast_mul]

end Inter

/-! ## The dimensions of the spaces of sections -/

section Count

/-- Let `e ≥ -2`. Then `C(e + 2, 2) = 1 + e (e + 3) / 2`. -/
theorem cast_choose_toNat_of_le {e : ℤ} (he : -2 ≤ e) :
    (((e + 2).toNat.choose 2 : ℕ) : ℝ) = 1 + (e : ℝ) * (e + 3) / 2 := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ e + 2)
  have he' : (e : ℝ) = n - 2 := by exact_mod_cast (by omega : e = (n : ℤ) - 2)
  rw [show (e + 2).toNat = n by omega, Nat.cast_choose_two, he']
  ring

/-- Let `e ≤ -1`. Then `C(e + 2, 2) = 0`, since `e + 2 ≤ 1`. -/
theorem choose_toNat_eq_zero {e : ℤ} (he : e ≤ -1) : (e + 2).toNat.choose 2 = 0 :=
  Nat.choose_eq_zero_of_lt (by omega)

/-- For each integer `e`, `C(e + 2, 2) + C(-3 - e + 2, 2) = 1 + e (e + 3) / 2`. One of the two terms is zero. -/
theorem cast_choose_add_choose_toNat (e : ℤ) :
    (((e + 2).toNat.choose 2 : ℕ) : ℝ) + (((-3 - e + 2).toNat.choose 2 : ℕ) : ℝ) =
      1 + (e : ℝ) * (e + 3) / 2 := by
  rcases le_or_gt (-1) e with he | he
  · rw [cast_choose_toNat_of_le (e := e) (by omega), choose_toNat_eq_zero (e := -3 - e) (by omega),
      Nat.cast_zero, add_zero]
  · rw [choose_toNat_eq_zero (e := e) (by omega), cast_choose_toNat_of_le (e := -3 - e) (by omega),
      Nat.cast_zero, zero_add]
    push_cast
    ring

variable [IsAlgClosed k] [CharZero k]

/-- Riemann-Roch and Serre duality on `ℙ²`: `h⁰(D) + h⁰(K - D) = 1 + D · (D - K) / 2` for each divisor `D`. If `D` has degree `d`, both sides are `1 + d (d + 3) / 2`. -/
theorem h0_add_h0_projectivePlane (D : Divisor ℤ (projectivePlane k)) :
    (h0 D : ℝ) + h0 ((projectivePlaneCanonical k).K - D) =
      ((1 : ℤ) : ℝ) + Surface.inter (planeIntersectionData k) D.toReal
        (D - (projectivePlaneCanonical k).K).toReal / 2 := by
  rw [h0_projectivePlane, h0_projectivePlane, inter_toReal_projectivePlane, map_sub, map_sub,
    planeDegree_projectivePlaneCanonical, cast_choose_add_choose_toNat]
  push_cast
  ring

/-- Riemann-Roch on `ℙ²` for a divisor `D` of degree at least `-2`: `h⁰(D) = 1 + D · (D - K) / 2`. Then `h⁰(K - D) = 0`, since `K - D` has a negative degree. -/
theorem h0_projectivePlane_eq_of_le {D : Divisor ℤ (projectivePlane k)}
    (hD : -2 ≤ planeDegree k D) :
    (h0 D : ℝ) = ((1 : ℤ) : ℝ) + Surface.inter (planeIntersectionData k) D.toReal
      (D - (projectivePlaneCanonical k).K).toReal / 2 := by
  rw [h0_projectivePlane, inter_toReal_projectivePlane, map_sub,
    planeDegree_projectivePlaneCanonical, cast_choose_toNat_of_le hD]
  push_cast
  ring

omit [IsAlgClosed k] [CharZero k] in
/-- Let `H` be ample and let `n ≥ |deg D|`. Then `D + n H` has degree at least `-2`, since `deg H ≥ 1`. -/
theorem le_planeDegree_add_smul {H : Divisor ℤ (projectivePlane k)}
    (hH : IsRelAmple H (projectivePlane k).str) (D : Divisor ℤ (projectivePlane k)) {n : ℕ}
    (hn : (planeDegree k D).natAbs ≤ n) : -2 ≤ planeDegree k (D + (n : ℤ) • H) := by
  have hH1 : 1 ≤ planeDegree k H := planeDegree_pos_of_isRelAmple hH
  have hnh : (n : ℤ) ≤ n * planeDegree k H := le_mul_of_one_le_right (by positivity) hH1
  rw [map_add, map_zsmul, smul_eq_mul]
  omega

end Count

/-! ## The check F2 of H2 -/

section F2

variable [IsAlgClosed k] [CharZero k]

/-- F2 for H2 on `ℙ²`: the model `(ℙ², 0)` is a smooth surface, and the conclusion of H2 holds for it with `χ = 1`. The inequality of the first part is an equality. For the second part, take `n₀ = |deg D|`. -/
theorem surfaceRiemannRochAt_projectivePlane :
    (projectivePlanePairModel k).IsSmoothSurface ∧
      SurfaceRiemannRochAt (projectivePlanePairModel k) :=
  ⟨projectivePlanePairModel_isSmoothSurface, 1,
    fun D => (h0_add_h0_projectivePlane (k := k) D).ge,
    fun _ hH D => ⟨(planeDegree k D).natAbs, fun _ hn =>
      h0_projectivePlane_eq_of_le (k := k) (le_planeDegree_add_smul hH D hn)⟩⟩

end F2

end MinimalModel
