/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.DotPrincipal

/-!
# The intersection form and the vanishing of sections

The intersection number `Surface.inter I D E` of two `ℝ`-divisors on a surface is symmetric once it is symmetric on prime divisors and each prime divisor is Cartier (`MinimalModel.Surface.inter_comm_of_single`). The first condition is part 1 of the hypothesis H3 (`SurfaceIntersectionForm`) and the second is part 1 of H1 (`RegularSurfacePoints`) on a smooth surface. With H6, a principal divisor then meets each `ℝ`-divisor with intersection number `0` (`MinimalModel.Surface.inter_divisorOf_right`). So a divisor `D` with `H · D < 0` for a nef divisor `H` has no nonzero section: `h⁰(D) = 0` (`MinimalModel.Surface.h0_eq_zero_of_inter_neg`). A nonzero section `φ` would give the effective divisor `D + div φ`, which meets `H` nonnegatively.

This is part of step A3 of milestone S5.
-/

universe u

open AlgebraicGeometry Order

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

theorem Divisor.single_eq_smul_toReal (P : PrimeDivisor X) (a : ℝ) :
    Finsupp.single P a = a • Divisor.toReal (Finsupp.single P (1 : ℤ)) := by
  rw [Divisor.toReal_single, Int.cast_one, Finsupp.smul_single_one]

/-- When each prime divisor is Cartier, each `ℝ`-divisor is `ℝ`-Cartier. -/
theorem isRCartier_of_forall_isCartier_single
    (h : ∀ P : PrimeDivisor X, IsCartier (Finsupp.single P (1 : ℤ))) (D : Divisor ℝ X) :
    IsRCartier D := by
  induction D using Finsupp.induction_linear with
  | zero => exact IsRCartier.zero
  | add D D' hD hD' => exact hD.add hD'
  | single P a =>
    rw [Divisor.single_eq_smul_toReal]
    exact (h P).isRCartier_toReal.smul a

namespace Surface

variable (I : IntersectionData X)

theorem dot_zero (C : Curve X) : I.dot 0 C = 0 := by
  have := I.dot_smul 0 0 IsRCartier.zero C
  rwa [zero_smul, zero_mul] at this

theorem inter_zero_left (E : Divisor ℝ X) : inter I 0 E = 0 := by
  unfold inter Finsupp.sum
  refine Finset.sum_eq_zero fun P _ => ?_
  dsimp only
  split_ifs
  · exact mul_eq_zero_of_right _ (dot_zero I _)
  · exact mul_zero _

/-- The intersection number is symmetric once it is symmetric on the prime divisors and each prime divisor is Cartier. -/
theorem inter_comm_of_single (h : ∀ P : PrimeDivisor X, IsCartier (Finsupp.single P (1 : ℤ)))
    (hsymm : ∀ P Q : PrimeDivisor X,
      inter I (Divisor.toReal (Finsupp.single P 1)) (Divisor.toReal (Finsupp.single Q 1)) =
        inter I (Divisor.toReal (Finsupp.single Q 1)) (Divisor.toReal (Finsupp.single P 1)))
    (D E : Divisor ℝ X) : inter I D E = inter I E D := by
  have hR := isRCartier_of_forall_isCartier_single h
  induction D using Finsupp.induction_linear with
  | zero => rw [inter_zero_left, inter_zero_right]
  | add D D' hD hD' => rw [inter_add_left I (hR D) (hR D'), inter_add_right, hD, hD']
  | single P a =>
    induction E using Finsupp.induction_linear with
    | zero => rw [inter_zero_left, inter_zero_right]
    | add E E' hE hE' => rw [inter_add_left I (hR E) (hR E'), inter_add_right, hE, hE']
    | single Q b =>
      rw [Divisor.single_eq_smul_toReal P a, Divisor.single_eq_smul_toReal Q b,
        inter_smul_left I _ (hR _), inter_smul_right, inter_smul_left I _ (hR _), inter_smul_right,
        hsymm]
      ring

/-- With H6, a principal divisor meets each `ℝ`-divisor with intersection number `0`, once the intersection number is symmetric on prime divisors and each prime divisor is Cartier. -/
theorem inter_divisorOf_right
    [IsAlgClosed k] (hH : IntersectionNumberBasics k) (hX : IsProjective X) (hS : X.IsSmooth)
    (hd : X.dim = 2)
    (h : ∀ P : PrimeDivisor X, IsCartier (Finsupp.single P (1 : ℤ)))
    (hsymm : ∀ P Q : PrimeDivisor X,
      inter I (Divisor.toReal (Finsupp.single P 1)) (Divisor.toReal (Finsupp.single Q 1)) =
        inter I (Divisor.toReal (Finsupp.single Q 1)) (Divisor.toReal (Finsupp.single P 1)))
    (H : Divisor ℝ X) {f : FF X} (hf : f ≠ 0) : inter I H (divisorOf f).toReal = 0 := by
  rw [inter_comm_of_single I h hsymm]
  unfold inter Finsupp.sum
  refine Finset.sum_eq_zero fun P _ => ?_
  dsimp only
  split_ifs with hP
  · exact mul_eq_zero_of_right _ (I.dot_divisorOf hH hX hS hd hf _)
  · exact mul_zero _

/-- With H6, a divisor `D` with `H · D < 0` for a nef divisor `H` has no nonzero section, once the intersection number is symmetric on prime divisors and each prime divisor is Cartier. -/
theorem sections_eq_bot_of_inter_neg
    [IsAlgClosed k] (hH : IntersectionNumberBasics k) (hX : IsProjective X) (hS : X.IsSmooth)
    (hd : X.dim = 2)
    (h : ∀ P : PrimeDivisor X, IsCartier (Finsupp.single P (1 : ℤ)))
    (hsymm : ∀ P Q : PrimeDivisor X,
      inter I (Divisor.toReal (Finsupp.single P 1)) (Divisor.toReal (Finsupp.single Q 1)) =
        inter I (Divisor.toReal (Finsupp.single Q 1)) (Divisor.toReal (Finsupp.single P 1)))
    {H : Divisor ℝ X} (hN : IsNef I H) {D : Divisor ℤ X} (hD : inter I H D.toReal < 0) :
    sections D = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  by_contra h0
  rw [sections_eq_RRSpace] at hφ
  obtain ⟨E, hE, -, hdiv⟩ := exists_isLinSysMember hφ h0
  have hE' : E = D + divisorOf φ := sub_eq_iff_eq_add'.mp (isDivOn_univ_iff.mp hdiv).2
  have h1 := inter_nonneg_of_isNef I hN (Divisor.toReal_nonneg hE)
  rw [hE', Divisor.toReal_add, inter_add_right,
    inter_divisorOf_right I hH hX hS hd h hsymm H h0, add_zero] at h1
  linarith

/-- With H6, `h⁰(D) = 0` for a divisor `D` with `H · D < 0` for a nef divisor `H`, once the intersection number is symmetric on prime divisors and each prime divisor is Cartier. -/
theorem h0_eq_zero_of_inter_neg
    [IsAlgClosed k] (hH : IntersectionNumberBasics k) (hX : IsProjective X) (hS : X.IsSmooth)
    (hd : X.dim = 2)
    (h : ∀ P : PrimeDivisor X, IsCartier (Finsupp.single P (1 : ℤ)))
    (hsymm : ∀ P Q : PrimeDivisor X,
      inter I (Divisor.toReal (Finsupp.single P 1)) (Divisor.toReal (Finsupp.single Q 1)) =
        inter I (Divisor.toReal (Finsupp.single Q 1)) (Divisor.toReal (Finsupp.single P 1)))
    {H : Divisor ℝ X} (hN : IsNef I H) {D : Divisor ℤ X} (hD : inter I H D.toReal < 0) :
    h0 D = 0 := by
  unfold h0
  rw [sections_eq_bot_of_inter_neg I hH hX hS hd h hsymm hN hD]
  exact finrank_bot k (FF X)

end Surface

end MinimalModel
