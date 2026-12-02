/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.IntersectionNumbers
import MinimalModel.Surface.Points
import MinimalModel.Surface.Sections
import MinimalModel.Surface.PrincipalDivisor
import MinimalModel.Surface.Intersection

/-!
# Intersection numbers and principal divisors

This file derives the first consequences of the named hypothesis H6 (`IntersectionNumberBasics`) on a smooth projective surface `X`.

* A witness of `IsIntersectionNumber D C d` gives a witness of `IsIntersectionNumber (D + div f) C d` with the same `d` (`MinimalModel.IsIntersectionNumber.add_divisorOf`), and a witness of `IsIntersectionNumber 0 C 0` (`MinimalModel.IsIntersectionNumber.zero_of`). These two facts do not use H6.
* With the uniqueness of H6, the value `I.dot D C` of each `IntersectionData` on a Cartier divisor `D` is the intersection number (`MinimalModel.IntersectionData.dot_eq_of_isIntersectionNumber`), so `D · div f = 0` and linearly equivalent Cartier divisors have the same intersection numbers (`MinimalModel.IntersectionData.dot_divisorOf`, `MinimalModel.IntersectionData.dot_eq_of_isPrincipal_sub`).
* With the local positivity of H6, an effective Cartier divisor meets each curve outside its support nonnegatively, and two distinct curves meet nonnegatively, and positively when their closures meet (`MinimalModel.IntersectionData.dot_single_nonneg`, `MinimalModel.IntersectionData.one_le_dot_single`).

This is part of step A3 of milestone S5.
-/

universe u

open AlgebraicGeometry Order

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

/-! ## Cartier divisors -/

theorem IsCartier.zero : IsCartier (0 : Divisor ℤ X) := fun _ =>
  ⟨⊤, trivial, 1, one_ne_zero, fun P _ => by
    rw [Finsupp.zero_apply, ← map_one (algebraMap k (FF X)), ordAt_algebraMap]⟩

/-- A Cartier divisor plus a principal divisor is Cartier. -/
theorem IsCartier.add_divisorOf {D : Divisor ℤ X} (hD : IsCartier D) {f : FF X} (hf : f ≠ 0) :
    IsCartier (D + divisorOf f) := fun x => by
  obtain ⟨U, hx, φ, hφ, hDφ⟩ := hD x
  refine ⟨U, hx, φ * f, mul_ne_zero hφ hf, fun P hP => ?_⟩
  rw [Finsupp.add_apply, hDφ P hP, divisorOf_apply, ordAt_mul_of_ne_zero hφ hf]

/-! ## Witnesses of intersection numbers -/

/-- Moving `D` by a principal divisor does not change the intersection number given by a witness: replace the rational function `g` of the witness by `g f⁻¹`. -/
theorem IsIntersectionNumber.add_divisorOf {D : Divisor ℤ X} {C : Curve X} {d : ℤ}
    (h : IsIntersectionNumber D C d) {f : FF X} (hf : f ≠ 0) :
    IsIntersectionNumber (D + divisorOf f) C d := by
  obtain ⟨g, hg, e, he, hd, hw⟩ := h
  refine ⟨g * f⁻¹, mul_ne_zero hg (inv_ne_zero hf), e, he, hd, fun w => ?_⟩
  obtain ⟨p, hp, hc, U, hU, s, hs, hQ, hws⟩ := hw w
  refine ⟨p, hp, hc, U, hU, s, hs, fun Q hQU => ?_, hws⟩
  rw [← hQ Q hQU, Finsupp.add_apply, divisorOf_apply,
    ordAt_mul_of_ne_zero hg (inv_ne_zero hf), ordAt_inv hf]
  ring

/-- The centres of the places of `C` in a witness of an intersection number give a witness that `0 · C = 0`. -/
theorem IsIntersectionNumber.zero_of {D : Divisor ℤ X} {C : Curve X} {d : ℤ}
    (h : IsIntersectionNumber D C d) : IsIntersectionNumber 0 C 0 := by
  obtain ⟨_, _, _, _, _, hw⟩ := h
  refine ⟨1, one_ne_zero, 0, by simp, by simp, fun w => ?_⟩
  obtain ⟨p, hp, hc, U, hU, _, _, _, _⟩ := hw w
  refine ⟨p, hp, hc, U, hU, 1, isUnit_one, fun Q _ => ?_, ?_⟩
  · rw [Finsupp.zero_apply, zero_add, map_one]
  · simp

/-! ## Consequences of H6 -/

/-- With H6, the intersection number of a Cartier divisor and a curve is unique. -/
theorem isIntersectionNumber_unique
    [IsAlgClosed k] (hH : IntersectionNumberBasics k) (hX : IsProjective X) (hS : X.IsSmooth)
    (hd : X.dim = 2) {D : Divisor ℤ X} (hD : IsCartier D) {C : Curve X}
    {d d' : ℤ} (h : IsIntersectionNumber D C d) (h' : IsIntersectionNumber D C d') : d = d' :=
  (hH X hX hS hd).1 D hD C d d' h h'

/-- With H6, the value of an `IntersectionData` on a Cartier divisor `D` and a curve `C` is each intersection number of `D` and `C`. -/
theorem IntersectionData.dot_eq_of_isIntersectionNumber
    [IsAlgClosed k] (hH : IntersectionNumberBasics k) (hX : IsProjective X) (hS : X.IsSmooth)
    (hd : X.dim = 2) (I : IntersectionData X)
    {D : Divisor ℤ X} (hD : IsCartier D) {C : Curve X} {d : ℤ}
    (h : IsIntersectionNumber D C d) : I.dot D.toReal C = d := by
  obtain ⟨d', h', hdot⟩ := I.dot_cartier D hD C
  rw [hdot, isIntersectionNumber_unique hH hX hS hd hD h' h]

/-- With H6, moving a Cartier divisor by a principal divisor does not change its intersection numbers. -/
theorem IntersectionData.dot_add_divisorOf
    [IsAlgClosed k] (hH : IntersectionNumberBasics k) (hX : IsProjective X) (hS : X.IsSmooth)
    (hd : X.dim = 2) (I : IntersectionData X) {D : Divisor ℤ X}
    (hD : IsCartier D) {f : FF X} (hf : f ≠ 0) (C : Curve X) :
    I.dot (D + divisorOf f).toReal C = I.dot D.toReal C := by
  obtain ⟨d, h, hdot⟩ := I.dot_cartier D hD C
  rw [hdot, I.dot_eq_of_isIntersectionNumber hH hX hS hd (hD.add_divisorOf hf)
    (h.add_divisorOf hf)]

/-- With H6, a principal divisor meets each curve with intersection number `0`. -/
theorem IntersectionData.dot_divisorOf
    [IsAlgClosed k] (hH : IntersectionNumberBasics k) (hX : IsProjective X) (hS : X.IsSmooth)
    (hd : X.dim = 2) (I : IntersectionData X) {f : FF X} (hf : f ≠ 0)
    (C : Curve X) : I.dot (divisorOf f).toReal C = 0 := by
  obtain ⟨d, h, -⟩ := I.dot_cartier 0 IsCartier.zero C
  have := I.dot_eq_of_isIntersectionNumber hH hX hS hd (IsCartier.add_divisorOf IsCartier.zero hf)
    (h.zero_of.add_divisorOf hf)
  rwa [zero_add, Int.cast_zero] at this

/-- With H6, linearly equivalent Cartier divisors have the same intersection numbers. -/
theorem IntersectionData.dot_eq_of_isPrincipal_sub
    [IsAlgClosed k] (hH : IntersectionNumberBasics k) (hX : IsProjective X) (hS : X.IsSmooth)
    (hd : X.dim = 2) (I : IntersectionData X) {D D' : Divisor ℤ X}
    (hD' : IsCartier D') (h : IsPrincipal (D - D')) (C : Curve X) :
    I.dot D.toReal C = I.dot D'.toReal C := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨hf0, hDf⟩ := isDivOn_univ_iff.mp hf
  rw [show D = D' + divisorOf f by rw [← hDf, add_sub_cancel],
    I.dot_add_divisorOf hH hX hS hd hD' hf0]

/-- With H6, an effective Cartier divisor meets each curve outside its support nonnegatively. -/
theorem IntersectionData.dot_nonneg_of_nonneg
    [IsAlgClosed k] (hH : IntersectionNumberBasics k) (hX : IsProjective X) (hS : X.IsSmooth)
    (hd : X.dim = 2) (I : IntersectionData X) {D : Divisor ℤ X}
    (hD : IsCartier D) (h0 : 0 ≤ D) {C : Curve X} (hC : C.1 ∉ D.supp) :
    0 ≤ I.dot D.toReal C := by
  obtain ⟨d, h, hdot⟩ := I.dot_cartier D hD C
  rw [hdot]
  exact_mod_cast ((hH X hX hS hd).2 D hD h0 C hC d h).1

/-- With H6, an effective Cartier divisor meets each curve outside its support whose closure meets its support positively. -/
theorem IntersectionData.one_le_dot_of_nonneg
    [IsAlgClosed k] (hH : IntersectionNumberBasics k) (hX : IsProjective X) (hS : X.IsSmooth)
    (hd : X.dim = 2) (I : IntersectionData X) {D : Divisor ℤ X}
    (hD : IsCartier D) (h0 : 0 ≤ D) {C : Curve X} (hC : C.1 ∉ D.supp)
    (hp : ∃ p ∈ D.supp, C.1 ⤳ p) : 1 ≤ I.dot D.toReal C := by
  obtain ⟨d, h, hdot⟩ := I.dot_cartier D hD C
  rw [hdot]
  exact_mod_cast ((hH X hX hS hd).2 D hD h0 C hC d h).2 hp

/-! ## Two curves -/

/-- On a surface, a prime divisor that specializes to a curve is that curve. -/
theorem PrimeDivisor.eq_curve_of_specializes (hd : X.dim = 2) (P : PrimeDivisor X) {C : Curve X}
    (h : P.1 ⤳ C.1) : P.1 = C.1 := by
  have hP : height P.1 = 1 := (NormalVariety.coheight_eq_one_iff_height_eq_one hd).mp P.2
  by_contra hne
  have hlt : C.1 < P.1 :=
    lt_of_le_not_ge h fun h' => hne ((show C.1 ⤳ P.1 from h').antisymm h).eq.symm
  have h2 := height_add_one_le hlt
  rw [hP, C.2] at h2
  exact lt_irrefl 1 ((ENat.add_one_le_iff ENat.one_ne_top).mp h2)

/-- On a surface, a curve other than a prime divisor `P` is not in the support of a multiple of `P`. -/
theorem curve_not_mem_supp_single (hd : X.dim = 2) {P : PrimeDivisor X} {C : Curve X}
    (hne : P.1 ≠ C.1) (n : ℤ) : C.1 ∉ Divisor.supp (Finsupp.single P n) := by
  classical
  rintro ⟨Q, hQ, hQC⟩
  rw [Finsupp.single_apply] at hQ
  split_ifs at hQ with h
  · subst h
    exact hne (PrimeDivisor.eq_curve_of_specializes hd _ hQC)
  · exact hQ rfl

/-- With H6, two distinct curves of a smooth projective surface meet nonnegatively. -/
theorem IntersectionData.dot_single_nonneg
    [IsAlgClosed k] (hH : IntersectionNumberBasics k) (hX : IsProjective X) (hS : X.IsSmooth)
    (hd : X.dim = 2) (I : IntersectionData X) {P : PrimeDivisor X}
    (hP : IsCartier (Finsupp.single P 1)) {C : Curve X} (hne : P.1 ≠ C.1) :
    0 ≤ I.dot (Divisor.toReal (Finsupp.single P 1)) C :=
  I.dot_nonneg_of_nonneg hH hX hS hd hP (Finsupp.single_nonneg.mpr zero_le_one)
    (curve_not_mem_supp_single hd hne 1)

/-- With H6, two distinct curves of a smooth projective surface whose closures meet have intersection number at least one. -/
theorem IntersectionData.one_le_dot_single
    [IsAlgClosed k] (hH : IntersectionNumberBasics k) (hX : IsProjective X) (hS : X.IsSmooth)
    (hd : X.dim = 2) (I : IntersectionData X) {P : PrimeDivisor X}
    (hP : IsCartier (Finsupp.single P 1)) {C : Curve X} (hne : P.1 ≠ C.1) {p : X.toScheme}
    (hPp : P.1 ⤳ p) (hCp : C.1 ⤳ p) : 1 ≤ I.dot (Divisor.toReal (Finsupp.single P 1)) C :=
  I.one_le_dot_of_nonneg hH hX hS hd hP (Finsupp.single_nonneg.mpr zero_le_one)
    (curve_not_mem_supp_single hd hne 1) ⟨p, ⟨P, by simp, hPp⟩, hCp⟩

end MinimalModel
