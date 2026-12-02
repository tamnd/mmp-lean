/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.Hypotheses

/-!
# Linearity of the intersection number on a surface

The intersection number `Surface.inter I D E` of two `ℝ`-divisors on a surface is the sum of `E(P) (D · P)` over the prime divisors `P`, where `D · P` is the value `IntersectionData.dot` of `I`. This file proves the first facts about it that do not depend on the choice of `I`:

* `Surface.inter I D E` is linear in `E` (`MinimalModel.Surface.inter_add_right`, `MinimalModel.Surface.inter_smul_right`), and `D · P = I.dot D P` for a curve `P` (`MinimalModel.Surface.inter_single_one_right`);
* it is linear in `D` on the `ℝ`-Cartier divisors (`MinimalModel.Surface.inter_add_left`, `MinimalModel.Surface.inter_smul_left`), by the fields `dot_add` and `dot_smul` of `IntersectionData`;
* a nef divisor meets each effective divisor nonnegatively (`MinimalModel.Surface.inter_nonneg_of_isNef`).

It also proves that the `ℝ`-Cartier divisors are closed under the linear operations, and that `Divisor.toReal` is additive.

This is part of step A3 of milestone S5.
-/

universe u

open AlgebraicGeometry Order

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

/-! ## Integral divisors as `ℝ`-divisors -/

@[simp]
theorem Divisor.toReal_apply (D : Divisor ℤ X) (P : PrimeDivisor X) : D.toReal P = (D P : ℝ) :=
  rfl

@[simp]
theorem Divisor.toReal_zero : (0 : Divisor ℤ X).toReal = 0 :=
  Finsupp.ext fun P => by simp

theorem Divisor.toReal_add (D D' : Divisor ℤ X) : (D + D').toReal = D.toReal + D'.toReal :=
  Finsupp.ext fun P => by simp

theorem Divisor.toReal_neg (D : Divisor ℤ X) : (-D).toReal = -D.toReal :=
  Finsupp.ext fun P => by simp

theorem Divisor.toReal_sub (D D' : Divisor ℤ X) : (D - D').toReal = D.toReal - D'.toReal :=
  Finsupp.ext fun P => by simp

theorem Divisor.toReal_zsmul (n : ℤ) (D : Divisor ℤ X) : (n • D).toReal = (n : ℝ) • D.toReal :=
  Finsupp.ext fun P => by simp

theorem Divisor.toReal_single (P : PrimeDivisor X) (n : ℤ) :
    Divisor.toReal (Finsupp.single P n) = Finsupp.single P (n : ℝ) :=
  Finsupp.mapRange_single

theorem Divisor.toReal_nonneg {D : Divisor ℤ X} (h : 0 ≤ D) : 0 ≤ D.toReal :=
  Finsupp.le_def.mpr fun P => by simpa using Finsupp.le_def.mp h P

/-! ## `ℝ`-Cartier divisors -/

/-- A Cartier divisor is `ℝ`-Cartier. -/
theorem IsCartier.isRCartier_toReal {D : Divisor ℤ X} (h : IsCartier D) : IsRCartier D.toReal :=
  Submodule.subset_span ⟨D, h, rfl⟩

theorem IsRCartier.zero : IsRCartier (0 : Divisor ℝ X) :=
  Submodule.zero_mem _

theorem IsRCartier.add {D D' : Divisor ℝ X} (hD : IsRCartier D) (hD' : IsRCartier D') :
    IsRCartier (D + D') :=
  Submodule.add_mem _ hD hD'

theorem IsRCartier.smul (r : ℝ) {D : Divisor ℝ X} (hD : IsRCartier D) : IsRCartier (r • D) :=
  Submodule.smul_mem _ r hD

theorem IsRCartier.neg {D : Divisor ℝ X} (hD : IsRCartier D) : IsRCartier (-D) :=
  Submodule.neg_mem _ hD

theorem IsRCartier.sub {D D' : Divisor ℝ X} (hD : IsRCartier D) (hD' : IsRCartier D') :
    IsRCartier (D - D') :=
  Submodule.sub_mem _ hD hD'

/-! ## Linearity in the second divisor -/

namespace Surface

variable (I : IntersectionData X)

theorem inter_zero_right (D : Divisor ℝ X) : inter I D 0 = 0 :=
  Finsupp.sum_zero_index

theorem inter_add_right (D E E' : Divisor ℝ X) :
    inter I D (E + E') = inter I D E + inter I D E' :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem inter_smul_right (D : Divisor ℝ X) (r : ℝ) (E : Divisor ℝ X) :
    inter I D (r • E) = r * inter I D E := by
  unfold inter
  rw [Finsupp.sum_smul_index' fun _ => zero_mul _, Finsupp.mul_sum]
  simp only [smul_eq_mul, mul_assoc]

theorem inter_neg_right (D E : Divisor ℝ X) : inter I D (-E) = -inter I D E := by
  rw [← neg_one_smul ℝ E, inter_smul_right, neg_one_mul]

theorem inter_sub_right (D E E' : Divisor ℝ X) :
    inter I D (E - E') = inter I D E - inter I D E' := by
  rw [sub_eq_add_neg, inter_add_right, inter_neg_right, ← sub_eq_add_neg]

theorem inter_single_right (D : Divisor ℝ X) (P : PrimeDivisor X) (c : ℝ) :
    inter I D (Finsupp.single P c) = c * if h : height P.1 = 1 then I.dot D ⟨P.1, h⟩ else 0 :=
  Finsupp.sum_single_index (zero_mul _)

/-- The intersection number of `D` with a prime divisor `P` whose point is a curve is the value `I.dot D P`. -/
theorem inter_single_one_right (D : Divisor ℝ X) {P : PrimeDivisor X} (h : height P.1 = 1) :
    inter I D (Finsupp.single P 1) = I.dot D ⟨P.1, h⟩ := by
  rw [inter_single_right, one_mul, dif_pos h]

/-! ## Linearity in the first divisor -/

theorem inter_add_left {D D' : Divisor ℝ X} (hD : IsRCartier D) (hD' : IsRCartier D')
    (E : Divisor ℝ X) : inter I (D + D') E = inter I D E + inter I D' E := by
  unfold inter
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun P _ => ?_
  split_ifs with h
  · exact (congrArg (E P * ·) (I.dot_add D D' hD hD' _)).trans (mul_add _ _ _)
  · simp

theorem inter_smul_left (r : ℝ) {D : Divisor ℝ X} (hD : IsRCartier D) (E : Divisor ℝ X) :
    inter I (r • D) E = r * inter I D E := by
  unfold inter
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun P _ => ?_
  split_ifs with h
  · exact (congrArg (E P * ·) (I.dot_smul r D hD _)).trans (mul_left_comm _ _ _)
  · simp

theorem inter_neg_left {D : Divisor ℝ X} (hD : IsRCartier D) (E : Divisor ℝ X) :
    inter I (-D) E = -inter I D E := by
  rw [← neg_one_smul ℝ D, inter_smul_left I _ hD, neg_one_mul]

theorem inter_sub_left {D D' : Divisor ℝ X} (hD : IsRCartier D) (hD' : IsRCartier D')
    (E : Divisor ℝ X) : inter I (D - D') E = inter I D E - inter I D' E := by
  rw [sub_eq_add_neg, inter_add_left I hD hD'.neg, inter_neg_left I hD', ← sub_eq_add_neg]

/-! ## Nef divisors -/

/-- A nef divisor meets each effective divisor nonnegatively. -/
theorem inter_nonneg_of_isNef {D : Divisor ℝ X} (hD : IsNef I D) {E : Divisor ℝ X} (hE : 0 ≤ E) :
    0 ≤ inter I D E :=
  Finsupp.sum_nonneg fun P _ => mul_nonneg (by simpa using Finsupp.le_def.mp hE P)
    (by split_ifs; exacts [hD _, le_rfl])

end Surface

end MinimalModel
