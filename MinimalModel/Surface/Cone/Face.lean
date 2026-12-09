/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.Cone.Base

/-!
# The face lemma

This file is step R6 of the plan `docs/reductions/S11-surface-cone.md`. Let `L` be a nef integral
divisor on a smooth projective surface, not numerically trivial, whose face `L^⊥ ∩ NE(X)` contains
a class `x` with `K · x < 0`. Then some curve `C` has `L · C = 0` and `K · C < 0`, and either
`C² ≤ 0` or the classes of `N₁(X)` are the multiples of the class of `C`
(`ConeSurface.exists_curve_of_face`).

The face has an extremal ray `e` with `K · e < 0`, by the Minkowski-Carathéodory theorem, and `e`
is extremal in `NE(X)`. Write `e` as the class of an `ℝ`-divisor `E`.

* If `E · C < 0` for a curve `C`, the decomposition lemma and the extremality put `C` on the ray.
* If `E` is nef and `E² > 0`, the classes of `N₁(X)` are the multiples of `e`.
* If `E` is nef and `E² = 0`, then `L² = 0` by the Hodge index theorem, so `L` is a positive
  multiple of `E`, and `K · L < 0`. Riemann-Roch gives an effective divisor `G` with the class of
  a multiple of `L`, and the extremality puts each component of `G` on the ray.
-/

universe u

open AlgebraicGeometry Order

namespace MinimalModel

namespace Surface

variable {k : Type u} [Field k]

namespace ConeSurface

variable {A : PairModel k} {H : Divisor ℤ A.X} (S : ConeSurface A H)
include S

set_option linter.unusedSectionVars false in
/-- If a finite sum of classes of `NE(X)` lies on an extremal ray of `NE(X)`, then so does each
term. -/
theorem forall_mem_ray_of_sum {v : CurveSpace A.X}
    (hext : ∀ a b, a ∈ A.I.coneOfCurves → b ∈ A.I.coneOfCurves → a + b ∈ ray v →
      a ∈ ray v ∧ b ∈ ray v)
    {ι : Type*} (s : Finset ι) (f : ι → CurveSpace A.X) (hf : ∀ i ∈ s, f i ∈ A.I.coneOfCurves)
    (hs : ∑ i ∈ s, f i ∈ ray v) : ∀ i ∈ s, f i ∈ ray v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun i hi => absurd hi (Finset.notMem_empty i)
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj] at hs
    have hsum : ∑ i ∈ s, f i ∈ A.I.coneOfCurves :=
      A.I.coneOfCurves.sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨h1, h2⟩ := hext _ _ (hf j (Finset.mem_insert_self j s)) hsum hs
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact h1
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) h2 i hi

/-- If the class of an effective `ℝ`-divisor `E` is nonzero and lies on an extremal ray of
`NE(X)`, then the class of some curve is a positive multiple of the generator. The class of `E`
is the sum of the classes `E (P) [P]` of its components. -/
theorem exists_curve_of_nonneg {E : Divisor ℝ A.X} (hE : 0 ≤ E) {v : CurveSpace A.X}
    (hext : ∀ a b, a ∈ A.I.coneOfCurves → b ∈ A.I.coneOfCurves → a + b ∈ ray v →
      a ∈ ray v ∧ b ∈ ray v)
    (hv : divClass A.I E ∈ ray v) (hE0 : divClass A.I E ≠ 0) :
    ∃ C : Curve A.X, ∃ s : ℝ, 0 < s ∧ A.I.curveClass C = s • v := by
  have hP : ∀ P, divClass A.I (Finsupp.single P (E P)) = E P • A.I.curveClass (S.curve P) := by
    intro P
    have hs : Finsupp.single P (E P) = E P • Finsupp.single P (1 : ℝ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, divClass_single_one A.I (S.height_eq P)]
    rfl
  have hsum : divClass A.I E = ∑ P ∈ E.support, E P • A.I.curveClass (S.curve P) := by
    conv_lhs => rw [← Finsupp.sum_single E]
    rw [Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun P _ => hP P
  have hmem : ∀ P ∈ E.support, E P • A.I.curveClass (S.curve P) ∈ A.I.coneOfCurves := by
    intro P _
    exact A.I.coneOfCurves.smul_mem (hE P) (S.curveClass_mem (S.curve P))
  have hall := S.forall_mem_ray_of_sum hext E.support _ hmem (by rw [← hsum]; exact hv)
  obtain ⟨P, hPs⟩ : E.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [hsum, h, Finset.sum_empty] at hE0
    exact hE0 rfl
  have hEP : 0 < E P := lt_of_le_of_ne (hE P) (Ne.symm (Finsupp.mem_support_iff.mp hPs))
  obtain ⟨t, ht, hteq⟩ := hall P hPs
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_smul, smul_eq_zero] at hteq
    exact S.curveClass_ne_zero _ (hteq.resolve_left hEP.ne')
  refine ⟨S.curve P, t / E P, div_pos (lt_of_le_of_ne ht (Ne.symm ht0)) hEP, ?_⟩
  rw [div_eq_inv_mul, mul_smul, ← hteq, smul_smul, inv_mul_cancel₀ hEP.ne', one_smul]

/-- The face lemma. Let `L` be a nef integral divisor that meets some curve, and `x` a class of
`NE(X)` with `L · x = 0` and `K · x < 0`. Then some curve `C` has `L · C = 0` and `K · C < 0`, and
either `C² ≤ 0` or each class of `N₁(X)` is a multiple of the class of `C`. -/
theorem exists_curve_of_face {L : Divisor ℤ A.X} (hL : IsNef A.I L.toReal)
    (hL0 : ∃ C, A.I.dot L.toReal C ≠ 0) {x : CurveSpace A.X} (hx : x ∈ A.I.coneOfCurves)
    (hxL : x (S.rc L.toReal) = 0) (hxK : x (S.rc A.P.K.K.toReal) < 0) :
    ∃ C : Curve A.X, A.I.dot L.toReal C = 0 ∧ A.I.dot A.P.K.K.toReal C < 0 ∧
      (A.I.dot (S.toDiv C) C ≤ 0 ∨ ∀ z ∈ A.I.N₁, ∃ c : ℝ, z = c • A.I.curveClass C) := by
  set F := {y : CurveSpace A.X | y ∈ A.I.coneOfCurves ∧ y (S.rc L.toReal) = 0} with hFdef
  have hF : IsClosed F :=
    S.isClosed_coneOfCurves.inter (isClosed_eq (continuous_apply _) continuous_const)
  have hadd : ∀ a ∈ F, ∀ b ∈ F, a + b ∈ F := fun a ha b hb =>
    ⟨A.I.coneOfCurves.add_mem ha.1 hb.1, by rw [Pi.add_apply, ha.2, hb.2, add_zero]⟩
  have hsmul : ∀ t : ℝ, 0 ≤ t → ∀ a ∈ F, t • a ∈ F := fun t ht a ha => by
    refine ⟨?_, by rw [Pi.smul_apply, ha.2, smul_zero]⟩
    exact A.I.coneOfCurves.smul_mem ht ha.1
  obtain ⟨n, v, hv, hsum⟩ := S.exists_sum_extremal hF (fun y hy => hy.1) hadd hsmul
    (show x ∈ F from ⟨hx, hxL⟩)
  obtain ⟨i, hi⟩ : ∃ i, v i (S.rc A.P.K.K.toReal) < 0 := by
    by_contra h
    push Not at h
    have : 0 ≤ x (S.rc A.P.K.K.toReal) := by
      rw [← hsum, Finset.sum_apply]
      exact Finset.sum_nonneg fun i _ => h i
    linarith
  obtain ⟨heF, he0, hextF⟩ := hv i
  have hext : ∀ a b, a ∈ A.I.coneOfCurves → b ∈ A.I.coneOfCurves → a + b ∈ ray (v i) →
      a ∈ ray (v i) ∧ b ∈ ray (v i) := fun a b ha hb hab =>
    S.isExtremal_of_face hL heF.2 hextF ha hb hab
  have hcurve : ∀ (C : Curve A.X) (μ : ℝ), 0 < μ → A.I.curveClass C = μ • v i →
      A.I.dot L.toReal C = 0 ∧ A.I.dot A.P.K.K.toReal C < 0 := by
    intro C μ hμ hC
    have h1 := congrFun hC (S.rc L.toReal)
    have h2 := congrFun hC (S.rc A.P.K.K.toReal)
    rw [S.curveClass_rc, Pi.smul_apply, heF.2, smul_zero] at h1
    rw [S.curveClass_rc, Pi.smul_apply, smul_eq_mul] at h2
    exact ⟨h1, by rw [h2]; exact mul_neg_of_pos_of_neg hμ hi⟩
  obtain ⟨E, hE⟩ := exists_divClass_eq A.I S.dim_eq (A.I.mem_N₁_of_mem_coneOfCurves heF.1)
  have hne : Nonempty (Curve A.X) := ⟨hL0.choose⟩
  have hHH := S.inter_self_pos hne
  have hHE : 0 < inter A.I H.toReal E := by
    have := S.apply_H_pos heF.1 he0
    rwa [← hE, divClass_apply, S.rc_coe] at this
  have hLE : inter A.I L.toReal E = 0 := by
    have := heF.2
    rwa [← hE, divClass_apply, S.rc_coe] at this
  have hKE : inter A.I A.P.K.K.toReal E < 0 := by
    rwa [← hE, divClass_apply, S.rc_coe] at hi
  by_cases hEn : ∃ C, A.I.dot E C < 0
  · -- A curve `C` with `E · C < 0` lies on the ray.
    obtain ⟨C, hC⟩ := hEn
    have heC : v i (S.rc (S.toDiv C)) < 0 := by
      rw [← hE, S.divClass_toDiv_apply]
      exact hC
    obtain ⟨b, hb, z', hz', -, hdec⟩ := S.exists_eq_smul_curveClass_add heF.1 heC
    have hbC : b • A.I.curveClass C ∈ A.I.coneOfCurves := by
      exact A.I.coneOfCurves.smul_mem hb.le (S.curveClass_mem C)
    obtain ⟨⟨t, ht, hteq⟩, -⟩ := hext _ _ hbC hz' ⟨1, zero_le_one, by rw [one_smul, ← hdec]⟩
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [zero_smul, smul_eq_zero] at hteq
      exact S.curveClass_ne_zero C (hteq.resolve_left hb.ne')
    have hCe : A.I.curveClass C = (t / b) • v i := by
      rw [div_eq_inv_mul, mul_smul, ← hteq, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
    obtain ⟨h1, h2⟩ := hcurve C (t / b) (div_pos (lt_of_le_of_ne ht (Ne.symm ht0)) hb) hCe
    exact ⟨C, h1, h2, Or.inl (S.dot_toDiv_self_neg heF.1 heC).le⟩
  push Not at hEn
  have hEE := S.inter_self_nonneg_of_isNef hEn
  rcases hEE.lt_or_eq with hEE | hEE
  · -- `E² > 0`: the classes of `N₁(X)` are the multiples of `e`.
    have hext' : ∀ a b, a ∈ A.I.coneOfCurves → b ∈ A.I.coneOfCurves →
        a + b ∈ ray (divClass A.I E) → a ∈ ray (divClass A.I E) := fun a b ha hb hab =>
      (hext a b ha hb (by rwa [← hE])).1 |> fun h => by rwa [← hE] at h
    have hall := fun z (hz : z ∈ A.I.N₁) => S.exists_eq_smul_of_isExtremal hHE hEE hext' hz
    obtain ⟨C, hKC⟩ : ∃ C, A.I.dot A.P.K.K.toReal C < 0 := by
      by_contra h
      push Not at h
      have := S.apply_nonneg_of_isNef h heF.1
      linarith
    obtain ⟨c₀, hc₀⟩ := hall _ (Submodule.subset_span ⟨C, rfl⟩)
    have hc₀pos : 0 < c₀ := by
      have h := congrFun hc₀ (S.rc H.toReal)
      rw [Pi.smul_apply, S.curveClass_rc, smul_eq_mul, divClass_apply, S.rc_coe] at h
      have h1 := S.dot_pos C
      rw [h] at h1
      exact pos_of_mul_pos_left h1 hHE.le
    rw [hE] at hc₀
    obtain ⟨h1, h2⟩ := hcurve C c₀ hc₀pos hc₀
    refine ⟨C, h1, h2, Or.inr fun z hz => ?_⟩
    obtain ⟨c, hc⟩ := hall z hz
    refine ⟨c / c₀, ?_⟩
    rw [hc, hc₀, hE, smul_smul, div_mul_cancel₀ _ hc₀pos.ne']
  · -- `E² = 0`: `L` is a positive multiple of `E`, and a multiple of `L` is effective.
    have hLL := S.inter_self_nonneg_of_isNef hL
    have hEz : ∃ C, A.I.dot E C ≠ 0 := by
      by_contra h
      push Not at h
      exact he0 (by rw [← hE]; exact (S.divClass_eq_zero_iff E).mpr h)
    have hLL0 : inter A.I L.toReal L.toReal = 0 := by
      by_contra hne'
      have := S.inter_self_neg (lt_of_le_of_ne hLL (Ne.symm hne')) hLE hEz
      linarith
    have hHL : 0 < inter A.I H.toReal L.toReal := by
      refine lt_of_le_of_ne ?_ fun h => ?_
      · have := S.apply_nonneg_of_isNef hL (S.divClass_mem_of_inter_self_pos hHH hHH)
        rwa [divClass_apply, S.rc_coe, S.symm] at this
      · obtain ⟨C, hC⟩ := hL0
        exact hC (S.dot_eq_zero hHH h.symm hLL0 C)
    have hprop := S.divClass_smul_eq hHH hLL0 hEE.symm hLE
    have hKL : inter A.I L.toReal A.P.K.K.toReal < 0 := by
      have h := congrFun hprop (S.rc A.P.K.K.toReal)
      rw [Pi.smul_apply, Pi.smul_apply, divClass_apply, divClass_apply, S.rc_coe, smul_eq_mul,
        smul_eq_mul, S.symm A.P.K.K.toReal L.toReal] at h
      by_contra hle
      push Not at hle
      nlinarith [mul_nonneg hHE.le hle, mul_neg_of_pos_of_neg hHL hKE]
    -- Riemann-Roch for `m L`.
    obtain ⟨χ, hRR⟩ := S.riemannRoch
    obtain ⟨m, hm⟩ := exists_nat_gt (max (|inter A.I H.toReal A.P.K.K.toReal| /
      inter A.I H.toReal L.toReal) (2 * |(χ : ℝ)| / -inter A.I L.toReal A.P.K.K.toReal))
    have hm1 : |inter A.I H.toReal A.P.K.K.toReal| < m * inter A.I H.toReal L.toReal := by
      have h := (le_max_left _ _).trans_lt hm
      rwa [div_lt_iff₀ hHL] at h
    have hm2 : 2 * |(χ : ℝ)| < m * -inter A.I L.toReal A.P.K.K.toReal := by
      have h := (le_max_right _ _).trans_lt hm
      rwa [div_lt_iff₀ (by linarith)] at h
    have hm0 : (0 : ℝ) < m := by
      by_contra h
      push Not at h
      nlinarith [abs_nonneg (inter A.I H.toReal A.P.K.K.toReal)]
    set D : Divisor ℤ A.X := (m : ℤ) • L with hD
    have hDr : D.toReal = (m : ℝ) • L.toReal := by
      rw [hD, Divisor.toReal_zsmul]
      push_cast
      rfl
    have hKD : h0 (A.P.K.K - D) = 0 := by
      refine S.vanish H.toReal _ S.isNef_H ?_
      rw [Divisor.toReal_sub, inter_sub_right, hDr, inter_smul_right]
      linarith [le_abs_self (inter A.I H.toReal A.P.K.K.toReal)]
    have hDD : inter A.I D.toReal (D - A.P.K.K).toReal =
        -(m * inter A.I L.toReal A.P.K.K.toReal) := by
      rw [Divisor.toReal_sub, hDr, inter_sub_right, inter_smul_right, S.inter_smul_left',
        S.inter_smul_left', hLL0]
      ring
    have hD0 : 0 < h0 D := by
      have h := hRR D
      rw [hDD, hKD, Nat.cast_zero, add_zero] at h
      have h' : (0 : ℝ) < h0 D := by linarith [neg_abs_le (χ : ℝ)]
      exact_mod_cast h'
    obtain ⟨G, hG, hGdot⟩ := S.sections D hD0
    have hGcl : divClass A.I G.toReal = ((m : ℝ) * (inter A.I H.toReal L.toReal /
        inter A.I H.toReal E)) • v i := by
      rw [S.divClass_eq_of_forall_dot_eq hGdot, hDr, map_smul, mul_smul, ← hE]
      congr 1
      rw [div_eq_inv_mul, mul_smul, ← hprop, smul_smul, inv_mul_cancel₀ hHE.ne', one_smul]
    have hcoef : 0 < (m : ℝ) * (inter A.I H.toReal L.toReal / inter A.I H.toReal E) :=
      mul_pos hm0 (div_pos hHL hHE)
    obtain ⟨C, s, hs, hCs⟩ := S.exists_curve_of_nonneg (Divisor.toReal_nonneg hG) hext
      ⟨_, hcoef.le, hGcl⟩ (by rw [hGcl]; exact smul_ne_zero hcoef.ne' he0)
    obtain ⟨h1, h2⟩ := hcurve C s hs hCs
    refine ⟨C, h1, h2, Or.inl (le_of_eq ?_)⟩
    have e1 := congrFun hCs (S.rc (S.toDiv C))
    have e2 := congrFun hCs (S.rc E)
    rw [S.curveClass_rc, Pi.smul_apply, smul_eq_mul, ← hE, S.divClass_toDiv_apply] at e1
    rw [S.curveClass_rc, Pi.smul_apply, smul_eq_mul, ← hE, divClass_apply, S.rc_coe, ← hEE,
      mul_zero] at e2
    rw [e1, e2, mul_zero]

end ConeSurface

end Surface

end MinimalModel
