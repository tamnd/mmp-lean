/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.Cone.ConeOfCurves

/-!
# Local finiteness of the `K`-negative curves

This file is step R4 of the plan `docs/reductions/S11-surface-cone.md`. On a smooth projective
surface `X` with an ample divisor `H`:

* a curve `C` with `K · C < 0` has `C² ≥ -1`, and `C² = K · C = -1` when `C² < 0`; a curve with
  `C² ≤ 0` has `K · C ≥ -2` (`ConeSurface.neg_one_le_dot_self`,
  `ConeSurface.dot_self_eq_neg_one`, `ConeSurface.neg_two_le_dot_K`);
* the classes of the curves `C` with `C² ≥ -1` and `H · C ≤ B` form a finite set
  (`ConeSurface.finite_curveClass`). The Hodge index theorem bounds the values of such a class
  on finitely many divisors that separate `N₁(X)`, and these values are integers;
* an extremal ray of `NE(X)` spanned by the class of a divisor `E` with `E² > 0` contains each
  class of `N₁(X)` up to sign (`ConeSurface.exists_eq_smul_of_isExtremal`). The divisors close
  to `E` have a positive square, so their classes lie in `NE(X)`. So all the curves span the same
  ray when one curve of positive square spans an extremal ray
  (`ConeSurface.curveClass_eq_smul_of_isExtremal`).
-/

universe u

open AlgebraicGeometry Order

namespace MinimalModel

namespace Surface

variable {k : Type u} [Field k]

/-- The ray of a positive multiple of a class is the ray of the class. -/
theorem ray_smul_of_pos {X : NormalVariety k} {z : CurveSpace X} {c : ℝ} (hc : 0 < c) :
    ray (c • z) = ray z := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t * c, mul_nonneg ht hc.le, by rw [smul_smul]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t / c, div_nonneg ht hc.le, by rw [smul_smul, div_mul_cancel₀ _ hc.ne']⟩

namespace ConeSurface

variable {A : PairModel k} {H : Divisor ℤ A.X} (S : ConeSurface A H)
include S

/-! ## Integral values -/

/-- The divisor of a curve is the `ℝ`-divisor of an integral divisor. -/
theorem toDiv_eq (C : Curve A.X) :
    S.toDiv C = Divisor.toReal (Finsupp.single (S.prime C) 1) := by
  rw [Divisor.toReal_single, Int.cast_one]
  rfl

/-- The intersection number of an integral divisor and a curve is an integer. -/
theorem exists_dot_eq_intCast (D : Divisor ℤ A.X) (C : Curve A.X) :
    ∃ d : ℤ, A.I.dot D.toReal C = d := by
  obtain ⟨d, -, hd⟩ := A.I.dot_cartier D (S.cartier D) C
  exact ⟨d, hd⟩

/-- The intersection number of two curves is an integer. -/
theorem exists_dot_toDiv_eq_intCast (C' C : Curve A.X) : ∃ d : ℤ, A.I.dot (S.toDiv C') C = d := by
  rw [S.toDiv_eq]
  exact S.exists_dot_eq_intCast _ C

/-! ## The `K`-negative curves -/

/-- The adjunction bound `C² + K · C ≥ -2`. -/
theorem neg_two_le_dot_self_add (C : Curve A.X) :
    -2 ≤ A.I.dot (S.toDiv C) C + A.I.dot A.P.K.K.toReal C := by
  have h := S.adjunction (S.prime C) (S.height_eq _)
  rw [S.canonical, ← S.toDiv_eq] at h
  exact h

/-- A curve `C` with `K · C < 0` has `C² ≥ -1`. -/
theorem neg_one_le_dot_self {C : Curve A.X} (hK : A.I.dot A.P.K.K.toReal C < 0) :
    -1 ≤ A.I.dot (S.toDiv C) C := by
  have h := S.neg_two_le_dot_self_add C
  obtain ⟨a, ha⟩ := S.exists_dot_toDiv_eq_intCast C C
  obtain ⟨b, hb⟩ := S.exists_dot_eq_intCast A.P.K.K C
  rw [ha, hb] at h
  rw [hb] at hK
  rw [ha]
  have h' : (-2 : ℤ) ≤ a + b := by exact_mod_cast h
  have hK' : b < 0 := by exact_mod_cast hK
  have : (-1 : ℤ) ≤ a := by omega
  exact_mod_cast this

/-- A curve `C` with `K · C < 0` and `C² < 0` has `C² = K · C = -1`. -/
theorem dot_self_eq_neg_one {C : Curve A.X} (hK : A.I.dot A.P.K.K.toReal C < 0)
    (hC : A.I.dot (S.toDiv C) C < 0) :
    A.I.dot (S.toDiv C) C = -1 ∧ A.I.dot A.P.K.K.toReal C = -1 := by
  have h := S.neg_two_le_dot_self_add C
  obtain ⟨a, ha⟩ := S.exists_dot_toDiv_eq_intCast C C
  obtain ⟨b, hb⟩ := S.exists_dot_eq_intCast A.P.K.K C
  rw [ha, hb] at h ⊢
  rw [hb] at hK
  rw [ha] at hC
  have h' : (-2 : ℤ) ≤ a + b := by exact_mod_cast h
  have hK' : b < 0 := by exact_mod_cast hK
  have hC' : a < 0 := by exact_mod_cast hC
  have ha1 : a = -1 := by omega
  have hb1 : b = -1 := by omega
  exact ⟨by rw [ha1]; norm_num, by rw [hb1]; norm_num⟩

/-- A curve `C` with `C² ≤ 0` has `K · C ≥ -2`. -/
theorem neg_two_le_dot_K {C : Curve A.X} (hC : A.I.dot (S.toDiv C) C ≤ 0) :
    -2 ≤ A.I.dot A.P.K.K.toReal C := by
  have h := S.neg_two_le_dot_self_add C
  linarith

/-! ## Finitely many classes of bounded degree -/

/-- The Hodge index theorem bounds `F · G` for the divisors `G` with `G² ≥ -1` and `0 ≤ H · G ≤ B`: `H² (F ± G)² ≤ (H · (F ± G))²`. -/
theorem abs_inter_le (F : Divisor ℝ A.X) {G : Divisor ℝ A.X} {B : ℝ}
    (hHH : 0 < inter A.I H.toReal H.toReal) (hG : -1 ≤ inter A.I G G)
    (hHG0 : 0 ≤ inter A.I H.toReal G) (hHG : inter A.I H.toReal G ≤ B) :
    |inter A.I F G| ≤ ((|inter A.I H.toReal F| + B) ^ 2 +
      inter A.I H.toReal H.toReal * |inter A.I F F| + inter A.I H.toReal H.toReal) /
      (2 * inter A.I H.toReal H.toReal) := by
  have hp := S.hodge H.toReal ((1 : ℝ) • F + (1 : ℝ) • G) hHH
  have hm := S.hodge H.toReal ((1 : ℝ) • F + (-1 : ℝ) • G) hHH
  rw [S.inter_smul_add_smul', S.inter_smul_add_smul_right] at hp hm
  set η := inter A.I H.toReal H.toReal
  set hF := inter A.I H.toReal F
  set hG' := inter A.I H.toReal G
  have e1 : (1 * hF + 1 * hG') ^ 2 ≤ (|hF| + B) ^ 2 :=
    sq_le_sq' (by linarith [neg_abs_le hF]) (by linarith [le_abs_self hF])
  have e2 : (1 * hF + -1 * hG') ^ 2 ≤ (|hF| + B) ^ 2 :=
    sq_le_sq' (by linarith [neg_abs_le hF]) (by linarith [le_abs_self hF])
  have e3 : -(η * inter A.I F F) ≤ η * |inter A.I F F| := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) hHH.le
  rw [le_div_iff₀ (by positivity)]
  rcases abs_cases (inter A.I F G) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith

/-- The classes of the curves `C` with `C² ≥ -1` and `H · C ≤ B` form a finite set. -/
theorem finite_curveClass (B : ℝ) :
    {z | ∃ C, A.I.curveClass C = z ∧ -1 ≤ A.I.dot (S.toDiv C) C ∧
      A.I.dot H.toReal C ≤ B}.Finite := by
  classical
  by_cases hne : Nonempty (Curve A.X)
  swap
  · convert Set.finite_empty
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨C, -⟩
    exact hne ⟨C⟩
  have hHH := S.inter_self_pos hne
  obtain ⟨n, c, hc⟩ := exists_fin_curves A.I
  choose g hg using fun j C => S.exists_dot_toDiv_eq_intCast (c j) C
  set R : Fin n → ℝ := fun j => ((|inter A.I H.toReal (S.toDiv (c j))| + B) ^ 2 +
      inter A.I H.toReal H.toReal * |inter A.I (S.toDiv (c j)) (S.toDiv (c j))| +
      inter A.I H.toReal H.toReal) / (2 * inter A.I H.toReal H.toReal)
  set N : ℤ := ⌈∑ j, |R j|⌉
  let V : Set (Fin n → ℤ) := Set.pi Set.univ fun _ => Set.Icc (-N) N
  have hV : V.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  let F : (Fin n → ℤ) → CurveSpace A.X := fun v =>
    if h : ∃ C, (fun j => g j C) = v then A.I.curveClass h.choose else 0
  refine (hV.image F).subset ?_
  rintro _ ⟨C, rfl, hC1, hCB⟩
  refine ⟨fun j => g j C, fun j _ => ?_, ?_⟩
  · have hb := S.abs_inter_le (S.toDiv (c j)) hHH (G := S.toDiv C) (B := B)
      (by rw [S.inter_toDiv]; exact hC1) (by rw [S.inter_toDiv]; exact (S.dot_pos C).le)
      (by rw [S.inter_toDiv]; exact hCB)
    rw [S.inter_toDiv, hg] at hb
    have hR : R j ≤ ∑ j, |R j| :=
      (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (R i))
        (Finset.mem_univ j))
    have hN : ∑ j, |R j| ≤ (N : ℝ) := Int.le_ceil _
    have h1 : |((g j C : ℤ) : ℝ)| ≤ N := hb.trans (hR.trans hN)
    rw [abs_le] at h1
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  · have h : ∃ C', (fun j => g j C') = fun j => g j C := ⟨C, rfl⟩
    simp only [F, h, ↓reduceDIte]
    refine S.curveClass_eq_of_forall_dot_eq hc fun j => ?_
    rw [hg, hg]
    exact congrArg (fun v : Fin n → ℤ => (v j : ℝ)) h.choose_spec

/-! ## An extremal ray of positive square -/

/-- Let `E` be an `ℝ`-divisor with `E² > 0` and `H · E > 0` whose class spans an extremal ray of `NE(X)`. Then each class of `N₁(X)` is a multiple of the class of `E`. For a divisor `D'` orthogonal to `E` and a small `δ > 0`, the divisors `E ± δ D'` have a positive square and a positive `H`-degree, so their classes lie in `NE(X)`, and their sum is `2 E`. So the class of `E + δ D'` lies on the ray of `E`, which forces the class of `D'` to be zero. -/
theorem exists_eq_smul_of_isExtremal {E : Divisor ℝ A.X} (hHE : 0 < inter A.I H.toReal E)
    (hEE : 0 < inter A.I E E)
    (hext : ∀ a b, a ∈ A.I.coneOfCurves → b ∈ A.I.coneOfCurves →
      a + b ∈ ray (divClass A.I E) → a ∈ ray (divClass A.I E))
    {z : CurveSpace A.X} (hz : z ∈ A.I.N₁) : ∃ c : ℝ, z = c • divClass A.I E := by
  obtain ⟨D, rfl⟩ := exists_divClass_eq A.I S.dim_eq hz
  set c := inter A.I E D / inter A.I E E with hc
  set D' := (1 : ℝ) • D + (-c) • E
  have hED' : inter A.I E D' = 0 := by
    rw [S.inter_smul_add_smul_right, hc, neg_mul, div_mul_cancel₀ _ hEE.ne']
    ring
  have hq : 0 ≤ -inter A.I D' D' := neg_nonneg.mpr (S.inter_self_nonpos hEE hED')
  set q := -inter A.I D' D'
  set p := |inter A.I H.toReal D'|
  set δ := min 1 (min (inter A.I E E / (2 * (q + 1))) (inter A.I H.toReal E / (2 * (p + 1))))
  have hp : 0 ≤ p := abs_nonneg _
  have hδ : 0 < δ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (2 * (q + 1)) ≤ inter A.I E E :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : δ * (2 * (p + 1)) ≤ inter A.I H.toReal E :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hδq : δ * δ * q ≤ δ * q := by
    have := mul_le_mul_of_nonneg_right hδ1 (mul_nonneg hδ.le hq)
    nlinarith
  have hmem : ∀ s : ℝ, |s| ≤ δ → divClass A.I ((1 : ℝ) • E + s • D') ∈ A.I.coneOfCurves := by
    intro s hs
    have hss : s * s ≤ δ * δ := by
      rw [← abs_mul_abs_self s]
      exact mul_le_mul hs hs (abs_nonneg s) hδ.le
    refine S.divClass_mem_of_inter_self_pos ?_ ?_
    · rw [S.inter_smul_add_smul_right]
      have h1 : -(δ * p) ≤ s * inter A.I H.toReal D' := by
        have := abs_mul s (inter A.I H.toReal D')
        have h2 : |s| * p ≤ δ * p := mul_le_mul_of_nonneg_right hs hp
        linarith [neg_abs_le (s * inter A.I H.toReal D')]
      nlinarith
    · rw [S.inter_smul_add_smul', hED']
      have : s * s * q ≤ δ * δ * q := mul_le_mul_of_nonneg_right hss hq
      nlinarith
  have hsum : divClass A.I ((1 : ℝ) • E + δ • D') + divClass A.I ((1 : ℝ) • E + (-δ) • D') =
      (2 : ℝ) • divClass A.I E := by
    simp only [map_add, map_smul]
    module
  obtain ⟨t, -, ht⟩ := hext _ _ (hmem δ (by rw [abs_of_pos hδ])) (hmem (-δ) (by
    rw [abs_neg, abs_of_pos hδ])) (by rw [hsum]; exact ⟨2, by norm_num, rfl⟩)
  have hval := congrFun ht (S.rc E)
  rw [Pi.smul_apply, divClass_apply, divClass_apply, S.rc_coe, S.inter_smul_add_smul_right,
    hED', smul_eq_mul] at hval
  have ht1 : t = 1 := by
    have : (t - 1) * inter A.I E E = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hEE.ne')
  rw [ht1] at ht
  simp only [map_add, map_smul, one_smul, add_eq_left, smul_eq_zero] at ht
  have hD'0 : divClass A.I D' = 0 := ht.resolve_left hδ.ne'
  refine ⟨c, ?_⟩
  simp only [D', map_add, map_smul, one_smul] at hD'0
  rw [add_eq_zero_iff_eq_neg, neg_smul, neg_neg] at hD'0
  exact hD'0

/-- If a curve `C₀` with `C₀² > 0` spans an extremal ray of `NE(X)`, then the class of each curve is a positive multiple of the class of `C₀`. -/
theorem curveClass_eq_smul_of_isExtremal {C₀ : Curve A.X}
    (hC₀ : 0 < A.I.dot (S.toDiv C₀) C₀)
    (hext : ∀ a b, a ∈ A.I.coneOfCurves → b ∈ A.I.coneOfCurves →
      a + b ∈ ray (A.I.curveClass C₀) → a ∈ ray (A.I.curveClass C₀))
    (C : Curve A.X) : ∃ c : ℝ, 0 < c ∧ A.I.curveClass C = c • A.I.curveClass C₀ := by
  rw [← S.divClass_toDiv] at hext
  obtain ⟨c, hc⟩ := S.exists_eq_smul_of_isExtremal (E := S.toDiv C₀)
    (by rw [S.inter_toDiv]; exact S.dot_pos C₀) (by rw [S.inter_toDiv]; exact hC₀) hext
    (Submodule.subset_span ⟨C, rfl⟩)
  rw [S.divClass_toDiv] at hc
  refine ⟨c, ?_, hc⟩
  have h := congrFun hc (S.rc H.toReal)
  rw [Pi.smul_apply, S.curveClass_rc, S.curveClass_rc, smul_eq_mul] at h
  have h1 := S.dot_pos C
  have h2 := S.dot_pos C₀
  rw [h] at h1
  exact pos_of_mul_pos_left h1 h2.le

end ConeSurface

end Surface

end MinimalModel
