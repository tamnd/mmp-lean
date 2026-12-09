/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.Cone.Hodge

/-!
# The cone of curves of a smooth projective surface

This file is step R3 of the plan `docs/reductions/S11-surface-cone.md`. It bundles the numerical
facts that the proof of the cone theorem uses into `MinimalModel.Surface.ConeSurface`, proved
from the named hypotheses H1, H2, H3, H5 and H6, and proves the first facts about the cone of
curves `NE(X)`.

* The class of an effective `ℝ`-divisor lies in `NE(X)`.
* Riemann-Roch puts the positive cone into `NE(X)`: an `ℝ`-divisor `D` with `D² > 0` and
  `H · D > 0` has its class in `NE(X)` (`ConeSurface.divClass_mem_of_inter_self_pos`).
* A nef `ℝ`-divisor has a nonnegative square (`ConeSurface.inter_self_nonneg_of_isNef`).
* The decomposition lemma: a class `z` of `NE(X)` with `z · C < 0` for a curve `C` is
  `b [C] + z'` with `b > 0` and `z'` in `NE(X)` with `z' · C ≥ 0`
  (`ConeSurface.exists_eq_smul_curveClass_add`). The cone `NE(X)` is a closure in a space of
  functions that is not first countable, so the proof does not use sequences: the classes of
  bounded `H`-degree in the cone of the curves lie in the closed set `[0, B] [C] + NE'`, where
  `NE'` is the closed cone of the curves other than `C`.
-/

universe u

open AlgebraicGeometry Order Filter Topology

open scoped Pointwise

namespace MinimalModel

namespace Surface

variable {k : Type u} [Field k]

/-- An ample Cartier divisor is ample as an `ℝ`-divisor. -/
theorem isAmple_toReal_of_isRelAmple {X : NormalVariety k} {H : Divisor ℤ X}
    (hH : IsRelAmple H X.str) : IsAmple H.toReal := by
  refine ⟨1, fun _ => 1, fun _ => H, one_pos, fun _ => one_pos, fun _ => hH, ?_⟩
  show H.toReal - ∑ _i : Fin 1, (1 : ℝ) • H.toReal ∈ _
  rw [Fin.sum_univ_one, one_smul, sub_self]
  exact Submodule.zero_mem _

/-! ## The bundled facts -/

/-- The facts about a smooth projective surface `X` with an integral divisor `H` that the proof of the cone theorem uses, besides those of `MinimalModel.Surface.HodgeSurface`:

* the boundary is zero, so `K + Δ` is the canonical divisor `K`;
* `H` is ample, positive on each curve, and `H² > 0` when `X` has a curve;
* an ample `ℝ`-divisor is positive on `NE(X) \ 0` (Kleiman's criterion);
* the adjunction bound `C² + K · C ≥ -2`, and `C · C' ≥ 0` for distinct curves;
* a divisor with a section is numerically equivalent to an effective divisor;
* `h⁰(D) = 0` when a nef divisor meets `D` negatively;
* the inequality of Riemann-Roch. -/
structure ConeSurface (A : PairModel k) (H : Divisor ℤ A.X) : Prop extends HodgeSurface A where
  canonical : A.P.KΔ = A.P.K.K.toReal
  dot_pos : ∀ C, 0 < A.I.dot H.toReal C
  inter_self_pos : Nonempty (Curve A.X) → 0 < inter A.I H.toReal H.toReal
  ample : IsAmple H.toReal
  pos_of_isAmple : ∀ (D : Divisor ℝ A.X) (hD : IsRCartier D), IsAmple D →
    ∀ z ∈ A.I.coneOfCurves, z ≠ 0 → 0 < z ⟨D, hD⟩
  adjunction : ∀ (E : PrimeDivisor A.X) (hE : height E.1 = 1),
    -2 ≤ A.I.dot (Divisor.toReal (Finsupp.single E 1)) ⟨E.1, hE⟩ + A.I.dot A.P.KΔ ⟨E.1, hE⟩
  dot_single_nonneg : ∀ (P : PrimeDivisor A.X) (C : Curve A.X), P.1 ≠ C.1 →
    0 ≤ A.I.dot (Finsupp.single P 1) C
  sections : ∀ D : Divisor ℤ A.X, 0 < h0 D →
    ∃ E : Divisor ℤ A.X, 0 ≤ E ∧ ∀ C, A.I.dot E.toReal C = A.I.dot D.toReal C
  vanish : ∀ (L : Divisor ℝ A.X) (D : Divisor ℤ A.X), IsNef A.I L →
    inter A.I L D.toReal < 0 → h0 D = 0
  riemannRoch : ∃ χ : ℤ, ∀ D : Divisor ℤ A.X,
    (χ : ℝ) + inter A.I D.toReal (D - A.P.K.K).toReal / 2 ≤ (h0 D : ℝ) + h0 (A.P.K.K - D)

/-- A smooth projective surface with an ample divisor `H` satisfies `MinimalModel.Surface.ConeSurface`, from the named hypotheses H1, H2, H3, H5 and H6. -/
theorem ConeSurface.of_hyp [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k) (h5 : KleimanCriterion k)
    (h6 : IntersectionNumberBasics k) {A : PairModel k} (hA : A.IsSmoothSurface)
    {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str) : ConeSurface A H := by
  have hS := hA.1
  have hd := hA.2.1
  have hX := A.projective
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hS
  have hsymm := (h3 A hA).1
  obtain ⟨χ, hRR, -⟩ := h2 A hA
  refine
    { toHodgeSurface := HodgeSurface.of_hyp h1 h2 h3 h6 hA
      canonical := by rw [Pair.KΔ, hA.2.2, add_zero]
      dot_pos := fun C => hH.dot_pos h6 hX hS hd hcart A.I C
      inter_self_pos := fun ⟨C⟩ => inter_self_pos_of_isRelAmple A.I h6 hX hS hd hcart hsymm hH C
      ample := isAmple_toReal_of_isRelAmple hH
      pos_of_isAmple := fun D hD hamp => (h5 A.X hX A.I D hD).mp hamp
      adjunction := fun E hE => ((h3 A hA).2 E hE).1
      dot_single_nonneg := fun P C hne => ?_
      sections := fun D hD => ?_
      vanish := fun L D hL hLD =>
        h0_eq_zero_of_inter_neg A.I h6 hX hS hd (fun _ => hcart _) hsymm hL hLD
      riemannRoch := ⟨χ, hRR⟩ }
  · have h := A.I.dot_single_nonneg h6 hX hS hd (hcart (Finsupp.single P 1)) hne
    rwa [Divisor.toReal, Finsupp.mapRange_single, Int.cast_one] at h
  · obtain ⟨E, hE, hprin⟩ := exists_nonneg_isPrincipal_sub_of_h0_pos hD
    exact ⟨E, hE, fun C => A.I.dot_eq_of_isPrincipal_sub h6 hX hS hd (hcart D) hprin C⟩

namespace ConeSurface

variable {A : PairModel k} {H : Divisor ℤ A.X} (S : ConeSurface A H)
include S

/-! ## Basic facts on the cone -/

set_option linter.unusedSectionVars false in
/-- The cone of curves is closed. -/
theorem isClosed_coneOfCurves : IsClosed (A.I.coneOfCurves : Set (CurveSpace A.X)) :=
  isClosed_closure

set_option linter.unusedSectionVars false in
/-- The class of a curve lies in the cone of curves. -/
theorem curveClass_mem (C : Curve A.X) : A.I.curveClass C ∈ A.I.coneOfCurves :=
  subset_closure (Submodule.subset_span ⟨C, rfl⟩)

set_option linter.unusedSectionVars false in
/-- The cone of the curves lies in the cone of curves. -/
theorem mem_of_mem_span {z : CurveSpace A.X}
    (hz : z ∈ Submodule.span (Nonneg ℝ) (Set.range A.I.curveClass)) : z ∈ A.I.coneOfCurves :=
  subset_closure hz

/-- The value of a class of `NE(X)` on a nef `ℝ`-divisor is nonnegative. -/
theorem apply_nonneg_of_isNef {D : Divisor ℝ A.X} (hD : IsNef A.I D) {z : CurveSpace A.X}
    (hz : z ∈ A.I.coneOfCurves) : 0 ≤ z (S.rc D) :=
  A.I.nonneg_of_mem_coneOfCurves (D := S.rc D) hD hz

/-- The divisor `H` is nef. -/
theorem isNef_H : IsNef A.I H.toReal := fun C => (S.dot_pos C).le

/-- The divisor `H` is positive on each nonzero class of `NE(X)`, by Kleiman's criterion. -/
theorem apply_H_pos {z : CurveSpace A.X} (hz : z ∈ A.I.coneOfCurves) (h0 : z ≠ 0) :
    0 < z (S.rc H.toReal) :=
  S.pos_of_isAmple _ _ S.ample z hz h0

/-- The class of a curve is not zero. -/
theorem curveClass_ne_zero (C : Curve A.X) : A.I.curveClass C ≠ 0 := by
  intro h
  have := S.dot_pos C
  rw [← S.curveClass_rc, h, Pi.zero_apply] at this
  exact lt_irrefl _ this

/-- The value of the class of `E` on the divisor of a curve `C` is `E · C`. -/
theorem divClass_toDiv_apply (E : Divisor ℝ A.X) (C : Curve A.X) :
    divClass A.I E (S.rc (S.toDiv C)) = A.I.dot E C := by
  rw [divClass_apply, S.rc_coe, S.symm, S.inter_toDiv]

/-- The point of the prime divisor of a curve is the point of the curve. -/
theorem prime_coe (C : Curve A.X) : (S.prime C).1 = C.1 :=
  rfl

/-- Two distinct curves meet nonnegatively. -/
theorem dot_toDiv_nonneg {C C' : Curve A.X} (hne : C' ≠ C) : 0 ≤ A.I.dot (S.toDiv C) C' :=
  S.dot_single_nonneg (S.prime C) C' fun h => hne (Subtype.ext (h.symm.trans (S.prime_coe C)))

/-- The class of an effective `ℝ`-divisor lies in the cone of curves. -/
theorem divClass_mem_of_nonneg {E : Divisor ℝ A.X} (hE : 0 ≤ E) :
    divClass A.I E ∈ A.I.coneOfCurves := by
  refine S.mem_of_mem_span ?_
  rw [← Finsupp.sum_single E]
  rw [Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun P _ => ?_
  have hP : divClass A.I (Finsupp.single P (E P)) =
      (⟨E P, hE P⟩ : Nonneg ℝ) • A.I.curveClass (S.curve P) := by
    have hs : Finsupp.single P (E P) = E P • Finsupp.single P (1 : ℝ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, divClass_single_one A.I (S.height_eq P)]
    rfl
  rw [hP]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- Two `ℝ`-divisors that meet each curve in the same number have the same class. -/
theorem divClass_eq_of_forall_dot_eq {E E' : Divisor ℝ A.X} (h : ∀ C, A.I.dot E C = A.I.dot E' C) :
    divClass A.I E = divClass A.I E' := by
  rw [← sub_eq_zero, ← map_sub, S.divClass_eq_zero_iff]
  intro C
  rw [S.dot_sub, h C, sub_self]

/-! ## The positive cone -/

/-- Let `M` be an integral divisor with `M² > 0` and `H · M > 0`. Then a multiple `n M` with `n > 0` has a section: for a large `n`, `H · (K - n M) < 0`, so `h⁰(K - n M) = 0`, and Riemann-Roch gives `h⁰(n M) ≥ χ + ½ n M · (n M - K) > 0`. -/
theorem exists_h0_nsmul_pos {M : Divisor ℤ A.X} (hHM : 0 < inter A.I H.toReal M.toReal)
    (hMM : 0 < inter A.I M.toReal M.toReal) : ∃ n : ℕ, 0 < n ∧ 0 < h0 ((n : ℤ) • M) := by
  obtain ⟨χ, hRR⟩ := S.riemannRoch
  obtain ⟨j₀, hj₀⟩ := exists_nat_gt
    (inter A.I H.toReal A.P.K.K.toReal / inter A.I H.toReal M.toReal)
  obtain ⟨j, hj, hQj⟩ := exists_nat_quadratic_pos (half_pos hMM)
    (-inter A.I M.toReal A.P.K.K.toReal / 2) χ (max 1 j₀)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (le_max_left _ _).trans hj
  have hjj₀ : (j₀ : ℝ) ≤ j := by exact_mod_cast (le_max_right _ _).trans hj
  refine ⟨j, by exact_mod_cast (show (0 : ℝ) < j by linarith), ?_⟩
  have hKj : h0 (A.P.K.K - (j : ℤ) • M) = 0 := by
    refine S.vanish H.toReal _ S.isNef_H ?_
    rw [Divisor.toReal_sub, Divisor.toReal_zsmul, inter_sub_right, inter_smul_right,
      Int.cast_natCast]
    rw [div_lt_iff₀ hHM] at hj₀
    have := mul_le_mul_of_nonneg_right hjj₀ hHM.le
    linarith
  have h := hRR ((j : ℤ) • M)
  have hexp : inter A.I ((j : ℤ) • M).toReal ((j : ℤ) • M - A.P.K.K).toReal =
      j ^ 2 * inter A.I M.toReal M.toReal - j * inter A.I M.toReal A.P.K.K.toReal := by
    simp only [Divisor.toReal_sub, Divisor.toReal_zsmul, Int.cast_natCast, inter_sub_right,
      inter_smul_right, S.inter_smul_left']
    ring
  rw [hexp, hKj, Nat.cast_zero, add_zero] at h
  have h' : (0 : ℝ) < h0 ((j : ℤ) • M) := by linarith
  exact_mod_cast h'

/-- An integral divisor `M` with `M² > 0` and `H · M > 0` has its class in `NE(X)`: a multiple of `M` is numerically equivalent to an effective divisor. -/
theorem divClass_mem_of_int {M : Divisor ℤ A.X} (hHM : 0 < inter A.I H.toReal M.toReal)
    (hMM : 0 < inter A.I M.toReal M.toReal) : divClass A.I M.toReal ∈ A.I.coneOfCurves := by
  obtain ⟨n, hn, hn0⟩ := S.exists_h0_nsmul_pos hHM hMM
  obtain ⟨E, hE, hEC⟩ := S.sections _ hn0
  have hcl : divClass A.I E.toReal = (n : ℝ) • divClass A.I M.toReal := by
    rw [S.divClass_eq_of_forall_dot_eq hEC, Divisor.toReal_zsmul, Int.cast_natCast, map_smul]
  have hmem := S.divClass_mem_of_nonneg (Divisor.toReal_nonneg hE)
  rw [hcl] at hmem
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := A.I.coneOfCurves.smul_mem (inv_nonneg.mpr hn'.le) hmem
  rwa [smul_smul, inv_mul_cancel₀ hn'.ne', one_smul] at this

/-- Riemann-Roch puts the positive cone into the cone of curves: an `ℝ`-divisor `D` with `D² > 0` and `H · D > 0` has its class in `NE(X)`. The approximations `Dₙ = ⌊(n + 1) D⌋ / (n + 1)` have the same property for a large `n`, their classes lie in `NE(X)` by `ConeSurface.divClass_mem_of_int`, and they tend to the class of `D`. -/
theorem divClass_mem_of_inter_self_pos {D : Divisor ℝ A.X} (hHD : 0 < inter A.I H.toReal D)
    (hDD : 0 < inter A.I D D) : divClass A.I D ∈ A.I.coneOfCurves := by
  refine S.isClosed_coneOfCurves.mem_of_tendsto (tendsto_divClass_approx A.I D) ?_
  filter_upwards [(tendsto_order.1 (S.tendsto_inter_approx_approx D)).1 _ hDD,
    (tendsto_order.1 (tendsto_inter_approx A.I D H.toReal)).1 _ hHD] with n h1 h2
  have hc : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  set c := ((n : ℝ) + 1)⁻¹
  set F := floorDiv D n
  have happrox : approx D n = c • F.toReal := rfl
  rw [happrox, inter_smul_right] at h2
  rw [happrox, inter_smul_right, S.inter_smul_left'] at h1
  have hF := S.divClass_mem_of_int (pos_of_mul_pos_right h2 hc.le)
    (pos_of_mul_pos_right (pos_of_mul_pos_right h1 hc.le) hc.le)
  rw [happrox, map_smul]
  exact A.I.coneOfCurves.smul_mem hc.le hF

/-- A nef `ℝ`-divisor `D` has `D² ≥ 0`. Otherwise `M = D + t H` has `D · M < 0`, `M² > 0` and `H · M > 0` for a suitable `t > 0`, so the class of `M` lies in `NE(X)`, where `D` is nonnegative. -/
theorem inter_self_nonneg_of_isNef {D : Divisor ℝ A.X} (hD : IsNef A.I D) :
    0 ≤ inter A.I D D := by
  refine not_lt.mp fun hneg => ?_
  have hD0 : D ≠ 0 := by
    rintro rfl
    rw [inter_zero_left] at hneg
    exact lt_irrefl _ hneg
  obtain ⟨P, -⟩ := Finsupp.support_nonempty_iff.mpr hD0
  have hh := S.inter_self_pos ⟨S.curve P⟩
  have ha : 0 ≤ inter A.I D H.toReal :=
    S.apply_nonneg_of_isNef hD (S.divClass_mem_of_inter_self_pos hh hh)
  have key : ∀ t : ℝ, 0 < t → inter A.I D D + t * inter A.I D H.toReal < 0 →
      0 < inter A.I D D + 2 * t * inter A.I D H.toReal + t ^ 2 * inter A.I H.toReal H.toReal →
      False := by
    intro t ht h1 h2
    have hHM : 0 < inter A.I H.toReal ((1 : ℝ) • D + t • H.toReal) := by
      rw [S.inter_smul_add_smul_right, S.symm H.toReal D]
      nlinarith [mul_pos ht hh]
    have hMM : 0 < inter A.I ((1 : ℝ) • D + t • H.toReal) ((1 : ℝ) • D + t • H.toReal) := by
      rw [S.inter_smul_add_smul']
      nlinarith
    have h3 := S.apply_nonneg_of_isNef hD (S.divClass_mem_of_inter_self_pos hHM hMM)
    rw [divClass_apply, S.rc_coe, S.inter_smul_add_smul_right] at h3
    linarith
  rcases ha.eq_or_lt with ha0 | hapos
  · have hdh : inter A.I D D / inter A.I H.toReal H.toReal < 0 := div_neg_of_neg_of_pos hneg hh
    set t := 1 - inter A.I D D / inter A.I H.toReal H.toReal with ht
    have hth : t * inter A.I H.toReal H.toReal = inter A.I H.toReal H.toReal - inter A.I D D := by
      rw [ht, sub_mul, one_mul, div_mul_cancel₀ _ hh.ne']
    have ht1 : 1 ≤ t := by linarith
    refine key t (by linarith) (by rw [← ha0]; linarith) ?_
    rw [← ha0]
    have hnn : 0 ≤ t * inter A.I H.toReal H.toReal := by
      rw [hth]
      linarith
    nlinarith [mul_le_mul_of_nonneg_right ht1 hnn]
  · have ht : 0 < -inter A.I D D / (2 * inter A.I D H.toReal) :=
      div_pos (neg_pos.mpr hneg) (by positivity)
    have hta : -inter A.I D D / (2 * inter A.I D H.toReal) * inter A.I D H.toReal =
        -inter A.I D D / 2 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hapos.ne']
    refine key _ ht (by linarith) ?_
    nlinarith [mul_pos (pow_pos ht 2) hh]

/-! ## The decomposition lemma -/

set_option linter.unusedSectionVars false in
/-- The cone of the curves other than `C` lies in the cone of the curves. -/
theorem closure_span_subset {s : Set (CurveSpace A.X)} (hs : s ⊆ Set.range A.I.curveClass) :
    closure (Submodule.span (Nonneg ℝ) s : Set (CurveSpace A.X)) ⊆ A.I.coneOfCurves :=
  fun _ hy => PointedCone.mem_closure.mpr (closure_mono (fun _ hx => Submodule.span_mono hs hx) hy)

/-- The decomposition lemma. Let `z` be a class of `NE(X)` and `C` a curve with `z · C < 0`. Then `z = b [C] + z'` with `b > 0` and `z'` in `NE(X)` with `z' · C ≥ 0`. The classes of the cone of the curves are `b [C] + y'`, with `b ≥ 0` and `y'` in the cone `K'` of the curves other than `C`, which meet `C` nonnegatively. Those of `H`-degree less than `H · z + 1` lie in the closed set `[0, B] [C] + closure K'`, a compact set plus a closed set, and `z` lies in the closure of these classes. -/
theorem exists_eq_smul_curveClass_add {z : CurveSpace A.X} (hz : z ∈ A.I.coneOfCurves)
    {C : Curve A.X} (hC : z (S.rc (S.toDiv C)) < 0) :
    ∃ b : ℝ, 0 < b ∧ ∃ z' ∈ A.I.coneOfCurves, 0 ≤ z' (S.rc (S.toDiv C)) ∧
      z = b • A.I.curveClass C + z' := by
  set g := A.I.curveClass C with hg
  set K' := Submodule.span (Nonneg ℝ) (A.I.curveClass '' {C' | C' ≠ C}) with hK'
  have hK'span : K' ≤ Submodule.span (Nonneg ℝ) (Set.range A.I.curveClass) :=
    Submodule.span_mono (Set.image_subset_range _ _)
  have hK'c : ∀ y ∈ closure (K' : Set (CurveSpace A.X)), 0 ≤ y (S.rc (S.toDiv C)) := by
    refine fun y hy => closure_minimal (fun y hy => ?_)
      (isClosed_le continuous_const (continuous_apply _)) hy
    change 0 ≤ y (S.rc (S.toDiv C))
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨C', hC', rfl⟩ := hx
      rw [S.curveClass_rc]
      exact S.dot_toDiv_nonneg hC'
    | zero => exact le_refl (0 : ℝ)
    | add x y _ _ hx hy => exact add_nonneg hx hy
    | smul a x _ hx => exact mul_nonneg a.2 hx
  have hℓK' : ∀ y ∈ K', 0 ≤ y (S.rc H.toReal) := fun y hy =>
    S.apply_nonneg_of_isNef S.isNef_H (S.mem_of_mem_span (hK'span hy))
  have hsplit : ∀ y ∈ Submodule.span (Nonneg ℝ) (Set.range A.I.curveClass),
      ∃ b : ℝ, 0 ≤ b ∧ ∃ y' ∈ K', y = b • g + y' := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨C', rfl⟩ := hx
      by_cases h : C' = C
      · rw [h]
        exact ⟨1, zero_le_one, 0, K'.zero_mem, by rw [one_smul, add_zero]⟩
      · exact ⟨0, le_refl 0, _, Submodule.subset_span ⟨C', h, rfl⟩, by rw [zero_smul, zero_add]⟩
    | zero => exact ⟨0, le_refl 0, 0, K'.zero_mem, by rw [zero_smul, add_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨b, hb, x', hx', rfl⟩ := hx
      obtain ⟨b', hb', y', hy', rfl⟩ := hy
      exact ⟨b + b', add_nonneg hb hb', x' + y', K'.add_mem hx' hy', by rw [add_smul]; abel⟩
    | smul a x _ hx =>
      obtain ⟨b, hb, x', hx', rfl⟩ := hx
      exact ⟨a * b, mul_nonneg a.2 hb, a • x', K'.smul_mem a hx', by
        rw [smul_add, mul_smul]
        rfl⟩
  have hgℓ : 0 < g (S.rc H.toReal) := S.dot_pos C
  set B := (z (S.rc H.toReal) + 1) / g (S.rc H.toReal)
  set T : Set (CurveSpace A.X) := (fun b : ℝ => b • g) '' Set.Icc 0 B
  have hT : IsCompact T := isCompact_Icc.image (by fun_prop)
  have hW : IsClosed (T + closure (K' : Set (CurveSpace A.X))) :=
    isClosed_closure.add_left_of_isCompact hT
  have hU : IsOpen {y : CurveSpace A.X | y (S.rc H.toReal) < z (S.rc H.toReal) + 1} :=
    isOpen_lt (continuous_apply _) continuous_const
  have hsub : {y : CurveSpace A.X | y (S.rc H.toReal) < z (S.rc H.toReal) + 1} ∩
      (Submodule.span (Nonneg ℝ) (Set.range A.I.curveClass) : Set (CurveSpace A.X)) ⊆
      T + closure (K' : Set (CurveSpace A.X)) := by
    rintro y ⟨hyU, hy⟩
    obtain ⟨b, hb, y', hy', rfl⟩ := hsplit y hy
    have hℓy : (b • g + y') (S.rc H.toReal) = b * g (S.rc H.toReal) + y' (S.rc H.toReal) := rfl
    refine Set.mem_add.mpr ⟨b • g, ⟨b, ⟨hb, ?_⟩, rfl⟩, y', subset_closure hy', rfl⟩
    rw [le_div_iff₀ hgℓ]
    have := hℓK' y' hy'
    have hyU' : (b • g + y') (S.rc H.toReal) < z (S.rc H.toReal) + 1 := hyU
    rw [hℓy] at hyU'
    linarith
  have hzW : z ∈ T + closure (K' : Set (CurveSpace A.X)) :=
    closure_minimal hsub hW (hU.inter_closure ⟨show z (S.rc H.toReal) < z (S.rc H.toReal) + 1
      by linarith, hz⟩)
  obtain ⟨_, ⟨b, ⟨hb0, -⟩, rfl⟩, z', hz', hzz⟩ := Set.mem_add.mp hzW
  have hcz' := hK'c z' hz'
  have hcz : z (S.rc (S.toDiv C)) = b * g (S.rc (S.toDiv C)) + z' (S.rc (S.toDiv C)) := by
    rw [← hzz]
    rfl
  refine ⟨b, ?_, z', S.closure_span_subset (Set.image_subset_range _ _) hz', hcz', hzz.symm⟩
  rcases hb0.eq_or_lt with hb | hb
  · rw [← hb, zero_mul, zero_add] at hcz
    linarith
  · exact hb

/-- A class `z` of `NE(X)` with `z · C < 0` for a curve `C` forces `C² < 0`. -/
theorem dot_toDiv_self_neg {z : CurveSpace A.X} (hz : z ∈ A.I.coneOfCurves) {C : Curve A.X}
    (hC : z (S.rc (S.toDiv C)) < 0) : A.I.dot (S.toDiv C) C < 0 := by
  obtain ⟨b, hb, z', -, hz', rfl⟩ := S.exists_eq_smul_curveClass_add hz hC
  have h : b * A.I.dot (S.toDiv C) C + z' (S.rc (S.toDiv C)) < 0 := hC
  refine lt_of_not_ge fun hn => ?_
  nlinarith [mul_nonneg hb.le hn]

end ConeSurface

end Surface

end MinimalModel
