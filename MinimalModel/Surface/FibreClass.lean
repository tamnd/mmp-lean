/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.NefCases
import MinimalModel.Surface.RelativelyMinimal

/-!
# The class of a fibre of a conic bundle

Let `X` be a smooth projective surface over an algebraically closed field `k`, with canonical divisor `K` and an ample divisor `H`. In the conic bundle case of the nef threshold (`MinimalModel.Surface.nefThreshold_cases`), the divisor `L = v H + u K` is nef with `L² = 0` and `H · L > 0`. This file shows that the curves `C` with `L · C = 0` all have proportional classes, when `X` has no `(-1)`-curve. So a contraction that only contracts such curves is extremal.

* The strict Hodge index theorem: if `H · D = 0` and `D² = 0`, then `D · E = 0` for each divisor `E` (`MinimalModel.Surface.inter_eq_zero_of_inter_self_eq_zero`). For a prime divisor `P` let `G = (H²) P - (H · P) H`. Then `H · (n D + G) = 0`, so `2 n D · G + G² ≤ 0` for each integer `n` by the Hodge index theorem. So `D · G = H² (D · P) = 0`.
* Let `M² = 0` and `H · M > 0`, and let `C` be a divisor with `M · C = 0`. Then `C² ≤ 0`, and if `C² = 0`, then `C` is numerically `(H · C / H · M) M` (`MinimalModel.Surface.inter_self_nonpos_of_isotropic`). Apply the Hodge index theorem to `(H · M) C - (H · C) M`.
* If moreover `K · C < 0` for each curve `C` with `M · C = 0`, and `X` has no `(-1)`-curve, then each such curve has `C² = 0`: by adjunction (H3) `C² + K · C ≥ -2`, so `C² < 0` would give a `(-1)`-curve. So the classes of these curves are positive multiples of each other (`MinimalModel.PairModel.exists_curveClass_eq_smul_of_isotropic`), and a contraction that only contracts such curves, and contracts at least one, is extremal (`MinimalModel.PairModel.isExtremalContraction_of_isotropic`).
* For `L = v H + u K` with `u, v > 0`, a curve with `L · C = 0` has `K · C < 0`, since `H · C > 0` (`MinimalModel.Surface.dot_KΔ_neg_of_dot_eq_zero`).

This is step E4, part 1, of milestone S5.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

namespace MinimalModel

variable {k : Type u} [Field k]

namespace Surface

/-- If `2 n a + b ≤ 0` for each integer `n`, then `a = 0`. -/
theorem eq_zero_of_forall_int_mul_add_nonpos {a b : ℝ} (h : ∀ n : ℤ, 2 * n * a + b ≤ 0) :
    a = 0 := by
  by_contra ha
  have h2a : 0 < 2 * |a| := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (|b| / (2 * |a|))
  have hlt : |b| < n * (2 * |a|) := (div_lt_iff₀ h2a).mp hn
  have hb1 := neg_abs_le b
  rcases lt_or_gt_of_ne ha with ha' | ha'
  · have h' := h (-(n : ℤ))
    rw [abs_of_neg ha'] at hlt
    push_cast at h'
    nlinarith
  · have h' := h (n : ℤ)
    rw [abs_of_pos ha'] at hlt
    push_cast at h'
    nlinarith

/-- The strict Hodge index theorem. Let `H` be an ample divisor on a smooth projective surface, and let `D` be a divisor with `H · D = 0` and `D² = 0`. Then `D · E = 0` for each `ℝ`-divisor `E`. For a prime divisor `P`, the divisor `G = (H²) P - (H · P) H` has `H · G = 0`, so the Hodge index theorem for `n D + G` gives `2 n D · G + G² ≤ 0` for each integer `n`. So `D · G = 0`, and `D · G = H² (D · P)` with `H² > 0`. From the named hypotheses H1, H2, H3 and H6. -/
theorem inter_eq_zero_of_inter_self_eq_zero [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k) (h6 : IntersectionNumberBasics k)
    (A : PairModel k) (hA : A.IsSmoothSurface) {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str)
    {D : Divisor ℤ A.X} (hHD : inter A.I H.toReal D.toReal = 0)
    (hDD : inter A.I D.toReal D.toReal = 0) (E : Divisor ℝ A.X) :
    inter A.I D.toReal E = 0 := by
  have hd := hA.2.1
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hA.1
  have hsingle : ∀ P : PrimeDivisor A.X, IsCartier (Finsupp.single P (1 : ℤ)) := fun P => hcart _
  have hsymm := (h3 A hA).1
  have hcomm : ∀ D E : Divisor ℝ A.X, inter A.I D E = inter A.I E D :=
    inter_comm_of_single A.I hsingle hsymm
  have key : ∀ P : PrimeDivisor A.X,
      inter A.I D.toReal (Finsupp.single P (1 : ℤ) : Divisor ℤ A.X).toReal = 0 := by
    intro P
    have hHH := inter_self_pos_of_isRelAmple A.I h6 A.projective hA.1 hd hcart hsymm hH
      (A.X.primeDivisorEquivCurve hd P)
    obtain ⟨h, hh⟩ := exists_inter_eq_intCast A.I (hcart H) H
    obtain ⟨e, he⟩ := exists_inter_eq_intCast A.I (hcart H) (Finsupp.single P 1)
    have hGr : (h • Finsupp.single P 1 - e • H : Divisor ℤ A.X).toReal =
        (h : ℝ) • (Finsupp.single P (1 : ℤ) : Divisor ℤ A.X).toReal - (e : ℝ) • H.toReal := by
      rw [Divisor.toReal_sub, Divisor.toReal_zsmul, Divisor.toReal_zsmul]
    have hHG : inter A.I H.toReal (h • Finsupp.single P 1 - e • H : Divisor ℤ A.X).toReal = 0 := by
      rw [hGr, inter_sub_right, inter_smul_right, inter_smul_right, hh, he]
      ring
    have hDG : inter A.I D.toReal (h • Finsupp.single P 1 - e • H : Divisor ℤ A.X).toReal =
        h * inter A.I D.toReal (Finsupp.single P (1 : ℤ) : Divisor ℤ A.X).toReal := by
      rw [hGr, inter_sub_right, inter_smul_right, inter_smul_right, hcomm D.toReal H.toReal, hHD]
      ring
    have hn : ∀ n : ℤ, 2 * n * inter A.I D.toReal
        (h • Finsupp.single P 1 - e • H : Divisor ℤ A.X).toReal +
          inter A.I (h • Finsupp.single P 1 - e • H : Divisor ℤ A.X).toReal
            (h • Finsupp.single P 1 - e • H : Divisor ℤ A.X).toReal ≤ 0 := by
      intro n
      have hp := hodge_index_pair h1 h2 h3 h6 A hA hH (F := D)
        (G := h • Finsupp.single P 1 - e • H) n 1 (by rw [hHD, hHG]; ring)
      rw [hDD] at hp
      push_cast at hp
      linarith
    have h0 := eq_zero_of_forall_int_mul_add_nonpos hn
    rw [hDG, hh] at h0
    rw [hh] at hHH
    exact (mul_eq_zero.mp h0).resolve_left hHH.ne'
  induction E using Finsupp.induction_linear with
  | zero => exact inter_zero_right A.I _
  | add E E' hE hE' => rw [inter_add_right, hE, hE', add_zero]
  | single P r =>
    have hP := key P
    rw [Divisor.toReal_single, Int.cast_one, inter_single_right, one_mul] at hP
    rw [inter_single_right, hP, mul_zero]

/-- Let `H` be an ample divisor on a smooth projective surface, and let `M` be a divisor with `M² = 0` and `H · M > 0`. Let `C` be a divisor with `M · C = 0`. Then `C² ≤ 0`, and if `C² = 0`, then `C` is numerically `(H · C / H · M) M`: `(E · C) (H · M) = (H · C) (E · M)` for each `ℝ`-divisor `E`. The divisor `D = (H · M) C - (H · C) M` has `H · D = 0` and `D² = (H · M)² C²`. So the Hodge index theorem gives `C² ≤ 0`, and its strict form gives `D ≡ 0` when `C² = 0`. From the named hypotheses H1, H2, H3 and H6. -/
theorem inter_self_nonpos_of_isotropic [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k) (h6 : IntersectionNumberBasics k)
    (A : PairModel k) (hA : A.IsSmoothSurface) {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str)
    {M C : Divisor ℤ A.X} (hMM : inter A.I M.toReal M.toReal = 0)
    (hHM : 0 < inter A.I H.toReal M.toReal) (hMC : inter A.I M.toReal C.toReal = 0) :
    inter A.I C.toReal C.toReal ≤ 0 ∧
      (inter A.I C.toReal C.toReal = 0 → ∀ E : Divisor ℝ A.X,
        inter A.I E C.toReal * inter A.I H.toReal M.toReal =
          inter A.I H.toReal C.toReal * inter A.I E M.toReal) := by
  have hd := hA.2.1
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hA.1
  have hsingle : ∀ P : PrimeDivisor A.X, IsCartier (Finsupp.single P (1 : ℤ)) := fun P => hcart _
  have hR := isRCartier_of_forall_isCartier_single hsingle
  have hcomm : ∀ D E : Divisor ℝ A.X, inter A.I D E = inter A.I E D :=
    inter_comm_of_single A.I hsingle (h3 A hA).1
  obtain ⟨m, hm⟩ := exists_inter_eq_intCast A.I (hcart H) M
  obtain ⟨c, hc⟩ := exists_inter_eq_intCast A.I (hcart H) C
  have hm0 : (0 : ℝ) < m := hm ▸ hHM
  have hCM : inter A.I C.toReal M.toReal = 0 := by rw [hcomm]; exact hMC
  have hDr : (m • C + (-c) • M : Divisor ℤ A.X).toReal =
      (m : ℝ) • C.toReal + ((-c : ℤ) : ℝ) • M.toReal := by
    rw [Divisor.toReal_add, Divisor.toReal_zsmul, Divisor.toReal_zsmul]
  have hHD : inter A.I H.toReal (m • C + (-c) • M : Divisor ℤ A.X).toReal = 0 := by
    rw [hDr, inter_add_right, inter_smul_right, inter_smul_right, hm, hc]
    push_cast
    ring
  have hDD : inter A.I (m • C + (-c) • M : Divisor ℤ A.X).toReal
      (m • C + (-c) • M : Divisor ℤ A.X).toReal =
        (m : ℝ) ^ 2 * inter A.I C.toReal C.toReal := by
    rw [hDr, inter_smul_add_smul A.I hR (hcomm M.toReal C.toReal), hCM, hMM]
    ring
  have hCC : inter A.I C.toReal C.toReal ≤ 0 := by
    have hle := hodge_index h1 h2 h3 h6 A hA hH hHD
    rw [hDD] at hle
    exact not_lt.mp fun hlt => absurd hle (not_le.mpr (mul_pos (pow_pos hm0 2) hlt))
  refine ⟨hCC, fun h0 E => ?_⟩
  have hDD0 : inter A.I (m • C + (-c) • M : Divisor ℤ A.X).toReal
      (m • C + (-c) • M : Divisor ℤ A.X).toReal = 0 := by
    rw [hDD, h0, mul_zero]
  have hE := inter_eq_zero_of_inter_self_eq_zero h1 h2 h3 h6 A hA hH hHD hDD0 E
  rw [hcomm, hDr, inter_add_right, inter_smul_right, inter_smul_right] at hE
  rw [hm, hc]
  push_cast at hE
  linarith

/-- For `L = v H + u K` with `u, v > 0` and `H` ample, a curve `C` with `L · C = 0` has `K · C < 0`, since `H · C > 0`. From the named hypotheses H1 and H6. -/
theorem dot_KΔ_neg_of_dot_eq_zero [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h6 : IntersectionNumberBasics k) (A : PairModel k) (hA : A.IsSmoothSurface)
    {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {C : Curve A.X} (hC : A.I.dot ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal C = 0) :
    A.I.dot A.P.KΔ C < 0 := by
  have hd := hA.2.1
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hA.1
  have hR := isRCartier_of_forall_isCartier_single (fun P => hcart (Finsupp.single P (1 : ℤ)))
  have hHC := hH.dot_pos h6 A.projective hA.1 hd hcart A.I C
  have hKΔ : A.P.KΔ = A.P.K.K.toReal := by rw [Pair.KΔ, hA.2.2, add_zero]
  rw [Divisor.toReal_add, Divisor.toReal_zsmul, Divisor.toReal_zsmul,
    A.I.dot_add _ _ (hR _) (hR _), A.I.dot_smul _ _ (hR _), A.I.dot_smul _ _ (hR _)] at hC
  rw [hKΔ]
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  push_cast at hC
  refine lt_of_not_ge fun hK => ?_
  nlinarith [mul_nonneg hu'.le hK, mul_pos hv' hHC]

end Surface

open Surface

/-- Let `H` be an ample divisor on a smooth projective surface with no `(-1)`-curve, and let `M` be a divisor with `M² = 0` and `H · M > 0`. Let `C` be a curve with `M · C = 0` and `K · C < 0`. Then `C² = 0`, so `C` is numerically `(H · C / H · M) M`: `(E · C) (H · M) = (H · C) (E · M)` for each `ℝ`-divisor `E`. The integers `C²` and `K · C` are negative if `C² < 0`, and adjunction (H3) gives `C² + K · C ≥ -2`, so `C² = K · C = -1`: a `(-1)`-curve. From the named hypotheses H1, H2, H3 and H6. -/
theorem PairModel.dot_mul_eq_of_isotropic [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k) (h6 : IntersectionNumberBasics k)
    (A : PairModel k) (hA : A.IsSmoothSurface) (hno : A.HasNoMinusOneCurve) {H : Divisor ℤ A.X}
    (hH : IsRelAmple H A.X.str) {M : Divisor ℤ A.X} (hMM : inter A.I M.toReal M.toReal = 0)
    (hHM : 0 < inter A.I H.toReal M.toReal) {C : Curve A.X} (hMC : A.I.dot M.toReal C = 0)
    (hKC : A.I.dot A.P.KΔ C < 0) (E : Divisor ℝ A.X) :
    A.I.dot E C * inter A.I H.toReal M.toReal = A.I.dot H.toReal C * inter A.I E M.toReal := by
  have hd := hA.2.1
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hA.1
  obtain ⟨P, hP, rfl, hPD⟩ := exists_inter_single_eq_dot A.I hd C
  have hMC' : inter A.I M.toReal (Finsupp.single P (1 : ℤ) : Divisor ℤ A.X).toReal = 0 := by
    rw [hPD]
    exact hMC
  obtain ⟨hle, heq⟩ := inter_self_nonpos_of_isotropic h1 h2 h3 h6 A hA hH hMM hHM hMC'
  have hCC : inter A.I (Finsupp.single P (1 : ℤ) : Divisor ℤ A.X).toReal
      (Finsupp.single P (1 : ℤ) : Divisor ℤ A.X).toReal = 0 := by
    refine le_antisymm hle (not_lt.mp fun hlt => ?_)
    rw [hPD] at hlt
    have hKΔ : A.P.KΔ = A.P.K.K.toReal := by rw [Pair.KΔ, hA.2.2, add_zero]
    obtain ⟨a, ha⟩ := A.I.exists_dot_eq_intCast (hcart (Finsupp.single P 1)) ⟨P.1, hP⟩
    obtain ⟨b, hb⟩ := A.I.exists_dot_eq_intCast (hcart A.P.K.K) ⟨P.1, hP⟩
    have hadj := ((h3 A hA).2 P hP).1
    rw [ha, hKΔ, hb] at hadj
    rw [ha] at hlt
    rw [hKΔ, hb] at hKC
    have ha1 : a ≤ -1 := by
      have : a < 0 := by exact_mod_cast hlt
      omega
    have hb1 : b ≤ -1 := by
      have : b < 0 := by exact_mod_cast hKC
      omega
    have hab : -2 ≤ a + b := by exact_mod_cast hadj
    refine hno P hP (by rw [ha]; exact_mod_cast (by omega : a = -1)) ?_
    rw [hKΔ, hb]
    exact_mod_cast (by omega : b = -1)
  have h := heq hCC E
  rwa [hPD, hPD] at h

/-- Let `H` be an ample divisor on a smooth projective surface with no `(-1)`-curve, and let `M` be a divisor with `M² = 0` and `H · M > 0`, such that `K · C < 0` for each curve `C` with `M · C = 0`. Then the classes of two curves `C` and `C₀` with `M · C = M · C₀ = 0` are positive multiples of each other: `[C] = (H · C / H · C₀) [C₀]`. From the named hypotheses H1, H2, H3 and H6. -/
theorem PairModel.exists_curveClass_eq_smul_of_isotropic [IsAlgClosed k]
    (h1 : RegularSurfacePoints k) (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k)
    (h6 : IntersectionNumberBasics k) (A : PairModel k) (hA : A.IsSmoothSurface)
    (hno : A.HasNoMinusOneCurve) {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str)
    {M : Divisor ℤ A.X} (hMM : inter A.I M.toReal M.toReal = 0)
    (hHM : 0 < inter A.I H.toReal M.toReal)
    (hK : ∀ C : Curve A.X, A.I.dot M.toReal C = 0 → A.I.dot A.P.KΔ C < 0)
    {C C₀ : Curve A.X} (hC : A.I.dot M.toReal C = 0) (hC₀ : A.I.dot M.toReal C₀ = 0) :
    ∃ t : ℝ, 0 < t ∧ A.I.curveClass C = t • A.I.curveClass C₀ := by
  have hd := hA.2.1
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hA.1
  have hpos := fun C => hH.dot_pos h6 A.projective hA.1 hd hcart A.I C
  refine ⟨A.I.dot H.toReal C / A.I.dot H.toReal C₀, div_pos (hpos C) (hpos C₀),
    funext fun D => ?_⟩
  have e1 := A.dot_mul_eq_of_isotropic h1 h2 h3 h6 hA hno hH hMM hHM hC (hK C hC) D.1
  have e2 := A.dot_mul_eq_of_isotropic h1 h2 h3 h6 hA hno hH hMM hHM hC₀ (hK C₀ hC₀) D.1
  change A.I.dot D.1 C = A.I.dot H.toReal C / A.I.dot H.toReal C₀ * A.I.dot D.1 C₀
  rw [div_mul_eq_mul_div, eq_div_iff (hpos C₀).ne']
  apply mul_right_cancel₀ hHM.ne'
  linear_combination A.I.dot H.toReal C₀ * e1 - A.I.dot H.toReal C * e2

/-- Let `H` be an ample divisor on a smooth projective surface with no `(-1)`-curve, and let `M` be a divisor with `M² = 0` and `H · M > 0`, such that `K · C < 0` for each curve `C` with `M · C = 0`. Let `f` be a morphism that contracts a curve, and only contracts curves `C` with `M · C = 0`. Then `f` is an extremal contraction: the classes of the curves that it contracts are positive multiples of each other. From the named hypotheses H1, H2, H3 and H6. -/
theorem PairModel.isExtremalContraction_of_isotropic [IsAlgClosed k]
    (h1 : RegularSurfacePoints k) (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k)
    (h6 : IntersectionNumberBasics k) (A : PairModel k) (hA : A.IsSmoothSurface)
    (hno : A.HasNoMinusOneCurve) {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str)
    {M : Divisor ℤ A.X} (hMM : inter A.I M.toReal M.toReal = 0)
    (hHM : 0 < inter A.I H.toReal M.toReal)
    (hK : ∀ C : Curve A.X, A.I.dot M.toReal C = 0 → A.I.dot A.P.KΔ C < 0)
    {Z : Scheme.{u}} (f : A.X.toScheme ⟶ Z)
    (hf : ∀ C : Curve A.X, IsContracted f C → A.I.dot M.toReal C = 0) {C₀ : Curve A.X}
    (hC₀ : IsContracted f C₀) : IsExtremalContraction A.I f :=
  ⟨C₀, hC₀, fun C hC => A.exists_curveClass_eq_smul_of_isotropic h1 h2 h3 h6 hA hno hH hMM hHM hK
    (hf C hC) (hf C₀ hC₀)⟩

/-- The conic bundle case of the nef threshold. Let `H` be an ample divisor on a smooth projective surface with no `(-1)`-curve, and let `L = v H + u K` with `u, v > 0`, `L² = 0` and `H · L > 0`. Let `f` be a morphism that contracts a curve, and only contracts curves `C` with `L · C = 0`. Then `f` is an extremal contraction. From the named hypotheses H1, H2, H3 and H6. -/
theorem PairModel.isExtremalContraction_of_conicBundle [IsAlgClosed k]
    (h1 : RegularSurfacePoints k) (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k)
    (h6 : IntersectionNumberBasics k) (A : PairModel k) (hA : A.IsSmoothSurface)
    (hno : A.HasNoMinusOneCurve) {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str) {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v)
    (hLL : inter A.I ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal
      ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal = 0)
    (hHL : 0 < inter A.I H.toReal ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal)
    {Z : Scheme.{u}} (f : A.X.toScheme ⟶ Z)
    (hf : ∀ C : Curve A.X, IsContracted f C →
      A.I.dot ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal C = 0) {C₀ : Curve A.X}
    (hC₀ : IsContracted f C₀) : IsExtremalContraction A.I f :=
  A.isExtremalContraction_of_isotropic h1 h2 h3 h6 hA hno hH hLL hHL
    (fun _ hC => dot_KΔ_neg_of_dot_eq_zero h1 h6 A hA hH hu hv hC) f hf hC₀

end MinimalModel
