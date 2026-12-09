/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.Cone.Classes

/-!
# The Hodge index theorem for `ℝ`-divisors

This file is step R2 of the plan `docs/reductions/S11-surface-cone.md` for the cone theorem on surfaces (S11 `MinimalModel.SurfaceConeTheorem`).

The Hodge index theorem `MinimalModel.Surface.hodge_index` is a statement about integral divisors. Here it becomes a statement about `ℝ`-divisors, in the form of a reverse Cauchy-Schwarz inequality.

* For an ample integral divisor `H` and an integral divisor `M`, `H² M² ≤ (H · M)²` (`MinimalModel.Surface.inter_mul_inter_le_of_int`): the divisor `H² M - (H · M) H` is orthogonal to `H`.
* The same holds for each `ℝ`-divisor `D` in place of `M` (`MinimalModel.Surface.inter_mul_inter_le_of_isRelAmple`): `D` is a limit of divisors `⌊n D⌋ / n`, and both sides are polynomials in the finitely many coefficients of `D`.
* The inequality then holds for each `ℝ`-divisor `Y` with `Y² > 0` in place of `H` (`MinimalModel.Surface.NumericalSurface.inter_mul_inter_le_of_pos`).

The structure `MinimalModel.Surface.HodgeSurface` bundles these facts with those of `MinimalModel.Surface.NumericalSurface`, from the named hypotheses H1, H2, H3 and H6. The consequences: a divisor orthogonal to a class of positive square has a nonpositive square, and a zero square only when it is numerically trivial; two orthogonal classes of square zero are proportional.
-/

universe u

open AlgebraicGeometry Order Filter Topology

namespace MinimalModel

namespace Surface

variable {k : Type u} [Field k]

/-! ## Two facts about real numbers -/

/-- If `2 t a + t² g ≤ 0` for each real number `t`, then `a = 0`. -/
theorem eq_zero_of_forall_mul_add_sq_nonpos {a g : ℝ} (h : ∀ t : ℝ, 2 * t * a + t ^ 2 * g ≤ 0) :
    a = 0 := by
  have hG : 0 < |g| + 1 := by positivity
  obtain ⟨t, rfl⟩ : ∃ t, a = t * (|g| + 1) := ⟨a / (|g| + 1), by field_simp⟩
  have h1 : t ^ 2 * (2 * (|g| + 1) + g) ≤ 0 := by
    have := h t
    linarith [show 2 * t * (t * (|g| + 1)) + t ^ 2 * g = t ^ 2 * (2 * (|g| + 1) + g) by ring]
  have h2 : 0 < 2 * (|g| + 1) + g := by linarith [neg_abs_le g]
  have h3 : t ^ 2 ≤ 0 := by
    by_contra h4
    have := mul_pos (not_le.mp h4) h2
    linarith
  have ht : t = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h3 (sq_nonneg t))
  rw [ht, zero_mul]

/-- The real number `⌊n x⌋ / n` tends to `x`, for `n = 1, 2, …`. -/
theorem tendsto_inv_mul_floor (x : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * ⌊((n : ℝ) + 1) * x⌋) atTop (𝓝 x) := by
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlo : Tendsto (fun n : ℕ => x - 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).sub h0
    rwa [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n => ?_)
    (fun n => ?_)
  · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h := Int.sub_one_lt_floor (((n : ℝ) + 1) * x)
    rw [inv_mul_eq_div, le_div_iff₀ hn, sub_mul, one_div, inv_mul_cancel₀ hn.ne']
    linarith
  · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h := Int.floor_le (((n : ℝ) + 1) * x)
    rw [inv_mul_eq_div, div_le_iff₀ hn]
    linarith

/-! ## Intersection numbers as finite sums, and integral approximations -/

section expansion

variable {X : NormalVariety k} (I : IntersectionData X)

/-- The intersection number `D · E` as a finite sum over a set of prime divisors that contains the support of `E`. -/
theorem inter_eq_sum_of_support_subset (D : Divisor ℝ X) {s : Finset (PrimeDivisor X)}
    {E : Divisor ℝ X} (hE : E.support ⊆ s) :
    inter I D E = ∑ P ∈ s, E P * inter I D (Finsupp.single P 1) := by
  simp_rw [inter_single_right, one_mul]
  exact Finsupp.sum_of_support_subset E hE _ fun P _ => zero_mul _

/-- The integral divisor `⌊(n + 1) D⌋` of an `ℝ`-divisor `D`. -/
noncomputable def floorDiv (D : Divisor ℝ X) (n : ℕ) : Divisor ℤ X :=
  Finsupp.mapRange (fun r : ℝ => ⌊((n : ℝ) + 1) * r⌋) (by simp) D

/-- The approximation `⌊(n + 1) D⌋ / (n + 1)` of an `ℝ`-divisor `D` by divisors with rational coefficients. -/
noncomputable def approx (D : Divisor ℝ X) (n : ℕ) : Divisor ℝ X :=
  ((n : ℝ) + 1)⁻¹ • (floorDiv D n).toReal

theorem approx_apply (D : Divisor ℝ X) (n : ℕ) (P : PrimeDivisor X) :
    approx D n P = ((n : ℝ) + 1)⁻¹ * ⌊((n : ℝ) + 1) * D P⌋ := by
  simp [approx, floorDiv]

theorem support_approx_subset (D : Divisor ℝ X) (n : ℕ) : (approx D n).support ⊆ D.support :=
  fun P hP => by
    rw [Finsupp.mem_support_iff] at hP ⊢
    intro h0
    rw [approx_apply, h0] at hP
    simp at hP

/-- The coefficients of the approximations of `D` tend to those of `D`. -/
theorem tendsto_approx_apply (D : Divisor ℝ X) (P : PrimeDivisor X) :
    Tendsto (fun n => approx D n P) atTop (𝓝 (D P)) := by
  simp only [approx_apply]
  exact tendsto_inv_mul_floor (D P)

/-- The intersection numbers `E · Dₙ` with the approximations `Dₙ` of `D` tend to `E · D`. -/
theorem tendsto_inter_approx (D E : Divisor ℝ X) :
    Tendsto (fun n => inter I E (approx D n)) atTop (𝓝 (inter I E D)) := by
  simp_rw [inter_eq_sum_of_support_subset I E (support_approx_subset D _),
    inter_eq_sum_of_support_subset I E (subset_refl D.support)]
  exact tendsto_finsetSum _ fun P _ => (tendsto_approx_apply D P).mul_const _

/-- The classes of the approximations `Dₙ` of `D` tend to the class of `D`. -/
theorem tendsto_divClass_approx (D : Divisor ℝ X) :
    Tendsto (fun n => divClass I (approx D n)) atTop (𝓝 (divClass I D)) :=
  tendsto_pi_nhds.mpr fun E => tendsto_inter_approx I D E.1

end expansion

namespace NumericalSurface

variable {A : PairModel k} (S : NumericalSurface A)
include S

/-- The intersection number `E · E'` as a double finite sum over a set of prime divisors that contains the supports of `E` and `E'`. -/
theorem inter_eq_sum_sum {s : Finset (PrimeDivisor A.X)} {E E' : Divisor ℝ A.X}
    (hE : E.support ⊆ s) (hE' : E'.support ⊆ s) :
    inter A.I E E' = ∑ Q ∈ s, E' Q *
      ∑ P ∈ s, E P * inter A.I (Finsupp.single Q 1) (Finsupp.single P 1) := by
  rw [inter_eq_sum_of_support_subset A.I E hE']
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [S.symm, inter_eq_sum_of_support_subset A.I _ hE]

/-- The squares of the approximations `Dₙ` of `D` tend to `D²`. -/
theorem tendsto_inter_approx_approx (D : Divisor ℝ A.X) :
    Tendsto (fun n => inter A.I (approx D n) (approx D n)) atTop (𝓝 (inter A.I D D)) := by
  simp_rw [S.inter_eq_sum_sum (support_approx_subset D _) (support_approx_subset D _),
    S.inter_eq_sum_sum (subset_refl D.support) (subset_refl D.support)]
  exact tendsto_finsetSum _ fun Q _ => (tendsto_approx_apply D Q).mul
    (tendsto_finsetSum _ fun P _ => (tendsto_approx_apply D P).mul_const _)

/-- The intersection number of `x F + y G` and `x' F + y' G`. -/
theorem inter_smul_add_smul' (x y x' y' : ℝ) (F G : Divisor ℝ A.X) :
    inter A.I (x • F + y • G) (x' • F + y' • G) =
      x * x' * inter A.I F F + (x * y' + y * x') * inter A.I F G + y * y' * inter A.I G G :=
  inter_smul_add_smul A.I S.rCartier (S.symm G F) x y x' y'

set_option linter.unusedSectionVars false in
/-- The intersection number with `x F + y G` on the right. The surface `S` is not used, but it
makes the dot notation `S.inter_smul_add_smul_right` available. -/
theorem inter_smul_add_smul_right (x y : ℝ) (D F G : Divisor ℝ A.X) :
    inter A.I D (x • F + y • G) = x * inter A.I D F + y * inter A.I D G := by
  rw [inter_add_right, inter_smul_right, inter_smul_right]

/-- The intersection number with `x F + y G` on the left. -/
theorem inter_smul_add_smul_left (x y : ℝ) (D F G : Divisor ℝ A.X) :
    inter A.I (x • F + y • G) D = x * inter A.I F D + y * inter A.I G D := by
  rw [S.symm, S.inter_smul_add_smul_right, S.symm D, S.symm D]

/-! ## The inequality for a class of positive square -/

/-- Let `H` be an `ℝ`-divisor with `H² > 0` that satisfies the reverse Cauchy-Schwarz inequality `H² D² ≤ (H · D)²` for each `ℝ`-divisor `D`. Then so does each `ℝ`-divisor `Y` with `Y² > 0`. Otherwise the form is positive definite on the plane of `Y` and `D`, and this plane contains the nonzero divisor `Z = (Y · H) D - (D · H) Y`, which is orthogonal to `H`. -/
theorem inter_mul_inter_le_of_pos {H : Divisor ℝ A.X} (hH : 0 < inter A.I H H)
    (hCS : ∀ D, inter A.I H H * inter A.I D D ≤ inter A.I H D ^ 2) {Y : Divisor ℝ A.X}
    (hY : 0 < inter A.I Y Y) (D : Divisor ℝ A.X) :
    inter A.I Y Y * inter A.I D D ≤ inter A.I Y D ^ 2 := by
  by_contra hlt
  have hlt' := not_le.mp hlt
  obtain ⟨p, hp⟩ : ∃ p, inter A.I H Y = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, inter A.I H D = q := ⟨_, rfl⟩
  -- `p ≠ 0`, since `Y² > 0`.
  have hp0 : p ≠ 0 := by
    rintro rfl
    have h := hCS Y
    rw [hp, zero_pow two_ne_zero] at h
    have := mul_pos hH hY
    linarith
  -- The divisor `Z = p D - q Y` is orthogonal to `H`, so `Z² ≤ 0`.
  have hHZ : inter A.I H (p • D + (-q) • Y) = 0 := by
    rw [S.inter_smul_add_smul_right, hp, hq]
    ring
  have hZ := hCS (p • D + (-q) • Y)
  rw [hHZ, zero_pow two_ne_zero, S.inter_smul_add_smul'] at hZ
  have hZ' : p * p * inter A.I D D + (p * -q + -q * p) * inter A.I D Y +
      -q * -q * inter A.I Y Y ≤ 0 := by
    by_contra h
    have := mul_pos hH (not_le.mp h)
    linarith
  -- But `Y² Z² = (q Y² - p (Y · D))² + p² (Y² D² - (Y · D)²) > 0`.
  have hYD : inter A.I D Y = inter A.I Y D := S.symm D Y
  rw [hYD] at hZ'
  have hkey : inter A.I Y Y * (p * p * inter A.I D D + (p * -q + -q * p) * inter A.I Y D +
      -q * -q * inter A.I Y Y) = (q * inter A.I Y Y - p * inter A.I Y D) ^ 2 +
      p ^ 2 * (inter A.I Y Y * inter A.I D D - inter A.I Y D ^ 2) := by ring
  have h1 := mul_nonpos_of_nonneg_of_nonpos hY.le hZ'
  have h2 := mul_pos (pow_pos (abs_pos.mpr hp0) 2) (sub_pos.mpr hlt')
  rw [sq_abs] at h2
  nlinarith [sq_nonneg (q * inter A.I Y Y - p * inter A.I Y D)]

end NumericalSurface

/-! ## The inequality for an ample divisor -/

/-- The reverse Cauchy-Schwarz inequality `H² M² ≤ (H · M)²` for an ample integral divisor `H` and an integral divisor `M` on a smooth projective surface. The divisor `G = H² M - (H · M) H` has `H · G = 0`, so `G² ≤ 0` by the Hodge index theorem, and `G² = H² (H² M² - (H · M)²)`. From the named hypotheses H1, H2, H3 and H6. -/
theorem inter_mul_inter_le_of_int [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k)
    (h6 : IntersectionNumberBasics k) {A : PairModel k} (hA : A.IsSmoothSurface)
    {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str) (M : Divisor ℤ A.X) :
    inter A.I H.toReal H.toReal * inter A.I M.toReal M.toReal ≤
      inter A.I H.toReal M.toReal ^ 2 := by
  have S := NumericalSurface.of_hyp h1 h3 hA
  obtain ⟨a, ha⟩ := exists_inter_eq_intCast A.I (S.cartier H) H
  obtain ⟨b, hb⟩ := exists_inter_eq_intCast A.I (S.cartier H) M
  obtain ⟨G, hG⟩ : ∃ G : Divisor ℤ A.X, a • M + (-b) • H = G := ⟨_, rfl⟩
  have hGr : G.toReal = (a : ℝ) • M.toReal + (-(b : ℝ)) • H.toReal := by
    rw [← hG, Divisor.toReal_add, Divisor.toReal_zsmul, Divisor.toReal_zsmul, Int.cast_neg]
  have hHG : inter A.I H.toReal G.toReal = 0 := by
    rw [hGr, S.inter_smul_add_smul_right, ha, hb]
    ring
  have hle := hodge_index h1 h2 h3 h6 A hA hH hHG
  rw [hGr, S.inter_smul_add_smul', S.symm M.toReal H.toReal, hb, ha] at hle
  rw [ha, hb]
  -- `H² ≥ 0`: either `M = 0`, or `M` meets a curve and `H² > 0`.
  by_cases hM : M = 0
  · subst hM
    rw [Divisor.toReal_zero, inter_zero_left, mul_zero]
    exact sq_nonneg _
  obtain ⟨P, -⟩ := Finsupp.support_nonempty_iff.mpr hM
  have hHH := inter_self_pos_of_isRelAmple A.I h6 A.projective hA.1 hA.2.1 S.cartier
    (fun P Q => S.symm _ _) hH (S.curve P)
  rw [ha] at hHH
  nlinarith

/-- The reverse Cauchy-Schwarz inequality `H² D² ≤ (H · D)²` for an ample integral divisor `H` and an `ℝ`-divisor `D` on a smooth projective surface. Both sides are polynomials in the coefficients of `D`, and `D` is the limit of the divisors `⌊n D⌋ / n`, which satisfy the inequality by `MinimalModel.Surface.inter_mul_inter_le_of_int`. From the named hypotheses H1, H2, H3 and H6. -/
theorem inter_mul_inter_le_of_isRelAmple [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k)
    (h6 : IntersectionNumberBasics k) {A : PairModel k} (hA : A.IsSmoothSurface)
    {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str) (D : Divisor ℝ A.X) :
    inter A.I H.toReal H.toReal * inter A.I D D ≤ inter A.I H.toReal D ^ 2 := by
  have S := NumericalSurface.of_hyp h1 h3 hA
  have hle : ∀ n, inter A.I H.toReal H.toReal * inter A.I (approx D n) (approx D n) ≤
      inter A.I H.toReal (approx D n) ^ 2 := fun n => by
    simp only [approx]
    rw [inter_smul_right, S.inter_smul_left', inter_smul_right]
    have h := inter_mul_inter_le_of_int h1 h2 h3 h6 hA hH (floorDiv D n)
    have hc : 0 ≤ ((n : ℝ) + 1)⁻¹ ^ 2 := sq_nonneg _
    nlinarith [mul_nonneg hc (sub_nonneg.mpr h)]
  exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul (S.tendsto_inter_approx_approx D))
    ((tendsto_inter_approx A.I D H.toReal).pow 2) hle

/-! ## The bundled facts -/

/-- The facts about the intersection numbers of a smooth projective surface that the proof of the cone theorem uses, with the Hodge index theorem: each `ℝ`-divisor `Y` with `Y² > 0` satisfies the reverse Cauchy-Schwarz inequality `Y² D² ≤ (Y · D)²`, and some `ℝ`-divisor has a positive square unless the surface has no curve. -/
structure HodgeSurface (A : PairModel k) : Prop extends NumericalSurface A where
  hodge : ∀ Y D : Divisor ℝ A.X, 0 < inter A.I Y Y →
    inter A.I Y Y * inter A.I D D ≤ inter A.I Y D ^ 2

/-- A smooth projective surface satisfies `MinimalModel.Surface.HodgeSurface`, from the named hypotheses H1, H2, H3 and H6. -/
theorem HodgeSurface.of_hyp [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k)
    (h6 : IntersectionNumberBasics k) {A : PairModel k} (hA : A.IsSmoothSurface) :
    HodgeSurface A := by
  have S := NumericalSurface.of_hyp h1 h3 hA
  obtain ⟨-, H, hH⟩ := A.projective
  refine ⟨S, fun Y D hY => ?_⟩
  by_cases hHH : 0 < inter A.I H.toReal H.toReal
  · exact S.inter_mul_inter_le_of_pos hHH (inter_mul_inter_le_of_isRelAmple h1 h2 h3 h6 hA hH)
      hY D
  · -- Without curves, each intersection number is zero.
    exfalso
    have hY0 : Y ≠ 0 := by
      rintro rfl
      rw [inter_zero_left] at hY
      exact lt_irrefl _ hY
    obtain ⟨P, -⟩ := Finsupp.support_nonempty_iff.mpr hY0
    exact hHH (inter_self_pos_of_isRelAmple A.I h6 A.projective hA.1 hA.2.1 S.cartier
      (fun P Q => S.symm _ _) hH (S.curve P))

namespace HodgeSurface

variable {A : PairModel k} (S : HodgeSurface A)
include S

/-- A divisor `D` orthogonal to a divisor `Y` with `Y² > 0` has `D² ≤ 0`. -/
theorem inter_self_nonpos {Y D : Divisor ℝ A.X} (hY : 0 < inter A.I Y Y)
    (hYD : inter A.I Y D = 0) : inter A.I D D ≤ 0 := by
  have h := S.hodge Y D hY
  rw [hYD, zero_pow two_ne_zero] at h
  by_contra h'
  have := mul_pos hY (not_le.mp h')
  linarith

/-- The strict Hodge index theorem for `ℝ`-divisors. A divisor `D` orthogonal to a divisor `Y` with `Y² > 0` and with `D² = 0` meets each curve with `0`. For a curve `C`, the divisor `G = Y² C - (Y · C) Y` is orthogonal to `Y`, so `(D + t G)² = 2 t D · G + t² G² ≤ 0` for each `t`, and `D · G = Y² (D · C)`. -/
theorem dot_eq_zero {Y D : Divisor ℝ A.X} (hY : 0 < inter A.I Y Y) (hYD : inter A.I Y D = 0)
    (hDD : inter A.I D D = 0) (C : Curve A.X) : A.I.dot D C = 0 := by
  have hDY : inter A.I D Y = 0 := by rw [S.symm]; exact hYD
  set G := inter A.I Y Y • S.toDiv C + (-inter A.I Y (S.toDiv C)) • Y
  have hYG : inter A.I Y G = 0 := by
    rw [S.inter_smul_add_smul_right]
    ring
  have hDG : inter A.I D G = inter A.I Y Y * A.I.dot D C := by
    rw [S.inter_smul_add_smul_right, hDY, S.inter_toDiv]
    ring
  have hle : ∀ t : ℝ, 2 * t * inter A.I D G + t ^ 2 * inter A.I G G ≤ 0 := fun t => by
    have h := S.inter_self_nonpos hY (D := (1 : ℝ) • D + t • G) (by
      rw [S.inter_smul_add_smul_right, hYD, hYG]
      ring)
    rw [S.inter_smul_add_smul', hDD] at h
    linarith
  have h0 := eq_zero_of_forall_mul_add_sq_nonpos hle
  rw [hDG] at h0
  exact (mul_eq_zero.mp h0).resolve_left hY.ne'

/-- A divisor `D` orthogonal to a divisor `Y` with `Y² > 0` that meets some curve has `D² < 0`. -/
theorem inter_self_neg {Y D : Divisor ℝ A.X} (hY : 0 < inter A.I Y Y) (hYD : inter A.I Y D = 0)
    (hD : ∃ C, A.I.dot D C ≠ 0) : inter A.I D D < 0 := by
  refine lt_of_le_of_ne (S.inter_self_nonpos hY hYD) fun hDD => ?_
  obtain ⟨C, hC⟩ := hD
  exact hC (S.dot_eq_zero hY hYD hDD C)

/-- Two orthogonal divisors `D` and `E` of square zero are proportional: `(E · Y) D` and `(D · Y) E` have the same class, for each divisor `Y` with `Y² > 0`. The divisor `W = (E · Y) D - (D · Y) E` is orthogonal to `Y` and has `W² = 0`. -/
theorem divClass_smul_eq {Y D E : Divisor ℝ A.X} (hY : 0 < inter A.I Y Y)
    (hDD : inter A.I D D = 0) (hEE : inter A.I E E = 0) (hDE : inter A.I D E = 0) :
    inter A.I Y E • divClass A.I D = inter A.I Y D • divClass A.I E := by
  set W := inter A.I Y E • D + (-inter A.I Y D) • E
  have hYW : inter A.I Y W = 0 := by
    rw [S.inter_smul_add_smul_right]
    ring
  have hWW : inter A.I W W = 0 := by
    rw [S.inter_smul_add_smul', hDD, hEE, hDE]
    ring
  have h0 : divClass A.I W = 0 :=
    (S.divClass_eq_zero_iff W).mpr (S.dot_eq_zero hY hYW hWW)
  rw [map_add, map_smul, map_smul, neg_smul, add_neg_eq_zero] at h0
  exact h0

end HodgeSurface

end Surface

end MinimalModel
