/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Route R1: the admissible boundary polynomial of J. Liu (part JLY1)

This file checks the part JLY1 of the claim record `claims/arXiv-2608-19301.yaml` of tamnd/mmp:
J. Liu, "Disproof of the Yau-Tian-Donaldson conjecture", arXiv:2608.19301 v1, Set-up 3.9 and
Lemma 3.10, with the data (1.1) and (1.3) of Theorem A.

The data are four curves of genera `g = (3846511, 10591, 76, 46)` and the degrees
`deg M = (461999, 13962, 1068, 260)` and `deg L = (13397971, -11635, -712, -104)`. Set-up 3.9 puts
`β_i = 1 - g_i`, `ℓ_i = deg M_i + deg L_i x`, `p = ∏ ℓ_i` and `q = ∑ β_i ∏_{j ≠ i} ℓ_j`. The
average scalar curvature is `S = 2 a₁ / a₀` with `a₀ = ∫₀¹ p` and
`a₁ = (p(0) + p(1)) / 2 + ∫₀¹ q`. Lemma 3.10 says that the polynomial
`F = 90 C x (1 - x) (x² - 3x + 1)²` of (3.30), with `C = 461999 · 2327 · 356 · 52`, is the
solution of (3.29): `F'' = 2q - S p`, `F(0) = 0` and `F'(0) = p(0)`. Then `F(1) = 0`,
`F'(1) = -p(1)`, and the only zero of `F` in `(0, 1)` is `λ = (3 - √5)/2`, of multiplicity two.

The file has four steps.

* Step 1 checks the identity `29 F'' = 58 q + 135 p` of polynomials (`F_ode_eval`).
* Step 2 computes `S = -135/29` (`Sbar_eq`). It integrates the identity of step 1 over `[0, 1]`,
  as in Step 3 of the proof of Lemma 3.10, and uses `a₀ > 0`. So `F'' = 2q - S p` (`F_ode`).
* Step 3 shows that (3.29) determines `F` (`eq_F_of_ode`), and computes `F(0)`, `F'(0)`, `F(1)`
  and `F'(1)`.
* Step 4 shows that `λ` is the only zero of `F` in `(0, 1)` (`F_eval_eq_zero_iff`) and that it has
  multiplicity two (`rootMultiplicity_F`).

What is not checked: the geometry of Set-up 3.9, K-stability, cscK metrics, the admissible
metrics of Theorem 3.11 and Proposition 3.12, and the extremal polynomial of Lemma 3.19. So
Theorem A is not checked. The file checks the explicit polynomial that Proposition 3.12 uses.

## Main results

* `MinimalModel.LiuBoundary.jly1`: the part JLY1, Lemma 3.10 for the data of Set-up 3.9.
-/

open Polynomial

namespace MinimalModel.LiuBoundary

/-- The genera of the four curves, (1.1). -/
noncomputable def genus : Fin 4 → ℝ := ![3846511, 10591, 76, 46]

/-- The degrees of the line bundles `M_i`, (1.3). -/
noncomputable def degM : Fin 4 → ℝ := ![461999, 13962, 1068, 260]

/-- The degrees of the line bundles `L_i`, (1.3). -/
noncomputable def degL : Fin 4 → ℝ := ![13397971, -11635, -712, -104]

/-- `β_i = 1 - g_i`, (3.25). -/
noncomputable def beta (i : Fin 4) : ℝ := 1 - genus i

/-- The affine factor `ℓ_i = α_i + δ_i x`, (3.26). -/
noncomputable def ell (i : Fin 4) : ℝ[X] := C (degM i) + C (degL i) * X

/-- `p = ∏ ℓ_i`, (3.26). -/
noncomputable def p : ℝ[X] := ∏ i, ell i

/-- `q = ∑ β_i ∏_{j ≠ i} ℓ_j`, (3.26). -/
noncomputable def q : ℝ[X] := ∑ i, C (beta i) * ∏ j ∈ Finset.univ.erase i, ell j

/-- `a₀ = ∫₀¹ p`, (3.28). -/
noncomputable def a0 : ℝ := ∫ x in (0 : ℝ)..1, p.eval x

/-- `a₁ = (p(0) + p(1)) / 2 + ∫₀¹ q`, (3.28). -/
noncomputable def a1 : ℝ := (p.eval 0 + p.eval 1) / 2 + ∫ x in (0 : ℝ)..1, q.eval x

/-- `S = 2 a₁ / a₀`, (3.28). -/
noncomputable def Sbar : ℝ := 2 * a1 / a0

/-- The polynomial `F` of (3.30). -/
noncomputable def F : ℝ[X] :=
  C (90 * 461999 * 2327 * 356 * 52) * X * (1 - X) * (X ^ 2 - 3 * X + 1) ^ 2

theorem ell_eval (i : Fin 4) (x : ℝ) : (ell i).eval x = degM i + degL i * x := by
  simp [ell]

theorem p_eval (x : ℝ) :
    p.eval x = 461999 * (1 + 29 * x) * (2327 * (6 - 5 * x)) * (356 * (3 - 2 * x)) *
      (52 * (5 - 2 * x)) := by
  simp only [p, eval_prod, Fin.prod_univ_four, ell_eval, degM, degL]
  simp
  ring

theorem q_eval (x : ℝ) :
    q.eval x = -3846510 * ((13962 - 11635 * x) * (1068 - 712 * x) * (260 - 104 * x))
      - 10590 * ((461999 + 13397971 * x) * (1068 - 712 * x) * (260 - 104 * x))
      - 75 * ((461999 + 13397971 * x) * (13962 - 11635 * x) * (260 - 104 * x))
      - 45 * ((461999 + 13397971 * x) * (13962 - 11635 * x) * (1068 - 712 * x)) := by
  simp only [q, eval_finset_sum, eval_mul, eval_C, eval_prod, ← Finset.filter_ne',
    Finset.prod_filter, Fin.sum_univ_four, Fin.prod_univ_four, ell_eval, beta, genus, degM, degL]
  simp
  ring

theorem F_eval (x : ℝ) :
    F.eval x = 90 * 461999 * 2327 * 356 * 52 * x * (1 - x) * (x ^ 2 - 3 * x + 1) ^ 2 := by
  simp [F]

theorem derivative_F_eval (x : ℝ) :
    (derivative F).eval x = 90 * 461999 * 2327 * 356 * 52 *
      ((1 - x) * (x ^ 2 - 3 * x + 1) ^ 2 - x * (x ^ 2 - 3 * x + 1) ^ 2
        + x * (1 - x) * (2 * (x ^ 2 - 3 * x + 1) * (2 * x - 3))) := by
  simp [F, derivative_mul, derivative_pow]
  ring

theorem derivative_derivative_F_eval (x : ℝ) :
    (derivative (derivative F)).eval x = 90 * 461999 * 2327 * 356 * 52 *
      (-30 * x ^ 4 + 140 * x ^ 3 - 204 * x ^ 2 + 102 * x - 14) := by
  simp [F, derivative_mul, derivative_pow]
  ring

/-- Step 1: the identity `29 F'' = 58 q + 135 p`, evaluated at each point. -/
theorem F_ode_eval (x : ℝ) :
    29 * (derivative (derivative F)).eval x = 58 * q.eval x + 135 * p.eval x := by
  rw [derivative_derivative_F_eval, q_eval, p_eval]
  ring

theorem F_eval_zero : F.eval 0 = 0 := by
  rw [F_eval]; ring

theorem F_eval_one : F.eval 1 = 0 := by
  rw [F_eval]; ring

theorem p_eval_zero : p.eval 0 = 90 * (461999 * 2327 * 356 * 52) := by
  rw [p_eval]; ring

theorem p_eval_one : p.eval 1 = 90 * (461999 * 2327 * 356 * 52) := by
  rw [p_eval]; ring

theorem derivative_F_eval_zero : (derivative F).eval 0 = p.eval 0 := by
  rw [derivative_F_eval, p_eval]; ring

theorem derivative_F_eval_one : (derivative F).eval 1 = -p.eval 1 := by
  rw [derivative_F_eval, p_eval]; ring

/-- The factors of `p` are positive on `(0, 1)`, so `p` is. -/
theorem p_eval_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < p.eval x := by
  rw [p_eval]
  have e0 : 0 < 461999 * (1 + 29 * x) := by linarith
  have e1 : 0 < 2327 * (6 - 5 * x) := by linarith
  have e2 : 0 < 356 * (3 - 2 * x) := by linarith
  have e3 : 0 < 52 * (5 - 2 * x) := by linarith
  positivity

theorem a0_pos : 0 < a0 :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (p.continuous.intervalIntegrable 0 1)
    (fun _ hx => p_eval_pos hx.1 hx.2) zero_lt_one

/-- Step 2: `S = -135/29`. The proof is Step 3 of the proof of Lemma 3.10: integrate
`29 F'' = 58 q + 135 p` over `[0, 1]`. -/
theorem Sbar_eq : Sbar = -135 / 29 := by
  have hF : ∫ x in (0 : ℝ)..1, (derivative (derivative F)).eval x
      = (derivative F).eval 1 - (derivative F).eval 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (derivative F).hasDerivAt x)
      ((derivative (derivative F)).continuous.intervalIntegrable 0 1)
  have hI : ∫ x in (0 : ℝ)..1, 29 * (derivative (derivative F)).eval x
      = ∫ x in (0 : ℝ)..1, (58 * q.eval x + 135 * p.eval x) :=
    intervalIntegral.integral_congr (fun x _ => F_ode_eval x)
  rw [intervalIntegral.integral_const_mul, hF,
    intervalIntegral.integral_add ((q.continuous.intervalIntegrable 0 1).const_mul 58)
      ((p.continuous.intervalIntegrable 0 1).const_mul 135),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    derivative_F_eval_one, derivative_F_eval_zero] at hI
  have ha0 := a0_pos
  unfold Sbar a1
  rw [div_eq_iff ha0.ne']
  unfold a0 at ha0 ⊢
  linarith

/-- Step 1 and Step 2: `F'' = 2 q - S p`, `F(0) = 0` and `F'(0) = p(0)`, the conditions (3.29). -/
theorem F_ode : derivative (derivative F) = 2 * q - C Sbar * p := by
  refine Polynomial.funext fun x => ?_
  have h := F_ode_eval x
  rw [Sbar_eq]
  simp only [eval_sub, eval_mul, eval_C, eval_ofNat]
  linarith

/-- Step 3: the conditions (3.29) determine `F`. -/
theorem eq_F_of_ode (G : ℝ[X]) (h2 : derivative (derivative G) = 2 * q - C Sbar * p)
    (h0 : G.eval 0 = 0) (h1 : (derivative G).eval 0 = p.eval 0) : G = F := by
  set H := G - F with hH
  have hH2 : derivative (derivative H) = 0 := by
    rw [hH, derivative_sub, derivative_sub, h2, F_ode, sub_self]
  have hH1 : derivative H = C ((derivative H).coeff 0) := eq_C_of_derivative_eq_zero hH2
  set b := (derivative H).coeff 0
  have hH0 : derivative (H - C b * X) = 0 := by
    rw [derivative_sub, hH1, derivative_C_mul_X, sub_self]
  have hHc : H - C b * X = C ((H - C b * X).coeff 0) := eq_C_of_derivative_eq_zero hH0
  set a := (H - C b * X).coeff 0
  have hb : b = 0 := by
    have := congrArg (eval 0) hH1
    rw [hH, derivative_sub, eval_sub, h1, derivative_F_eval_zero, sub_self, eval_C] at this
    exact this.symm
  have ha : a = 0 := by
    have := congrArg (eval 0) hHc
    rw [eval_sub, hH, eval_sub, h0, F_eval_zero, eval_C] at this
    simpa using this.symm
  have : H = 0 := by
    rw [hb, map_zero, zero_mul, sub_zero, ha, map_zero] at hHc
    exact hHc
  exact sub_eq_zero.mp this

/-- The zero `λ = (3 - √5)/2` of (3.32). -/
noncomputable def lam : ℝ := (3 - Real.sqrt 5) / 2

/-- The other zero `(3 + √5)/2` of `x² - 3x + 1`. -/
noncomputable def mu : ℝ := (3 + Real.sqrt 5) / 2

theorem sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem quad_eq (x : ℝ) : x ^ 2 - 3 * x + 1 = (x - lam) * (x - mu) := by
  unfold lam mu
  linear_combination (1 / 4 : ℝ) * sqrt5_sq

theorem one_lt_sqrt5 : 1 < Real.sqrt 5 := by
  nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]

theorem sqrt5_lt_three : Real.sqrt 5 < 3 := by
  nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]

theorem lam_pos : 0 < lam := by
  unfold lam; linarith [sqrt5_lt_three]

theorem lam_lt_one : lam < 1 := by
  unfold lam; linarith [one_lt_sqrt5]

theorem one_lt_mu : 1 < mu := by
  unfold mu; linarith [Real.sqrt_nonneg 5]

/-- Step 4: the only zero of `F` in `(0, 1)` is `λ = (3 - √5)/2`. -/
theorem F_eval_eq_zero_iff {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : F.eval x = 0 ↔ x = lam := by
  rw [F_eval, quad_eq]
  constructor
  · intro h
    have hx1 : 1 - x ≠ 0 := by linarith
    have hmu : x - mu ≠ 0 := by linarith [one_lt_mu]
    have hx : x ≠ 0 := h0.ne'
    have : x - lam = 0 := by
      by_contra hl
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) hx1)
        (pow_ne_zero 2 (mul_ne_zero hl hmu)) h
    linarith
  · intro h
    rw [h, sub_self]
    ring

/-- `F = (X - λ)² R` with `R(λ) ≠ 0`. -/
theorem F_eq_mul :
    F = (X - C lam) ^ 2 * (C (90 * 461999 * 2327 * 356 * 52) * X * (1 - X) * (X - C mu) ^ 2) := by
  refine Polynomial.funext fun x => ?_
  rw [F_eval, quad_eq]
  simp
  ring

/-- Step 4: the zero `λ` of `F` has multiplicity two. -/
theorem rootMultiplicity_F : F.rootMultiplicity lam = 2 := by
  have hF : F ≠ 0 := by
    intro h
    have := congrArg (eval (1 / 2)) h
    rw [F_eval, eval_zero] at this
    norm_num at this
  rw [F_eq_mul] at hF ⊢
  rw [rootMultiplicity_mul hF, rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero]
  simp only [IsRoot, eval_mul, eval_C, eval_X, eval_sub, eval_one, eval_pow]
  have h1 : 1 - lam ≠ 0 := by linarith [lam_lt_one]
  have h2 : lam - mu ≠ 0 := by linarith [lam_lt_one, one_lt_mu]
  have h3 : lam ≠ 0 := lam_pos.ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h3) h1) (pow_ne_zero 2 h2)

/-- The part JLY1: Lemma 3.10 of arXiv:2608.19301 v1, for the data of Set-up 3.9. The polynomial
`F` of (3.30) satisfies (3.29) and is the only polynomial that does, `S = -135/29`,
`F(1) = 0`, `F'(1) = -p(1)`, and the only zero of `F` in `(0, 1)` is `(3 - √5)/2`, of
multiplicity two. -/
theorem jly1 :
    (derivative (derivative F) = 2 * q - C Sbar * p ∧ F.eval 0 = 0 ∧
        (derivative F).eval 0 = p.eval 0) ∧
      (∀ G : ℝ[X], derivative (derivative G) = 2 * q - C Sbar * p → G.eval 0 = 0 →
        (derivative G).eval 0 = p.eval 0 → G = F) ∧
      Sbar = -135 / 29 ∧ F.eval 1 = 0 ∧ (derivative F).eval 1 = -p.eval 1 ∧
      (∀ x : ℝ, 0 < x → x < 1 → (F.eval x = 0 ↔ x = (3 - Real.sqrt 5) / 2)) ∧
      F.rootMultiplicity ((3 - Real.sqrt 5) / 2) = 2 :=
  ⟨⟨F_ode, F_eval_zero, derivative_F_eval_zero⟩, eq_F_of_ode, Sbar_eq, F_eval_one,
    derivative_F_eval_one, fun _ h0 h1 => F_eval_eq_zero_iff h0 h1, rootMultiplicity_F⟩

end MinimalModel.LiuBoundary
