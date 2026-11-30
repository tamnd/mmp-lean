/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import MinimalModel.ForMathlib.WeierstrassDivision

/-!
# Fidelity: Weierstrass division and preparation for convergent power series

Checks F2 and F3 of spec 06.3 for `MinimalModel/ForMathlib/WeierstrassDivision.lean`, in the ring `ℂ{z, w}` of convergent power series in two variables, with `z = X 0` and `w = X 1`. This is the second step of route A to the noetherian local rings of complex spaces. It does not state S59 `KahlerThreefoldMMP`.

* F2: `w - z` is regular of order one in `w` (`isRegularOfOrder_w_sub_z`), and the Weierstrass division of `w` by `w - z` has quotient `1` and remainder `z` (`div_w_by_w_sub_z`). The series `(1 + w) (w - z)` is regular of order one in `w`, and its Weierstrass preparation has unit `1 + w` and Weierstrass polynomial `w - z` (`weierstrass_one_add_w_mul`).
* F3: `z` is not regular of any order in `w` (`not_isRegularOfOrder_z`), and `w` is not `q z + r` with `r` of degree zero in `w` (`not_div_w_by_z`). So the hypothesis of regularity is needed.
-/

open MvPowerSeries

noncomputable section

namespace MinimalModel

/-- The variable `z` of `ℂ{z, w}`. -/
abbrev zVar : MvPowerSeries (Fin 2) ℂ := X 0

/-- The variable `w` of `ℂ{z, w}`. -/
abbrev wVar : MvPowerSeries (Fin 2) ℂ := X 1

theorem coeff_single_one_zVar (k : ℕ) : coeff (Finsupp.single 1 k) zVar = 0 := by
  rw [coeff_X, ite_eq_right]
  intro h
  have := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
  simp at this

/-- F2: `w - z` is regular of order one in `w`. -/
theorem isRegularOfOrder_w_sub_z : IsRegularOfOrder 1 1 (wVar - zVar) := by
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [Nat.lt_one_iff.mp hk, map_sub, coeff_single_one_zVar, coeff_X, ite_eq_right]
    · simp
    · intro h
      have := congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
      simp at this
  · rw [map_sub, coeff_single_one_zVar, coeff_X, ite_eq_left rfl]
    simp

/-- The variable `z` as an element of the ring `ℂ{z, w}`. -/
abbrev zConv : ConvergentPowerSeries (Fin 2) ℂ := ConvergentPowerSeries.X 0

/-- The variable `w` as an element of the ring `ℂ{z, w}`. -/
abbrev wConv : ConvergentPowerSeries (Fin 2) ℂ := ConvergentPowerSeries.X 1

/-- F2: the Weierstrass division of `w` by `w - z` in `ℂ{z, w}` has quotient `1` and remainder `z`. -/
theorem div_w_by_w_sub_z (q r : ConvergentPowerSeries (Fin 2) ℂ)
    (hr : ∀ m, 1 ≤ m 1 → coeff m (r : MvPowerSeries (Fin 2) ℂ) = 0)
    (h : wConv = q * (wConv - zConv) + r) :
    q = 1 ∧ r = zConv := by
  have hu := ConvergentPowerSeries.existsUnique_div (g := wConv - zConv) isRegularOfOrder_w_sub_z
    wConv
  have h1 := hu.unique (y₁ := (q, r)) ⟨hr, h⟩ (y₂ := (1, zConv))
    ⟨fun m hm => by
      change coeff m zVar = 0
      rw [coeff_X, ite_eq_right]
      rintro rfl
      simp at hm, by ring⟩
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

/-- F2: `(1 + w) (w - z)` is regular of order one in `w`. -/
theorem isRegularOfOrder_one_add_w_mul :
    IsRegularOfOrder 1 1 ((1 + wVar) * (wVar - zVar)) := by
  have he : (1 + wVar) * (wVar - zVar) = wVar - zVar + wVar ^ 2 - X 1 * X 0 := by ring
  have hXX : (X 1 * X 0 : MvPowerSeries (Fin 2) ℂ) =
      monomial (Finsupp.single 1 1 + Finsupp.single 0 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [he, map_sub, map_add, isRegularOfOrder_w_sub_z.1 k hk, hXX, coeff_monomial, coeff_X_pow,
      Nat.lt_one_iff.mp hk]
    simp [Finsupp.ext_iff, Fin.forall_fin_two]
  · rw [he, map_sub, map_add, hXX, coeff_monomial, coeff_X_pow]
    have h1 := isRegularOfOrder_w_sub_z.2
    simp only [map_sub, coeff_single_one_zVar, sub_zero] at h1 ⊢
    simp [Finsupp.ext_iff, Fin.forall_fin_two]

/-- F2: the Weierstrass preparation of `(1 + w) (w - z)` has unit `1 + w` and Weierstrass polynomial `w - z`. -/
theorem weierstrass_one_add_w_mul (v r : MvPowerSeries (Fin 2) ℂ) (hv : IsConvergent v)
    (hv0 : constantCoeff v ≠ 0) (hrd : ∀ m, 1 ≤ m 1 → coeff m r = 0)
    (h : (1 + wVar) * (wVar - zVar) = v * (X 1 ^ 1 - r)) :
    v = 1 + wVar ∧ r = zVar := by
  have hgc : IsConvergent ((1 + wVar) * (wVar - zVar)) :=
    (isConvergent_one.add (isConvergent_X 1)).mul ((isConvergent_X 1).add (isConvergent_X 0).neg)
  refine isRegularOfOrder_one_add_w_mul.weierstrass_unique hgc hv hv0 hrd h
    (isConvergent_one.add (isConvergent_X 1)) (by simp) (fun m hm => ?_) (by ring)
  rw [coeff_X, ite_eq_right]
  rintro rfl
  simp at hm

/-- F3: `z` is not regular of any order in `w`. -/
theorem not_isRegularOfOrder_z (d : ℕ) : ¬ IsRegularOfOrder 1 d zVar :=
  fun h => h.2 (coeff_single_one_zVar d)

/-- F3: `w` is not `q z + r` with `r` of degree zero in `w`, so Weierstrass division by `z` in the variable `w` fails. -/
theorem not_div_w_by_z (q r : MvPowerSeries (Fin 2) ℂ) (hr : ∀ m, 1 ≤ m 1 → coeff m r = 0) :
    wVar ≠ q * zVar + r := by
  intro h
  have h1 := congrArg (coeff (Finsupp.single 1 1)) h
  rw [map_add, hr _ (by simp), add_zero, zVar, X, coeff_mul_monomial, ite_eq_right, coeff_X,
    ite_eq_left rfl] at h1
  · exact one_ne_zero h1
  · intro hle
    have := Finsupp.single_le_iff.mp hle
    simp at this

end MinimalModel
