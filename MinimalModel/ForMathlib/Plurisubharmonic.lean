/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Topology.Semicontinuity.Defs
import MinimalModel.ForMathlib.LeviForm

/-!
# Plurisubharmonic functions

Let `E` be a normed space over `ℂ`. This file gives two classes of plurisubharmonic functions on an open set `U` of `E`. Mathlib has no plurisubharmonic functions yet.

* `PlurisubharmonicOn f U`, for `f : E → ℝ`: the set `U` is open, `f` is of class `C^∞` on `U`, and the Levi form of `f` is positive semidefinite at each point of `U`. So `i ∂∂̄f ≥ 0` on `U`. This is the class of the weights of smooth metrics with semipositive curvature.
* `PlurisubharmonicOnEReal f U`, for `f : E → EReal`: the set `U` is open, `f` is upper semicontinuous on `U`, `f` does not take the value `⊤` on `U`, and `f` has the sub-mean value property on each closed complex disc `{a + ζ b | ‖ζ‖ ≤ 1}` in `U`. This is the class of all plurisubharmonic functions with values in `[-∞, ∞)` (Demailly, Complex analytic and differential geometry, Chapter I, Definition 5.1). It is the class of the weights of singular metrics with positive curvature current.

The sub-mean value property says `f a ≤ (1 / 2π) ∫ f (a + e^{iθ} b) dθ`. The function `f` can take the value `-∞`, and Mathlib has no integral of functions with values in `EReal`. So the property is asked through continuous majorants: for each continuous function `g : ℂ → ℝ` with `f (a + ζ b) ≤ g ζ` on the unit circle, `f a` is at most the circle average of `g` (`Real.circleAverage g 0 1`). For an upper semicontinuous `f`, the integral of `f` on the circle is the infimum of the integrals of these majorants, by monotone convergence. So the two forms of the property are the same, but this file does not prove this.

The main results are:

* `StrictPlurisubharmonicOn.plurisubharmonicOn`, `PluriharmonicOn.plurisubharmonicOn`: strictly plurisubharmonic and pluriharmonic functions are plurisubharmonic.
* `leviForm_const_smul`, `PlurisubharmonicOn.const_smul`: the Levi form is homogeneous, so a nonnegative multiple of a plurisubharmonic function is plurisubharmonic.
* `PlurisubharmonicOn.mono`, `PlurisubharmonicOnEReal.mono`: the two classes restrict to open subsets.
* `plurisubharmonicOnEReal_const`: the constant functions, `⊥` included, are plurisubharmonic.
* `not_plurisubharmonicOn_neg_norm_sq`, `not_plurisubharmonicOnEReal_neg_norm_sq`: the function `-‖z‖²` is not plurisubharmonic in either sense.

These are general facts that are not in Mathlib. They can go upstream.
-/

open scoped ContDiff Topology

noncomputable section

namespace MinimalModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The function `f` is a plurisubharmonic function of class `C^∞` on the open set `U`: its Levi form is positive semidefinite at each point of `U`, so `i ∂∂̄f ≥ 0` on `U`. -/
def PlurisubharmonicOn (f : E → ℝ) (U : Set E) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ ∞ f U ∧ ∀ x ∈ U, ∀ v, 0 ≤ leviForm f x v

/-- The function `f`, with values in `[-∞, ∞]`, is plurisubharmonic on the open set `U`. It is upper semicontinuous on `U`, it does not take the value `⊤` on `U`, and it has the sub-mean value property on each closed complex disc in `U`. Let the disc `{a + ζ b | ‖ζ‖ ≤ 1}` lie in `U`, and let `g : ℂ → ℝ` be a continuous function with `f (a + ζ b) ≤ g ζ` for `‖ζ‖ = 1`. Then `f a` is at most the average of `g` on the unit circle. -/
def PlurisubharmonicOnEReal (f : E → EReal) (U : Set E) : Prop :=
  IsOpen U ∧ UpperSemicontinuousOn f U ∧ (∀ x ∈ U, f x ≠ ⊤) ∧
    ∀ a b : E, (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a + ζ • b ∈ U) → ∀ g : ℂ → ℝ, Continuous g →
      (∀ ζ : ℂ, ‖ζ‖ = 1 → f (a + ζ • b) ≤ g ζ) → f a ≤ (Real.circleAverage g 0 1 : ℝ)

/-- The Levi form is homogeneous: the Levi form of `c • f` is `c` times the Levi form of `f`. -/
theorem leviForm_const_smul (c : ℝ) (f : E → ℝ) (x v : E) :
    leviForm (c • f) x v = c * leviForm f x v := by
  have h1 : fderiv ℝ (c • f) = c • fderiv ℝ f := fderiv_const_smul_field c
  have h2 : fderiv ℝ (c • fderiv ℝ f) = c • fderiv ℝ (fderiv ℝ f) :=
    fderiv_const_smul_field (F := E →L[ℝ] ℝ) c
  simp only [leviForm, h1, h2, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul]
  ring

/-- A strictly plurisubharmonic function is plurisubharmonic. -/
theorem StrictPlurisubharmonicOn.plurisubharmonicOn {f : E → ℝ} {U : Set E}
    (hf : StrictPlurisubharmonicOn f U) : PlurisubharmonicOn f U := by
  refine ⟨hf.1, hf.2.1, fun x hx v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp [leviForm]
  · exact (hf.2.2 x hx v hv).le

/-- A pluriharmonic function is plurisubharmonic. -/
theorem PluriharmonicOn.plurisubharmonicOn {f : E → ℝ} {U : Set E} (hf : PluriharmonicOn f U) :
    PlurisubharmonicOn f U :=
  ⟨hf.1, hf.2.1, fun x hx v => (hf.2.2 x hx v).ge⟩

/-- A nonnegative multiple of a plurisubharmonic function is plurisubharmonic. -/
theorem PlurisubharmonicOn.const_smul {f : E → ℝ} {U : Set E} (hf : PlurisubharmonicOn f U)
    {c : ℝ} (hc : 0 ≤ c) : PlurisubharmonicOn (c • f) U :=
  ⟨hf.1, hf.2.1.const_smul c, fun x hx v => by
    rw [leviForm_const_smul]
    exact mul_nonneg hc (hf.2.2 x hx v)⟩

/-- A plurisubharmonic function on `U` is plurisubharmonic on each open subset of `U`. -/
theorem PlurisubharmonicOn.mono {f : E → ℝ} {U V : Set E} (hf : PlurisubharmonicOn f U)
    (hV : IsOpen V) (hVU : V ⊆ U) : PlurisubharmonicOn f V :=
  ⟨hV, hf.2.1.mono hVU, fun x hx v => hf.2.2 x (hVU hx) v⟩

/-- A plurisubharmonic function on `U`, with values in `[-∞, ∞]`, is plurisubharmonic on each open subset of `U`. -/
theorem PlurisubharmonicOnEReal.mono {f : E → EReal} {U V : Set E}
    (hf : PlurisubharmonicOnEReal f U) (hV : IsOpen V) (hVU : V ⊆ U) :
    PlurisubharmonicOnEReal f V :=
  ⟨hV, hf.2.1.mono hVU, fun x hx => hf.2.2.1 x (hVU hx),
    fun a b hab g hg hfg => hf.2.2.2 a b (fun ζ hζ => hVU (hab ζ hζ)) g hg hfg⟩

/-- A constant function that is not `⊤` is plurisubharmonic on each open set. This includes the constant `⊥`, the function `-∞`. -/
theorem plurisubharmonicOnEReal_const {c : EReal} (hc : c ≠ ⊤) {U : Set E} (hU : IsOpen U) :
    PlurisubharmonicOnEReal (fun _ : E => c) U := by
  refine ⟨hU, upperSemicontinuousOn_const, fun _ _ => hc, fun a b _ g hg hfg => ?_⟩
  induction c using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd rfl hc
  | coe c =>
    have h1 : ∀ ζ : ℂ, ‖ζ‖ = 1 → c ≤ g ζ := fun ζ hζ => EReal.coe_le_coe_iff.1 (hfg ζ hζ)
    have h2 : Real.circleAverage (fun _ : ℂ => c) 0 1 ≤ Real.circleAverage g 0 1 :=
      Real.circleAverage_mono (circleIntegrable_const c 0 1) hg.continuousOn.circleIntegrable'
        fun ζ hζ => h1 ζ (by simpa using hζ)
    rw [Real.circleAverage_const] at h2
    exact EReal.coe_le_coe_iff.2 h2

/-- When `E` is not zero, the function `-‖z‖²` is not plurisubharmonic of class `C^∞` on a nonempty set. -/
theorem not_plurisubharmonicOn_neg_norm_sq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [Nontrivial F] {U : Set F} (hU : U.Nonempty) :
    ¬ PlurisubharmonicOn (fun z : F => -‖z‖ ^ 2) U := by
  rintro ⟨-, -, h⟩
  obtain ⟨x, hx⟩ := hU
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have h1 := h x hx v
  have h2 : (fun z : F => -‖z‖ ^ 2) = (-1 : ℝ) • fun z : F => ‖z‖ ^ 2 := by
    ext z
    simp
  rw [h2, leviForm_const_smul, leviForm_norm_sq] at h1
  have := norm_pos_iff.mpr hv
  nlinarith

/-- The function `-|z|²` on `ℂ` is not plurisubharmonic on `ℂ` in the sense of `PlurisubharmonicOnEReal`: it is `0` at the centre of the unit circle and `-1` on the circle. -/
theorem not_plurisubharmonicOnEReal_neg_norm_sq :
    ¬ PlurisubharmonicOnEReal (fun z : ℂ => ((-‖z‖ ^ 2 : ℝ) : EReal)) Set.univ := by
  rintro ⟨-, -, -, h⟩
  have h1 := h 0 1 (fun _ _ => Set.mem_univ _) (fun _ => -1) continuous_const fun ζ hζ => by
    simp [hζ]
  rw [Real.circleAverage_const] at h1
  have h2 := EReal.coe_le_coe_iff.1 h1
  norm_num at h2

end MinimalModel
