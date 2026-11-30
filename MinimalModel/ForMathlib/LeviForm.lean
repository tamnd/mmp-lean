/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The Levi form and plurisubharmonic functions

Let `E` be a normed space over `ℂ` and let `f : E → ℝ` be a function of class `C²`. This file gives the Levi form of `f` and two classes of functions that it defines. Mathlib has no plurisubharmonic functions yet.

* `leviForm f x v` is `D²f(x)(v, v) + D²f(x)(i v, i v)`, where `D²f` is the second derivative of `f` over `ℝ`, written with `fderiv`. In coordinates on `ℂⁿ` it is `4 ∑ (∂²f / ∂zⱼ ∂z̄ₖ)(x) vⱼ v̄ₖ`, the Hermitian form of `i ∂∂̄f` at `x` on the vector `v`, up to the factor `4`.
* `StrictPlurisubharmonicOn f U`: the set `U` is open, `f` is of class `C^∞` on `U`, and the Levi form of `f` is positive definite at each point of `U`. When `E` has finite dimension, this is a strictly plurisubharmonic `C^∞` function, and `i ∂∂̄f` is a Kähler form on `U`.
* `PluriharmonicOn f U`: the set `U` is open, `f` is of class `C^∞` on `U`, and the Levi form of `f` is zero at each point of `U`. The Levi form is the quadratic form of a Hermitian form, so this says `∂∂̄f = 0` on `U`. Locally this means that `f` is the real part of a holomorphic function.

The main results are:

* `leviForm_add`, `leviForm_sub`: the Levi form is additive on functions of class `C²` at the point.
* `PluriharmonicOn.leviForm_eq`: two functions whose difference is pluriharmonic have the same Levi form. So local potentials that differ by pluriharmonic functions give one form `i ∂∂̄f`.
* `StrictPlurisubharmonicOn.add_pluriharmonicOn`: a strictly plurisubharmonic function plus a pluriharmonic function is strictly plurisubharmonic.
* `leviForm_congr`, `StrictPlurisubharmonicOn.congr`, `PluriharmonicOn.congr`: the Levi form and the two classes depend only on the values of the function near the point or on the set.
* `leviForm_comp_clm`: the Levi form is invariant under a complex linear change of variables.
* `leviForm_norm_sq`, `strictPlurisubharmonicOn_norm_sq`: on a complex inner product space, the Levi form of `‖z‖²` is `4 ‖v‖²`, so `‖z‖²` is strictly plurisubharmonic. This is the flat potential of `ℂⁿ`.
* `strictPlurisubharmonicOn_norm_sq_comp`: for an injective complex linear map `L` into a complex inner product space, `‖L z‖²` is strictly plurisubharmonic.

These are general facts that are not in Mathlib. They can go upstream.
-/

open scoped ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Levi form of `f : E → ℝ` at `x` on the vector `v`: `D²f(x)(v, v) + D²f(x)(i v, i v)`, with the second derivative over `ℝ`. For `f` of class `C²` on `ℂⁿ` it is `4 ∑ (∂²f / ∂zⱼ ∂z̄ₖ)(x) vⱼ v̄ₖ`. -/
def leviForm (f : E → ℝ) (x v : E) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x v v + fderiv ℝ (fderiv ℝ f) x (Complex.I • v) (Complex.I • v)

/-- The function `f` is a strictly plurisubharmonic function of class `C^∞` on the open set `U`: its Levi form is positive definite at each point of `U`. -/
def StrictPlurisubharmonicOn (f : E → ℝ) (U : Set E) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ ∞ f U ∧ ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < leviForm f x v

/-- The function `f` is a pluriharmonic function of class `C^∞` on the open set `U`: its Levi form is zero at each point of `U`, so `∂∂̄f = 0` on `U`. -/
def PluriharmonicOn (f : E → ℝ) (U : Set E) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ ∞ f U ∧ ∀ x ∈ U, ∀ v, leviForm f x v = 0

/-- The second derivative of a sum of two functions of class `C²` at `x`, written with `fderiv`. -/
theorem fderiv_fderiv_add {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (fderiv ℝ (f + g)) x = fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x := by
  have hev : fderiv ℝ (f + g) =ᶠ[𝓝 x] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    exact fderiv_add (hfy.differentiableAt (by simp)) (hgy.differentiableAt (by simp))
  rw [hev.fderiv_eq]
  exact fderiv_add ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))

/-- The second derivative of a difference of two functions of class `C²` at `x`. -/
theorem fderiv_fderiv_sub {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (fderiv ℝ (f - g)) x = fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x := by
  have hev : fderiv ℝ (f - g) =ᶠ[𝓝 x] fderiv ℝ f - fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    exact fderiv_sub (hfy.differentiableAt (by simp)) (hgy.differentiableAt (by simp))
  rw [hev.fderiv_eq]
  exact fderiv_sub ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))

/-- The Levi form is additive on functions of class `C²` at the point. -/
theorem leviForm_add {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (v : E) : leviForm (f + g) x v = leviForm f x v + leviForm g x v := by
  simp only [leviForm, fderiv_fderiv_add hf hg, add_apply]
  ring

/-- The Levi form of a difference of two functions of class `C²` at the point. -/
theorem leviForm_sub {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (v : E) : leviForm (f - g) x v = leviForm f x v - leviForm g x v := by
  simp only [leviForm, fderiv_fderiv_sub hf hg, sub_apply]
  ring

/-- A function of class `C^∞` on an open set is of class `C²` at each point of the set. -/
theorem ContDiffOn.contDiffAt_two_of_isOpen {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {x : E} (hx : x ∈ U) : ContDiffAt ℝ 2 f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).of_le (by simp)

/-- Two functions of class `C^∞` on `U` whose difference is pluriharmonic on `U` have the same Levi form at each point of `U`. -/
theorem PluriharmonicOn.leviForm_eq {f g : E → ℝ} {U : Set E} (h : PluriharmonicOn (f - g) U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {x : E} (hx : x ∈ U) (v : E) :
    leviForm f x v = leviForm g x v := by
  have := h.2.2 x hx v
  rw [leviForm_sub (hf.contDiffAt_two_of_isOpen h.1 hx) (hg.contDiffAt_two_of_isOpen h.1 hx)] at this
  linarith

/-- A strictly plurisubharmonic function plus a pluriharmonic function is strictly plurisubharmonic. -/
theorem StrictPlurisubharmonicOn.add_pluriharmonicOn {f h : E → ℝ} {U : Set E}
    (hf : StrictPlurisubharmonicOn f U) (hh : PluriharmonicOn h U) :
    StrictPlurisubharmonicOn (f + h) U := by
  refine ⟨hf.1, hf.2.1.add hh.2.1, fun x hx v hv => ?_⟩
  rw [leviForm_add (hf.2.1.contDiffAt_two_of_isOpen hf.1 hx) (hh.2.1.contDiffAt_two_of_isOpen hf.1 hx),
    hh.2.2 x hx v, add_zero]
  exact hf.2.2 x hx v hv

/-- Two functions that agree near `x` have the same Levi form at `x`. -/
theorem leviForm_congr {f g : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] g) : leviForm f x = leviForm g x := by
  ext v
  simp only [leviForm, h.fderiv.fderiv_eq]

/-- A function that agrees on `U` with a strictly plurisubharmonic function on `U` is strictly plurisubharmonic on `U`. -/
theorem StrictPlurisubharmonicOn.congr {f g : E → ℝ} {U : Set E} (hf : StrictPlurisubharmonicOn f U)
    (h : Set.EqOn g f U) : StrictPlurisubharmonicOn g U := by
  refine ⟨hf.1, hf.2.1.congr h, fun x hx v hv => ?_⟩
  rw [leviForm_congr (Filter.eventuallyEq_of_mem (hf.1.mem_nhds hx) h)]
  exact hf.2.2 x hx v hv

/-- A function that agrees on `U` with a pluriharmonic function on `U` is pluriharmonic on `U`. -/
theorem PluriharmonicOn.congr {f g : E → ℝ} {U : Set E} (hf : PluriharmonicOn f U)
    (h : Set.EqOn g f U) : PluriharmonicOn g U := by
  refine ⟨hf.1, hf.2.1.congr h, fun x hx v => ?_⟩
  rw [leviForm_congr (Filter.eventuallyEq_of_mem (hf.1.mem_nhds hx) h)]
  exact hf.2.2 x hx v

/-- The Levi form of a constant function is zero. -/
@[simp]
theorem leviForm_const (c : ℝ) (x v : E) : leviForm (fun _ : E => c) x v = 0 := by
  simp [leviForm]

/-- A constant function is pluriharmonic on each open set. -/
theorem pluriharmonicOn_const (c : ℝ) {U : Set E} (hU : IsOpen U) :
    PluriharmonicOn (fun _ : E => c) U :=
  ⟨hU, contDiffOn_const, fun _ _ _ => leviForm_const c _ _⟩

/-- When `E` is not zero, a constant function is not strictly plurisubharmonic on a nonempty set. -/
theorem not_strictPlurisubharmonicOn_const [Nontrivial E] (c : ℝ) {U : Set E} (hU : U.Nonempty) :
    ¬ StrictPlurisubharmonicOn (fun _ : E => c) U := by
  rintro ⟨-, -, h⟩
  obtain ⟨x, hx⟩ := hU
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  simpa using h x hx v hv

section Linear

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The Levi form is invariant under a complex linear change of variables: the Levi form of `f ∘ L` at `x` on `v` is the Levi form of `f` at `L x` on `L v`. -/
theorem leviForm_comp_clm (L : E →L[ℂ] G) {f : G → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f (L x))
    (v : E) : leviForm (fun y => f (L y)) x v = leviForm f (L x) (L v) := by
  let Lr : E →L[ℝ] G := L.restrictScalars ℝ
  have hd : ∀ᶠ y in 𝓝 (L x), DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have h1 : fderiv ℝ (fun y => f (L y)) =ᶠ[𝓝 x] fun y => (fderiv ℝ f (Lr y)).comp Lr := by
    filter_upwards [Lr.continuous.continuousAt.preimage_mem_nhds hd] with y hy
    have := fderiv_comp (g := f) (f := Lr) y hy Lr.differentiableAt
    rw [Lr.fderiv] at this
    exact this
  let precomp : (G →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ E G ℝ).flip Lr
  have hDf : DifferentiableAt ℝ (fderiv ℝ f) (Lr x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h3 : HasFDerivAt (fun y => (fderiv ℝ f (Lr y)).comp Lr)
      (precomp.comp ((fderiv ℝ (fderiv ℝ f) (Lr x)).comp Lr)) x :=
    precomp.hasFDerivAt.comp x (hDf.hasFDerivAt.comp x Lr.hasFDerivAt)
  have h2 : fderiv ℝ (fderiv ℝ fun y => f (L y)) x =
      precomp.comp ((fderiv ℝ (fderiv ℝ f) (Lr x)).comp Lr) :=
    h1.fderiv_eq.trans h3.fderiv
  simp only [leviForm, h2]
  simp [precomp, Lr]

end Linear

section InnerProduct

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- On a complex inner product space, the Levi form of `‖z‖²` is `4 ‖v‖²`. -/
theorem leviForm_norm_sq (x v : F) : leviForm (fun z : F => ‖z‖ ^ 2) x v = 4 * ‖v‖ ^ 2 := by
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have h2 : fderiv ℝ (fderiv ℝ (fun z : F => ‖z‖ ^ 2)) x = 2 • innerSL ℝ (E := F) := by
    rw [fderiv_norm_sq]
    exact (2 • innerSL ℝ (E := F)).fderiv
  simp only [leviForm, h2, smul_apply]
  rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, norm_smul, Complex.norm_I, one_mul, nsmul_eq_mul]
  push_cast
  ring

/-- On a complex inner product space, `‖z‖²` is strictly plurisubharmonic on each open set. -/
theorem strictPlurisubharmonicOn_norm_sq {U : Set F} (hU : IsOpen U) :
    StrictPlurisubharmonicOn (fun z : F => ‖z‖ ^ 2) U := by
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  refine ⟨hU, (contDiff_norm_sq ℝ).contDiffOn, fun x _ v hv => ?_⟩
  rw [leviForm_norm_sq]
  have := norm_pos_iff.mpr hv
  positivity

/-- Let `L` be an injective complex linear map into a complex inner product space. Then `‖L z‖²` is strictly plurisubharmonic on each open set. -/
theorem strictPlurisubharmonicOn_norm_sq_comp (L : E →L[ℂ] F) (hL : Function.Injective L)
    {U : Set E} (hU : IsOpen U) : StrictPlurisubharmonicOn (fun z : E => ‖L z‖ ^ 2) U := by
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  refine ⟨hU, ((contDiff_norm_sq ℝ).comp (L.restrictScalars ℝ).contDiff).contDiffOn,
    fun x _ v hv => ?_⟩
  rw [leviForm_comp_clm L (f := fun z : F => ‖z‖ ^ 2) ((contDiff_norm_sq ℝ).contDiffAt),
    leviForm_norm_sq]
  have : L v ≠ 0 := fun h => hv (hL (h.trans (map_zero L).symm))
  have := norm_pos_iff.mpr this
  positivity

end InnerProduct
