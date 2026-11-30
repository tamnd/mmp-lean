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
* `StrictPlurisubharmonicOn.mono`: a strictly plurisubharmonic function on `U` is strictly plurisubharmonic on each open subset of `U`.
* `leviForm_comp_clm`: the Levi form is invariant under a complex linear change of variables.
* `leviForm_comp`: the chain rule for the Levi form under a holomorphic map `g`. The Levi form of `f ∘ g` at `x` on `v` is the Levi form of `f` at `g x` on `Dg(x) v`.
* `StrictPlurisubharmonicOn.comp`, `PluriharmonicOn.comp`: the pullback of a strictly plurisubharmonic function by a holomorphic immersion is strictly plurisubharmonic, and the pullback of a pluriharmonic function by a holomorphic map is pluriharmonic.
* `strictPlurisubharmonicOn_comp_iff`: strict plurisubharmonicity is invariant under biholomorphisms.
* `StrictPlurisubharmonicOn.of_forall_nhds`, `PluriharmonicOn.of_forall_nhds`: the two classes are local properties.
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

/-- A strictly plurisubharmonic function on `U` is strictly plurisubharmonic on each open subset of `U`. -/
theorem StrictPlurisubharmonicOn.mono {f : E → ℝ} {U V : Set E} (hf : StrictPlurisubharmonicOn f U)
    (hV : IsOpen V) (hVU : V ⊆ U) : StrictPlurisubharmonicOn f V :=
  ⟨hV, hf.2.1.mono hVU, fun x hx => hf.2.2 x (hVU hx)⟩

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

section Holomorphic

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The chain rule for the Levi form under a holomorphic map: for `g` complex differentiable of class `C²` at `x` and `f` of class `C²` at `g x`, the Levi form of `f ∘ g` at `x` on `v` is the Levi form of `f` at `g x` on `Dg(x) v`. The second derivative of `g` does not appear, because it is complex bilinear. -/
theorem leviForm_comp {g : E → G} {f : G → ℝ} {x : E} (hg : ContDiffAt ℂ 2 g x)
    (hf : ContDiffAt ℝ 2 f (g x)) (v : E) :
    leviForm (f ∘ g) x v = leviForm f (g x) (fderiv ℂ g x v) := by
  let Dg : E → (E →L[ℝ] G) := fun y => (fderiv ℂ g y).restrictScalars ℝ
  have hgd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y :=
    (hg.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have hfd : ∀ᶠ y in 𝓝 (g x), DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have h1 : fderiv ℝ (f ∘ g) =ᶠ[𝓝 x] fun y => (fderiv ℝ f (g y)).comp (Dg y) := by
    filter_upwards [hgd, hg.continuousAt.preimage_mem_nhds hfd] with y hy hy'
    rw [fderiv_comp y hy' (hy.restrictScalars ℝ), hy.fderiv_restrictScalars ℝ]
  have hgx : HasFDerivAt g (Dg x) x := hgd.self_of_nhds.hasFDerivAt.restrictScalars ℝ
  have hDf : DifferentiableAt ℝ (fderiv ℝ f) (g x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD2 : DifferentiableAt ℂ (fderiv ℂ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hc : HasFDerivAt (fun y => fderiv ℝ f (g y)) ((fderiv ℝ (fderiv ℝ f) (g x)).comp (Dg x)) x :=
    hDf.hasFDerivAt.comp x hgx
  have hd : HasFDerivAt Dg ((ContinuousLinearMap.restrictScalarsL ℂ E G ℝ ℝ).comp
      ((fderiv ℂ (fderiv ℂ g) x).restrictScalars ℝ)) x :=
    (ContinuousLinearMap.restrictScalarsL ℂ E G ℝ ℝ).hasFDerivAt.comp x
      (hD2.hasFDerivAt.restrictScalars ℝ)
  have h2 := h1.fderiv_eq.trans (hc.clm_comp hd).fderiv
  have hI : ∀ w : G, Complex.I • Complex.I • w = -w := fun w => by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  simp only [leviForm, h2]
  simp [Dg, hI]
  ring

/-- The pullback of a strictly plurisubharmonic function by a holomorphic immersion is strictly plurisubharmonic. -/
theorem StrictPlurisubharmonicOn.comp {f : G → ℝ} {V : Set G} {g : E → G} {U : Set E}
    (hf : StrictPlurisubharmonicOn f V) (hU : IsOpen U) (hg : ContDiffOn ℂ ∞ g U)
    (hmaps : Set.MapsTo g U V) (hinj : ∀ x ∈ U, Function.Injective (fderiv ℂ g x)) :
    StrictPlurisubharmonicOn (f ∘ g) U := by
  refine ⟨hU, hf.2.1.comp (hg.restrict_scalars ℝ) hmaps, fun x hx v hv => ?_⟩
  rw [leviForm_comp ((hg.contDiffAt (hU.mem_nhds hx)).of_le (by simp))
    (hf.2.1.contDiffAt_two_of_isOpen hf.1 (hmaps hx))]
  exact hf.2.2 _ (hmaps hx) _ fun h => hv (hinj x hx (h.trans (map_zero _).symm))

/-- The pullback of a pluriharmonic function by a holomorphic map is pluriharmonic. -/
theorem PluriharmonicOn.comp {f : G → ℝ} {V : Set G} {g : E → G} {U : Set E}
    (hf : PluriharmonicOn f V) (hU : IsOpen U) (hg : ContDiffOn ℂ ∞ g U)
    (hmaps : Set.MapsTo g U V) : PluriharmonicOn (f ∘ g) U := by
  refine ⟨hU, hf.2.1.comp (hg.restrict_scalars ℝ) hmaps, fun x hx v => ?_⟩
  rw [leviForm_comp ((hg.contDiffAt (hU.mem_nhds hx)).of_le (by simp))
    (hf.2.1.contDiffAt_two_of_isOpen hf.1 (hmaps hx))]
  exact hf.2.2 _ (hmaps hx) _

/-- A map with a differentiable left inverse near `x` has an injective derivative at `x`. -/
theorem injective_fderiv_of_leftInvOn {g : E → G} {h : G → E} {U : Set E} (hU : IsOpen U) {x : E}
    (hx : x ∈ U) (hg : DifferentiableAt ℂ g x) (hh : DifferentiableAt ℂ h (g x))
    (hhg : ∀ y ∈ U, h (g y) = y) : Function.Injective (fderiv ℂ g x) := by
  have h1 : fderiv ℂ (h ∘ g) x = ContinuousLinearMap.id ℂ E := by
    change fderiv ℂ (fun y => h (g y)) x = _
    rw [(Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hhg).fderiv_eq, fderiv_fun_id]
  rw [fderiv_comp x hh hg] at h1
  intro v w hvw
  have := congrArg (fderiv ℂ h (g x)) hvw
  simpa using congr($h1 v).symm.trans (this.trans congr($h1 w))

/-- Strict plurisubharmonicity is invariant under biholomorphisms: if `g : U → V` and `h : V → U` are holomorphic and inverse to each other, then `f ∘ g` is strictly plurisubharmonic on `U` if and only if `f` is strictly plurisubharmonic on `V`. -/
theorem strictPlurisubharmonicOn_comp_iff {f : G → ℝ} {U : Set E} {V : Set G} {g : E → G}
    {h : G → E} (hU : IsOpen U) (hV : IsOpen V) (hg : ContDiffOn ℂ ∞ g U) (hh : ContDiffOn ℂ ∞ h V)
    (hgU : Set.MapsTo g U V) (hhV : Set.MapsTo h V U) (hhg : ∀ x ∈ U, h (g x) = x)
    (hgh : ∀ y ∈ V, g (h y) = y) :
    StrictPlurisubharmonicOn (f ∘ g) U ↔ StrictPlurisubharmonicOn f V := by
  have hgd : ∀ x ∈ U, DifferentiableAt ℂ g x := fun x hx =>
    (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hhd : ∀ y ∈ V, DifferentiableAt ℂ h y := fun y hy =>
    (hh.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
  constructor
  · intro hf
    refine (hf.comp hV hh hhV fun y hy => injective_fderiv_of_leftInvOn hV hy (hhd y hy)
      (hgd _ (hhV hy)) hgh).congr fun y hy => ?_
    simp [hgh y hy]
  · intro hf
    exact hf.comp hU hg hgU fun x hx => injective_fderiv_of_leftInvOn hU hx (hgd x hx)
      (hhd _ (hgU hx)) hhg

/-- Strict plurisubharmonicity is a local property: a function that is strictly plurisubharmonic on an open neighbourhood of each point of the open set `U` is strictly plurisubharmonic on `U`. -/
theorem StrictPlurisubharmonicOn.of_forall_nhds {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (h : ∀ x ∈ U, ∃ N, IsOpen N ∧ x ∈ N ∧ StrictPlurisubharmonicOn f N) :
    StrictPlurisubharmonicOn f U := by
  refine ⟨hU, contDiffOn_of_locally_contDiffOn fun x hx => ?_, fun x hx v hv => ?_⟩
  · obtain ⟨N, hN, hxN, hf⟩ := h x hx
    exact ⟨N, hN, hxN, hf.2.1.mono Set.inter_subset_right⟩
  · obtain ⟨N, -, hxN, hf⟩ := h x hx
    exact hf.2.2 x hxN v hv

/-- Pluriharmonicity is a local property: a function that is pluriharmonic on an open neighbourhood of each point of the open set `U` is pluriharmonic on `U`. -/
theorem PluriharmonicOn.of_forall_nhds {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (h : ∀ x ∈ U, ∃ N, IsOpen N ∧ x ∈ N ∧ PluriharmonicOn f N) : PluriharmonicOn f U := by
  refine ⟨hU, contDiffOn_of_locally_contDiffOn fun x hx => ?_, fun x hx v => ?_⟩
  · obtain ⟨N, hN, hxN, hf⟩ := h x hx
    exact ⟨N, hN, hxN, hf.2.1.mono Set.inter_subset_right⟩
  · obtain ⟨N, -, hxN, hf⟩ := h x hx
    exact hf.2.2 x hxN v

end Holomorphic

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
