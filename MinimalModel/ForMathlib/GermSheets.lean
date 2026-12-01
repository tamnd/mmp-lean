/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import MinimalModel.ForMathlib.GermCover

/-!
# The sheets of a prime germ

Let `p` be a prime of the convergent power series over `ℂ` in the variables `Fin d ⊕ ι`, in normal
position for the projection to the first `d` variables. This file proves steps B3 and B4 of the
local parametrization of the germ of `V(p)` and assembles B1–B4 (`exists_localParametrization`).

* **B3** (`exists_analyticAt_sheet`): over a point `y` with `δ(y) ≠ 0`, the representative `V` is
  near each of its points the graph of an analytic map. The sheet through `(y, w)` is
  `w j = H j (y', ψ(y')) / δ(y')` for an analytic root `ψ` of `Q(y', ·)` through `u(w)`. The root
  comes from the implicit function theorem for the one equation `Q(y', t) = 0` in the one unknown
  `t ∈ ℂ` (`exists_analyticAt_eq_iff`, from Mathlib's `ContDiffAt.implicitFunction` at `ω`),
  whose `t`-derivative is nonzero because `Q(y, ·)` is separable. This is the one-variable analytic
  implicit function theorem; no implicit function theorem in several unknowns is used.
* **B4** (`mem_closure_setOf_sumAt_ne_zero`): the part of `V` over `δ ≠ 0` is dense in `V`. At a
  point `z₀ = (y₀, w₀)` whose fibre is separated by the primitive element, the roots of `Q(y, ·)`
  depend continuously on `y` (`Polynomial.exists_root_norm_sub_pow_le`), so for `y` near `y₀`
  with `δ(y) ≠ 0` there is a root `t` near `u(w₀)`; by properness its sheet point is near `z₀`.
  One primitive element need not separate every fibre, so we take finitely many primitive elements
  on the moment curve (`exists_finset_forall_injOn`) such that every set of at most
  `∏ j, deg (Qs j)` points, a bound for the fibres, is separated by one of them, and one covering
  for all of them (`exists_localCovering_family`).
-/

open Polynomial Filter Topology
open scoped ContDiff

noncomputable section

namespace ConvergentPowerSeries

section OneVariable

/-- The analytic implicit function theorem for one equation `F(x, t) = 0` in one unknown `t ∈ ℂ`:
if `F` is analytic at `u` and its derivative in `t` there is nonzero, then near `u` the level set
of `F` through `u` is the graph of an analytic function `ψ`. This is Mathlib's
`ContDiffAt.implicitFunction` at smoothness `ω`, whose implicit function is analytic. -/
theorem exists_analyticAt_eq_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F : E × ℂ → ℂ} {u : E × ℂ} (hF : AnalyticAt ℂ F u) {a : ℂ} (ha : a ≠ 0)
    (hd : HasDerivAt (fun t => F (u.1, t)) a u.2) :
    ∃ ψ : E → ℂ, AnalyticAt ℂ ψ u.1 ∧ ψ u.1 = u.2 ∧
      ∀ᶠ v in 𝓝 u, F v = F u ↔ ψ v.1 = v.2 := by
  have cdf : ContDiffAt ℂ ω F u := hF.contDiffAt
  have hL : fderiv ℂ F u ∘L ContinuousLinearMap.inr ℂ E ℂ = a • ContinuousLinearMap.id ℂ ℂ := by
    have h1 : HasDerivAt (fun t => F (u.1, t))
        ((fderiv ℂ F u ∘L ContinuousLinearMap.inr ℂ E ℂ) 1) u.2 := by
      have hc := hasFDerivAt_prodMk_right (𝕜 := ℂ) u.1 u.2
      have hF' : HasFDerivAt F (fderiv ℂ F u) (u.1, u.2) := hF.differentiableAt.hasFDerivAt
      exact (hF'.comp u.2 hc).hasDerivAt
    refine ContinuousLinearMap.ext_ring ?_
    rw [h1.unique hd]
    simp
  have if₂ : (fderiv ℂ F u ∘L ContinuousLinearMap.inr ℂ E ℂ).IsInvertible := by
    rw [hL]
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := a⁻¹ • ContinuousLinearMap.id ℂ ℂ) ?_ ?_ <;>
    · ext
      simp [ha]
  have pn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨cdf.implicitFunction pn if₂, (cdf.contDiffAt_implicitFunction pn if₂).analyticAt,
    cdf.implicitFunction_apply_self pn if₂, cdf.eventually_apply_eq_iff_implicitFunction pn if₂⟩

/-- A product of `card s` factors of norm at least `r` has norm at least `r ^ card s`. -/
theorem _root_.Multiset.pow_card_le_prod_norm_sub (s : Multiset ℂ) (t₀ : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ s, r ≤ ‖t₀ - x‖) :
    r ^ Multiset.card s ≤ ‖(s.map fun x => t₀ - x).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ, mul_comm]
    exact mul_le_mul (h x (Multiset.mem_cons_self x s))
      (ih fun y hy => h y (Multiset.mem_cons_of_mem hy)) (by positivity) (norm_nonneg _)

/-- Continuity of the roots: a monic polynomial of positive degree `b` over `ℂ` has a root `t` with
`‖t₀ - t‖ ^ b ≤ ‖P(t₀)‖`. -/
theorem _root_.Polynomial.exists_root_norm_sub_pow_le {P : ℂ[X]} (hP : P.Monic)
    (hdeg : 0 < P.natDegree) (t₀ : ℂ) :
    ∃ t, P.eval t = 0 ∧ ‖t₀ - t‖ ^ P.natDegree ≤ ‖P.eval t₀‖ := by
  have hcard : Multiset.card P.roots = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hne : P.roots ≠ 0 := by
    intro h
    rw [h, Multiset.card_zero] at hcard
    omega
  obtain ⟨t, ht, hmin⟩ := Multiset.exists_min_image (fun x => ‖t₀ - x‖) hne
  refine ⟨t, (mem_roots hP.ne_zero).mp ht, ?_⟩
  have heq : P.eval t₀ = (P.roots.map fun x => t₀ - x).prod := by
    conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP hcard]
    rw [eval_multiset_prod, Multiset.map_map]
    simp
  rw [heq, ← hcard]
  exact Multiset.pow_card_le_prod_norm_sub _ _ (norm_nonneg _) hmin

end OneVariable

section FiberAnalytic

open MvPowerSeries (sumAt)

variable {σ 𝕜 : Type*} [Fintype σ] [NontriviallyNormedField 𝕜]

/-- The value of a fibre polynomial is analytic in the point and the variable together, where the
sums of the coefficients are analytic. -/
theorem analyticAt_eval_fiberPoly {P : (ConvergentPowerSeries σ 𝕜)[X]} {y : σ → 𝕜}
    (h : ∀ n, AnalyticAt 𝕜 (sumAt (P.coeff n : MvPowerSeries σ 𝕜)) y) (t : 𝕜) :
    AnalyticAt 𝕜 (fun x : (σ → 𝕜) × 𝕜 => (fiberPoly P x.1).eval x.2) (y, t) := by
  have heq : (fun x : (σ → 𝕜) × 𝕜 => (fiberPoly P x.1).eval x.2) =
      ∑ n ∈ Finset.range (P.natDegree + 1),
        fun x : (σ → 𝕜) × 𝕜 => sumAt (P.coeff n : MvPowerSeries σ 𝕜) x.1 * x.2 ^ n := by
    funext x
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_fiberPoly_le P x.1)), Finset.sum_apply]
    simp only [coeff_fiberPoly]
  rw [heq]
  refine Finset.analyticAt_sum _ fun n _ => ?_
  have h1 : AnalyticAt 𝕜 (fun x : (σ → 𝕜) × 𝕜 => sumAt (P.coeff n : MvPowerSeries σ 𝕜) x.1)
      (y, t) := AnalyticAt.comp (g := sumAt (P.coeff n : MvPowerSeries σ 𝕜)) (h n) analyticAt_fst
  exact h1.mul (analyticAt_snd.pow n)

/-- The value of a fibre polynomial at a fixed `t` is analytic in the point. -/
theorem analyticAt_eval_fiberPoly_left {P : (ConvergentPowerSeries σ 𝕜)[X]} {y : σ → 𝕜}
    (h : ∀ n, AnalyticAt 𝕜 (sumAt (P.coeff n : MvPowerSeries σ 𝕜)) y) (t : 𝕜) :
    AnalyticAt 𝕜 (fun y' => (fiberPoly P y').eval t) y :=
  (analyticAt_eval_fiberPoly h t).comp₂ analyticAt_id analyticAt_const

end FiberAnalytic

section MomentCurve

variable {𝕜 : Type*} [Field 𝕜] {ι : Type*} [Fintype ι]

/-- The polynomial `∑ j, v j * X ^ e j` of a vector `v`, for the numbering `e` of `ι`. -/
def momentPoly (v : ι → 𝕜) : 𝕜[X] :=
  ∑ j, Polynomial.C (v j) * Polynomial.X ^ (Fintype.equivFin ι j : ℕ)

theorem eval_momentPoly (v : ι → 𝕜) (a : 𝕜) :
    (momentPoly v).eval a = ∑ j, a ^ (Fintype.equivFin ι j : ℕ) * v j := by
  simp [momentPoly, eval_finsetSum, mul_comm]

theorem momentPoly_ne_zero {v : ι → 𝕜} (hv : v ≠ 0) : momentPoly v ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  intro h
  have := congrArg (coeff · (Fintype.equivFin ι j : ℕ)) h
  simp only [momentPoly, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single j (fun j' _ hj' => ite_eq_right fun h' =>
    hj' ((Fintype.equivFin ι).injective (Fin.ext h')).symm) (by simp), ite_eq_left rfl] at this
  exact hj this

theorem card_roots_momentPoly_le (v : ι → 𝕜) :
    Multiset.card (momentPoly v).roots ≤ Fintype.card ι := by
  refine (card_roots' _).trans ?_
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
  exact (Fintype.equivFin ι j).isLt.le

/-- A point of the moment curve `a ↦ (a ^ e j)_j`. -/
def momentPoint (a : 𝕜) : ι → 𝕜 := fun j => a ^ (Fintype.equivFin ι j : ℕ)

theorem sum_momentPoint_mul (a : 𝕜) (v : ι → 𝕜) :
    ∑ j, momentPoint a j * v j = (momentPoly v).eval a := by
  rw [eval_momentPoly]
  rfl

/-- A proper subspace lies in the kernel of the linear form of a nonzero vector. -/
theorem _root_.Submodule.exists_ne_zero_forall_sum_mul_eq_zero {W : Submodule 𝕜 (ι → 𝕜)}
    (hW : W ≠ ⊤) : ∃ v : ι → 𝕜, v ≠ 0 ∧ ∀ c ∈ W, ∑ j, c j * v j = 0 := by
  classical
  obtain ⟨f, hf, hle⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hW)
  have hfc : ∀ c : ι → 𝕜, f c = ∑ j, c j * f (Pi.single j 1) := fun c => by
    conv_lhs => rw [pi_eq_sum_univ c]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    ext j'
    simp [Pi.single_apply, eq_comm]
  refine ⟨fun j => f (Pi.single j 1), fun h => hf ?_, fun c hc => ?_⟩
  · refine LinearMap.ext fun c => ?_
    rw [hfc]
    simp [congrFun h]
  · rw [← hfc]
    exact hle hc

variable [Infinite 𝕜]

/-- Finitely many linear forms that avoid finitely many proper subspaces and separate each set of
at most `N` points: forms on the moment curve. -/
theorem exists_finset_forall_injOn {B : Set (Submodule 𝕜 (ι → 𝕜))} (hB : B.Finite)
    (hBtop : ∀ W ∈ B, W ≠ ⊤) (N : ℕ) :
    ∃ S : Finset (ι → 𝕜), S.Nonempty ∧ (∀ c ∈ S, ∀ W ∈ B, c ∉ W) ∧
      ∀ F : Finset (ι → 𝕜), F.card ≤ N →
        ∃ c ∈ S, Set.InjOn (fun w : ι → 𝕜 => ∑ j, c j * w j) F := by
  classical
  choose! v hv0 hvW using fun W hW => Submodule.exists_ne_zero_forall_sum_mul_eq_zero (hBtop W hW)
  set bad : Finset 𝕜 := hB.toFinset.biUnion fun W => (momentPoly (v W)).roots.toFinset
  obtain ⟨S₀, hS₀, hcard⟩ :=
    (Set.Finite.infinite_compl (bad : Set 𝕜).toFinite).exists_subset_card_eq
      (N ^ 2 * Fintype.card ι + 1)
  have hroot : ∀ {u : ι → 𝕜} {a : 𝕜}, u ≠ 0 → ∑ j, momentPoint a j * u j = 0 →
      a ∈ (momentPoly u).roots.toFinset := fun hu h => by
    rw [Multiset.mem_toFinset, mem_roots (momentPoly_ne_zero hu), IsRoot.def,
      ← sum_momentPoint_mul]
    exact h
  refine ⟨S₀.image momentPoint, ?_, ?_, fun F hF => ?_⟩
  · rw [Finset.image_nonempty, ← Finset.card_pos, hcard]
    omega
  · simp only [Finset.mem_image]
    rintro _ ⟨a, ha, rfl⟩ W hW hmem
    refine hS₀ ha (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨W, hB.mem_toFinset.mpr hW, ?_⟩))
    exact hroot (hv0 W hW) (by simpa [mul_comm] using hvW W hW _ hmem)
  · set badF : Finset 𝕜 := ((F ×ˢ F).filter fun x => x.1 ≠ x.2).biUnion
      fun x => (momentPoly (x.1 - x.2)).roots.toFinset
    have hlt : badF.card < S₀.card := by
      rw [hcard]
      refine Nat.lt_succ_of_le ((Finset.card_biUnion_le).trans ?_)
      refine (Finset.sum_le_card_nsmul _ _ _ fun x _ =>
        (Multiset.toFinset_card_le _).trans (card_roots_momentPoly_le _)).trans ?_
      rw [smul_eq_mul]
      refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
      rw [Finset.card_product, ← sq]
      exact Nat.pow_le_pow_left hF 2
    obtain ⟨a, haS, hab⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨momentPoint a, Finset.mem_image_of_mem _ haS, fun w hw w' hw' h => ?_⟩
    by_contra hne
    refine hab (Finset.mem_biUnion.mpr ⟨(w, w'), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hw, hw'⟩, hne⟩, hroot (sub_ne_zero.mpr hne) ?_⟩)
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h

end MomentCurve

section Sheets

open MvPowerSeries (sumAt)

variable {d : ℕ} {ι : Type*} [Fintype ι] {c : ι → ℂ} {δ : ConvergentPowerSeries (Fin d) ℂ}
  {Q : (ConvergentPowerSeries (Fin d) ℂ)[X]} {H Qs : ι → (ConvergentPowerSeries (Fin d) ℂ)[X]}
  {U : Set (Fin d → ℂ)} {V : Set (Fin d ⊕ ι → ℂ)}

/-- **B3.** Over a point `y` with `δ(y) ≠ 0`, the representative `V` is near each of its points
`(y, w)` the graph of an analytic map `φ`: the sheet formula `φ j = H j (·, ψ) / δ` at an analytic
root `ψ` of `Q(·, ψ) = 0` through `u(w)`. The root `ψ` comes from the implicit function theorem
for the single equation `Q(y', t) = 0` in the one unknown `t`, whose derivative in `t` does not
vanish since `Q(y, ·)` is separable. -/
theorem exists_analyticAt_sheet (hU : IsOpen U) (hVM : V ⊆ modelSet c δ Q H Qs)
    (hδ : AnalyticOnNhd ℂ (sumAt (δ : MvPowerSeries (Fin d) ℂ)) U)
    (hQa : ∀ y ∈ U, ∀ n, AnalyticAt ℂ (sumAt (Q.coeff n : MvPowerSeries (Fin d) ℂ)) y)
    (hHa : ∀ y ∈ U, ∀ j n, AnalyticAt ℂ (sumAt ((H j).coeff n : MvPowerSeries (Fin d) ℂ)) y)
    (hsep : ∀ y ∈ U, sumAt (δ : MvPowerSeries (Fin d) ℂ) y ≠ 0 → (fiberPoly Q y).Separable)
    (hkey : ∀ y ∈ U, sumAt (δ : MvPowerSeries (Fin d) ℂ) y ≠ 0 → ∀ t,
      (fiberPoly Q y).eval t = 0 →
      Sum.elim y (fun j => (fiberPoly (H j) y).eval t / sumAt (δ : MvPowerSeries (Fin d) ℂ) y) ∈
        V ∧
      uval c (fun j => (fiberPoly (H j) y).eval t / sumAt (δ : MvPowerSeries (Fin d) ℂ) y) = t)
    {y : Fin d → ℂ} (hy : y ∈ U) (hδy : sumAt (δ : MvPowerSeries (Fin d) ℂ) y ≠ 0)
    {w : ι → ℂ} (hyw : Sum.elim y w ∈ V) :
    ∃ φ : (Fin d → ℂ) → ι → ℂ, AnalyticAt ℂ φ y ∧ φ y = w ∧
      ∀ᶠ z in 𝓝 (Sum.elim y w), z ∈ V ↔ z ∘ Sum.inr = φ (z ∘ Sum.inl) := by
  set δf := sumAt (δ : MvPowerSeries (Fin d) ℂ) with hδf
  set t₀ := uval c w
  obtain ⟨h1, h2, -⟩ := hVM hyw
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr] at h1 h2
  set F : (Fin d → ℂ) × ℂ → ℂ := fun x => (fiberPoly Q x.1).eval x.2 with hFdef
  have hF : AnalyticAt ℂ F (y, t₀) := analyticAt_eval_fiberPoly (hQa y hy) t₀
  have hd : HasDerivAt (fun t => F ((y, t₀).1, t)) ((derivative (fiberPoly Q y)).eval t₀)
      (y, t₀).2 := Polynomial.hasDerivAt (fiberPoly Q y) t₀
  have ha : (derivative (fiberPoly Q y)).eval t₀ ≠ 0 := by
    have := (hsep y hy hδy).aeval_derivative_ne_zero (x := t₀) (by rwa [coe_aeval_eq_eval])
    rwa [coe_aeval_eq_eval] at this
  obtain ⟨ψ, hψa, hψ0, hψ⟩ := exists_analyticAt_eq_iff hF ha hd
  have h1' : F (y, t₀) = 0 := h1
  replace hψ0 : ψ y = t₀ := hψ0
  rw [h1'] at hψ
  set φ : (Fin d → ℂ) → ι → ℂ := fun y' j => (fiberPoly (H j) y').eval (ψ y') / δf y' with hφ
  have hφy : φ y = w := by
    funext j
    simp only [hφ, hψ0]
    rw [div_eq_iff hδy, mul_comm]
    exact (h2 j).symm
  refine ⟨φ, analyticAt_pi_iff.mpr fun j =>
    (((analyticAt_eval_fiberPoly (hHa y hy j) (ψ y)).comp₂ analyticAt_id hψa).div
      (hδ y hy) hδy), hφy, ?_⟩
  -- the facts near `y`
  have hroot : ∀ᶠ y' in 𝓝 y, (fiberPoly Q y').eval (ψ y') = 0 := by
    have hcy : Tendsto (fun y' => (y', ψ y')) (𝓝 y) (𝓝 (y, t₀)) := by
      rw [← hψ0]
      exact (continuousAt_id.prodMk hψa.continuousAt).tendsto
    filter_upwards [hcy.eventually hψ] with y' hy'
    exact hy'.mpr rfl
  have hyU : ∀ᶠ y' in 𝓝 y, y' ∈ U ∧ δf y' ≠ 0 ∧ (fiberPoly Q y').eval (ψ y') = 0 :=
    (hU.eventually_mem hy).and (((hδ y hy).continuousAt.eventually_ne hδy).and hroot)
  -- pulled back to `ℂ^d × ℂ^ι`
  have hinl : Continuous fun z : Fin d ⊕ ι → ℂ => z ∘ Sum.inl :=
    continuous_pi fun i => continuous_apply _
  have hπ : Continuous fun z : Fin d ⊕ ι → ℂ => (z ∘ Sum.inl, uval c (z ∘ Sum.inr)) :=
    hinl.prodMk (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply _))
  have e1 : ∀ᶠ z in 𝓝 (Sum.elim y w), F (z ∘ Sum.inl, uval c (z ∘ Sum.inr)) = 0 ↔
      ψ (z ∘ Sum.inl) = uval c (z ∘ Sum.inr) := by
    refine (hπ.tendsto (Sum.elim y w)).eventually (p := fun v => F v = 0 ↔ ψ v.1 = v.2) ?_
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr]
    exact hψ
  have e2 : ∀ᶠ z in 𝓝 (Sum.elim y w), z ∘ Sum.inl ∈ U ∧ δf (z ∘ Sum.inl) ≠ 0 ∧
      (fiberPoly Q (z ∘ Sum.inl)).eval (ψ (z ∘ Sum.inl)) = 0 := by
    refine (hinl.tendsto (Sum.elim y w)).eventually
      (p := fun y' => y' ∈ U ∧ δf y' ≠ 0 ∧ (fiberPoly Q y').eval (ψ y') = 0) ?_
    rw [Sum.elim_comp_inl]
    exact hyU
  filter_upwards [e1, e2] with z hz1 hz2
  obtain ⟨hzU, hzδ, hzr⟩ := hz2
  constructor
  · intro hz
    obtain ⟨m1, m2, -⟩ := hVM hz
    have hψz := hz1.mp m1
    funext j
    simp only [hφ, Function.comp_apply, hψz]
    rw [eq_div_iff hzδ, mul_comm]
    exact m2 j
  · intro hz
    have hmem := (hkey _ hzU hzδ _ hzr).1
    rw [← Sum.elim_comp_inl_inr z, hz]
    exact hmem

/-- **B4** at one point. Let `z₀ ∈ V` be a point at which the primitive element `c` separates the
fibre. Then `z₀` is a limit of points of `V` over points where both `δ` and a second nonvanishing
function `δ₀` are nonzero. Near the root `t₀ = u(z₀)` of `Q(y₀, ·)`, the polynomial `Q(y, ·)` has a
root `t` for `y` near `y₀` (continuity of the roots), and the sheet point over `(y, t)` is near
`z₀`: by properness, the points of `V` over `y` near `y₀` with `u` near `t₀` are near the only such
point `z₀` of the fibre over `y₀`. -/
theorem mem_closure_setOf_sumAt_ne_zero {δ₀ : ConvergentPowerSeries (Fin d) ℂ} (hU : IsOpen U)
    (hVU : ∀ z ∈ V, z ∘ Sum.inl ∈ U)
    (hproper : ∀ K ⊆ U, IsCompact K → IsCompact {z ∈ V | z ∘ Sum.inl ∈ K})
    (hfin : ∀ y ∈ U, {w : ι → ℂ | Sum.elim y w ∈ V}.Finite)
    (hVM : V ⊆ modelSet c δ Q H Qs) (hQm : Q.Monic) (hdeg : 0 < Q.natDegree)
    (hδ : AnalyticOnNhd ℂ (sumAt (δ : MvPowerSeries (Fin d) ℂ)) U)
    (hfreq : ∀ y ∈ U, ¬ ∀ᶠ y' in 𝓝 y, sumAt (δ : MvPowerSeries (Fin d) ℂ) y' = 0)
    (hQa : ∀ y ∈ U, ∀ n, AnalyticAt ℂ (sumAt (Q.coeff n : MvPowerSeries (Fin d) ℂ)) y)
    (hkey : ∀ y ∈ U, sumAt (δ : MvPowerSeries (Fin d) ℂ) y ≠ 0 → ∀ t,
      (fiberPoly Q y).eval t = 0 →
      Sum.elim y (fun j => (fiberPoly (H j) y).eval t / sumAt (δ : MvPowerSeries (Fin d) ℂ) y) ∈
        V ∧
      uval c (fun j => (fiberPoly (H j) y).eval t / sumAt (δ : MvPowerSeries (Fin d) ℂ) y) = t)
    (hfreq₀ : ∀ y ∈ U, ¬ ∀ᶠ y' in 𝓝 y, sumAt (δ₀ : MvPowerSeries (Fin d) ℂ) y' = 0)
    {z₀ : Fin d ⊕ ι → ℂ} (hz₀ : z₀ ∈ V)
    (hinj : Set.InjOn (uval c) {w : ι → ℂ | Sum.elim (z₀ ∘ Sum.inl) w ∈ V}) :
    z₀ ∈ closure {z ∈ V | sumAt (δ₀ : MvPowerSeries (Fin d) ℂ) (z ∘ Sum.inl) ≠ 0} := by
  set δf := sumAt (δ : MvPowerSeries (Fin d) ℂ) with hδf
  set y₀ := z₀ ∘ Sum.inl
  set w₀ := z₀ ∘ Sum.inr
  set t₀ := uval c w₀
  have hz₀e : Sum.elim y₀ w₀ = z₀ := Sum.elim_comp_inl_inr z₀
  have hy₀ : y₀ ∈ U := hVU z₀ hz₀
  have ht₀ : (fiberPoly Q y₀).eval t₀ = 0 := (hVM hz₀).1
  have hw₀ : Sum.elim y₀ w₀ ∈ V := hz₀e ▸ hz₀
  -- `t₀` is away from the values of `u` at the other points of the fibre
  obtain ⟨η, hη, hηF⟩ : ∃ η > 0, ∀ w, Sum.elim y₀ w ∈ V → ‖uval c w - t₀‖ < η → w = w₀ := by
    have hT : IsClosed (uval c '' ({w | Sum.elim y₀ w ∈ V} \ {w₀})) :=
      (((hfin y₀ hy₀).subset Set.sdiff_subset).image _).isClosed
    have ht : t₀ ∉ uval c '' ({w | Sum.elim y₀ w ∈ V} \ {w₀}) := by
      rintro ⟨w, ⟨hw, hne⟩, hwt⟩
      exact hne (hinj hw hw₀ hwt)
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hT.isOpen_compl t₀ ht
    refine ⟨η, hη, fun w hw hwη => by_contra fun hne => hball ?_ ⟨w, ⟨hw, hne⟩, rfl⟩⟩
    rw [Metric.mem_ball, dist_eq_norm]
    exact hwη
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- properness: the points over `y` near `y₀` with `u` near `t₀` are near `z₀`
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hy₀)
  have hinl : Continuous fun z : Fin d ⊕ ι → ℂ => z ∘ Sum.inl :=
    continuous_pi fun i => continuous_apply _
  have hu : Continuous fun z : Fin d ⊕ ι → ℂ => uval c (z ∘ Sum.inr) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply _)
  set C := {z ∈ V | z ∘ Sum.inl ∈ Metric.closedBall y₀ r₀} ∩
    {z | ‖uval c (z ∘ Sum.inr) - t₀‖ ≤ η / 2 ∧ ε ≤ dist z z₀}
  have hC : IsCompact C := (hproper _ hr₀U (isCompact_closedBall _ _)).inter_right
    ((isClosed_le (hu.sub continuous_const).norm continuous_const).inter
      (isClosed_le continuous_const (continuous_id.dist continuous_const)))
  obtain ⟨m, hm, hmC⟩ := hC.exists_forall_le' (f := fun z => dist (z ∘ Sum.inl) y₀)
    (hinl.dist continuous_const).continuousOn (a := 0) (by
      rintro z ⟨⟨hzV, -⟩, hzη, hzε⟩
      refine dist_pos.mpr fun hzy => ?_
      have hw : Sum.elim y₀ (z ∘ Sum.inr) ∈ V := by
        rw [← hzy, Sum.elim_comp_inl_inr]
        exact hzV
      have hzw := hηF _ hw (by linarith)
      have hzz : z = z₀ := by rw [← Sum.elim_comp_inl_inr z, ← hz₀e, hzy, hzw]
      rw [hzz, dist_self] at hzε
      linarith)
  -- a point `y` near `y₀` where `δ`, `δ₀` do not vanish and `Q(y, t₀)` is small
  have hκ : 0 < (η / 2) ^ Q.natDegree := by positivity
  have hsmall : ∀ᶠ y in 𝓝 y₀, ‖(fiberPoly Q y).eval t₀‖ < (η / 2) ^ Q.natDegree := by
    filter_upwards [(analyticAt_eval_fiberPoly_left (hQa y₀ hy₀) t₀).continuousAt.eventually
      (Metric.ball_mem_nhds _ hκ)] with y hy
    rwa [dist_eq_norm, ht₀, sub_zero] at hy
  obtain ⟨ρ, hρ, hB⟩ := Metric.mem_nhds_iff.mp (hsmall.and (hU.eventually_mem hy₀))
  set s := min (min ρ m) r₀
  have hs : 0 < s := lt_min (lt_min hρ hm) hr₀
  obtain ⟨y₁, hδ₁, hy₁⟩ :=
    ((Filter.not_eventually.mp (hfreq y₀ hy₀)).and_eventually (Metric.ball_mem_nhds y₀ hs)).exists
  have hsρ : Metric.ball y₀ s ⊆ Metric.ball y₀ ρ :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hy₁U : y₁ ∈ U := (hB (hsρ hy₁)).2
  obtain ⟨y, hδ₀y, hyB, hδy⟩ := ((Filter.not_eventually.mp (hfreq₀ y₁ hy₁U)).and_eventually
    ((Metric.isOpen_ball.eventually_mem hy₁).and
      ((hδ y₁ hy₁U).continuousAt.eventually_ne hδ₁))).exists
  obtain ⟨hyQ, hyU⟩ := hB (hsρ hyB)
  -- a root `t` of `Q(y, ·)` near `t₀`, and its sheet point
  obtain ⟨t, ht, htle⟩ := exists_root_norm_sub_pow_le (monic_fiberPoly hQm y)
    (by rwa [natDegree_fiberPoly hQm]) t₀
  rw [natDegree_fiberPoly hQm] at htle
  have htη : ‖t₀ - t‖ < η / 2 :=
    lt_of_pow_lt_pow_left₀ _ (by positivity) (htle.trans_lt hyQ)
  obtain ⟨hzV, hzu⟩ := hkey y hyU hδy t ht
  refine ⟨_, ⟨hzV, by rwa [Sum.elim_comp_inl]⟩, ?_⟩
  by_contra hfar
  have hzC := hmC _ ⟨⟨hzV, ?_⟩, ?_, ?_⟩
  · rw [Sum.elim_comp_inl] at hzC
    have : dist y y₀ < s := hyB
    have : s ≤ m := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  · rw [Sum.elim_comp_inl, Metric.mem_closedBall]
    exact ((Metric.mem_ball.mp hyB).trans_le (min_le_right _ _)).le
  · rw [Sum.elim_comp_inr, hzu, norm_sub_rev]
    exact htη.le
  · rw [dist_comm]
    exact not_lt.mp hfar

end Sheets

section Parametrization

open MvPowerSeries (sumAt)

variable {d : ℕ} {ι : Type*} [Fintype ι] {p : Ideal (ConvergentPowerSeries (Fin d ⊕ ι) ℂ)}

/-- A representative of the germ of `V(p)`, for `p ≠ ⊤`, contains the origin: the generators of
`p` vanish there. -/
theorem IsGermRep.zero_mem {U : Set (Fin d → ℂ)} {W : Set (ι → ℂ)} {V : Set (Fin d ⊕ ι → ℂ)}
    (h : IsGermRep p U W V) (hp : p ≠ ⊤) (hU : 0 ∈ U) (hW : 0 ∈ W) :
    (0 : Fin d ⊕ ι → ℂ) ∈ V := by
  obtain ⟨k, g, hg, -, rfl⟩ := h
  refine ⟨hU, hW, fun i => ?_⟩
  have hgi : g i ∈ IsLocalRing.maximalIdeal _ :=
    IsLocalRing.le_maximalIdeal hp (hg ▸ Ideal.subset_span ⟨i, rfl⟩)
  rw [MvPowerSeries.sumAt_zero_right]
  exact (mem_maximalIdeal_iff _).mp hgi

variable [DecidableEq ι] [p.IsPrime]

/-- **Local parametrization (B1–B4).** Let `p` be a prime of the convergent power series in
`Fin d ⊕ ι` in normal position. Then there are a primitive element `u = ∑ j, c j * X (inr j)` with
its Weierstrass minimal polynomial `Q` and discriminant multiple `δ` (A4), a connected open
neighbourhood `U` of `0` in `ℂ^d`, an open neighbourhood `W` of `0` in `ℂ^ι` and a representative
`V` of the germ of `V(p)` in `U × W` such that:

* the sum of `δ` is analytic on `U` and not identically zero there;
* B1: the projection `V → U` is proper and its fibres over `U` are finite and nonempty;
* B2: over `y ∈ U` with `δ(y) ≠ 0`, the fibre consists of the `deg Q` points
  `w j = H j (y, t) / δ(y)`, for the roots `t` of `Q(y, ·)`;
* B3: over `y ∈ U` with `δ(y) ≠ 0`, `V` is near each of its points the graph of an analytic map
  of `y`, so a complex submanifold of dimension `d`;
* B4: the part of `V` over `δ ≠ 0` is dense in `V`.

For B4, the primitive elements are taken from a finite family (`exists_finset_forall_injOn`) such
that each fibre is separated by one of them, with one covering for the whole family
(`exists_localCovering_family`). A point of `V` is then a limit of points over `δ ≠ 0` by
`mem_closure_setOf_sumAt_ne_zero` for a primitive element that separates its fibre. -/
theorem exists_localParametrization
    (hN : IsNoetherNormalization p (renameMatrix (Sum.inl : Fin d → Fin d ⊕ ι))) :
    ∃ (c : ι → ℂ) (Q : (ConvergentPowerSeries (Fin d) ℂ)[X]) (δ : ConvergentPowerSeries (Fin d) ℂ)
      (H : ι → (ConvergentPowerSeries (Fin d) ℂ)[X]) (U : Set (Fin d → ℂ)) (W : Set (ι → ℂ))
      (V : Set (Fin d ⊕ ι → ℂ)),
      Q.IsDistinguishedAt (IsLocalRing.maximalIdeal _) ∧ Irreducible Q ∧
      (∀ G, evalInl (linearForm (Sum.elim 0 c)) G ∈ p ↔ Q ∣ G) ∧ δ ≠ 0 ∧
      (∀ j, rename Sum.inl δ * X (Sum.inr j) - evalInl (linearForm (Sum.elim 0 c)) (H j) ∈ p) ∧
      IsOpen U ∧ 0 ∈ U ∧ IsConnected U ∧ IsOpen W ∧ 0 ∈ W ∧ IsGermRep p U W V ∧
      AnalyticOnNhd ℂ (sumAt (δ : MvPowerSeries (Fin d) ℂ)) U ∧
      (∃ y ∈ U, sumAt (δ : MvPowerSeries (Fin d) ℂ) y ≠ 0) ∧
      (∀ K ⊆ U, IsCompact K → IsCompact {z ∈ V | z ∘ Sum.inl ∈ K}) ∧
      (∀ y ∈ U, {w : ι → ℂ | Sum.elim y w ∈ V}.Finite ∧
        {w : ι → ℂ | Sum.elim y w ∈ V}.Nonempty) ∧
      (∀ y ∈ U, sumAt (δ : MvPowerSeries (Fin d) ℂ) y ≠ 0 →
        {w : ι → ℂ | Sum.elim y w ∈ V} =
          (fun t j => (fiberPoly (H j) y).eval t / sumAt (δ : MvPowerSeries (Fin d) ℂ) y) ''
            {t | (fiberPoly Q y).eval t = 0} ∧
        {w : ι → ℂ | Sum.elim y w ∈ V}.ncard = Q.natDegree) ∧
      (∀ y ∈ U, sumAt (δ : MvPowerSeries (Fin d) ℂ) y ≠ 0 → ∀ w, Sum.elim y w ∈ V →
        ∃ φ : (Fin d → ℂ) → ι → ℂ, AnalyticAt ℂ φ y ∧ φ y = w ∧
          ∀ᶠ z in 𝓝 (Sum.elim y w), z ∈ V ↔ z ∘ Sum.inr = φ (z ∘ Sum.inl)) ∧
      V ⊆ closure {z ∈ V | sumAt (δ : MvPowerSeries (Fin d) ℂ) (z ∘ Sum.inl) ≠ 0} := by
  classical
  obtain ⟨Bad, hBfin, hBtop, hBad⟩ := exists_finite_submodule_primitive_discr hN
  choose Qs hQs _ hQsp using fun j => exists_isDistinguishedAt_mem hN j
  obtain ⟨S, hSne, hSB, hSinj⟩ := exists_finset_forall_injOn hBfin hBtop (∏ j, (Qs j).natDegree)
  choose Q δ hQd hirr hQ hδ0 _ hsep hH' using fun a : S => hBad a.1 (hSB a.1 a.2)
  choose H hH using hH'
  have : IsNoetherianRing (ConvergentPowerSeries (Fin d ⊕ ι) ℂ) := isNoetherianRing _
  obtain ⟨k, g, hg⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian p)
  have : Nonempty S := hSne.coe_sort
  obtain ⟨U, W, V, hU, hU0, hUc, hW, hW0, hrep, hproper, hfin, hA⟩ :=
    exists_localCovering_family (A := S) hg hQs hQsp (c := fun a => a.1) hQd hirr hQ hδ0 hsep hH
  have hVU : ∀ z ∈ V, z ∘ Sum.inl ∈ U := by
    obtain ⟨_, _, _, _, hV⟩ := hrep
    rw [hV]
    exact fun z hz => hz.1
  obtain ⟨a₀⟩ := this
  obtain ⟨hδU, hfreq, hQa, hHa, hsepU, hVM, keyB, hfib⟩ := hA a₀
  -- each fibre has at most `∏ j, deg (Qs j)` points
  have hcard : ∀ y (hy : y ∈ U), (hfin y hy).1.toFinset.card ≤ ∏ j, (Qs j).natDegree := by
    intro y hy
    calc _ ≤ (Fintype.piFinset fun j => (fiberPoly (Qs j) y).roots.toFinset).card := by
          refine Finset.card_le_card fun w hw => ?_
          have hw' : Sum.elim y w ∈ V := (hfin y hy).1.mem_toFinset.mp hw
          rw [Fintype.mem_piFinset]
          intro j
          have h := (hVM hw').2.2 j
          simp only [Sum.elim_comp_inl, Sum.elim_inr] at h
          rw [Multiset.mem_toFinset, mem_roots (monic_fiberPoly (hQs j).monic y).ne_zero]
          exact h
      _ = ∏ j, ((fiberPoly (Qs j) y).roots.toFinset).card := Fintype.card_piFinset _
      _ ≤ ∏ j, (Qs j).natDegree := Finset.prod_le_prod fun j _ =>
          (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_fiberPoly_le _ _))
  refine ⟨a₀.1, Q a₀, δ a₀, H a₀, U, W, V, hQd a₀, hirr a₀, hQ a₀, hδ0 a₀, hH a₀, hU, hU0, hUc,
    hW, hW0, hrep, hδU, ?_, hproper, hfin, hfib, fun y hy hδy w hw =>
    exists_analyticAt_sheet hU hVM hδU hQa hHa hsepU keyB hy hδy hw, fun z₀ hz₀ => ?_⟩
  · by_contra h
    exact hfreq 0 hU0 (Filter.mem_of_superset (hU.mem_nhds hU0) fun y hy =>
      not_not.mp fun h' => h ⟨y, hy, h'⟩)
  -- B4: a primitive element of the family that separates the fibre of `z₀`
  have hy₀ := hVU z₀ hz₀
  obtain ⟨c, hcS, hinj⟩ := hSinj _ (hcard _ hy₀)
  obtain ⟨hδUa, hfreqa, hQaa, -, -, hVMa, keyBa, -⟩ := hA ⟨c, hcS⟩
  have hdeg : 0 < (Q ⟨c, hcS⟩).natDegree := natDegree_pos_iff_degree_pos.mpr
    ((hQd _).monic.degree_pos_of_not_isUnit (hirr _).not_isUnit)
  rw [Set.Finite.coe_toFinset] at hinj
  exact mem_closure_setOf_sumAt_ne_zero hU hVU hproper (fun y hy => (hfin y hy).1) hVMa
    (hQd _).monic hdeg hδUa hfreqa hQaa keyBa hfreq hz₀ hinj

end Parametrization

end ConvergentPowerSeries

end
