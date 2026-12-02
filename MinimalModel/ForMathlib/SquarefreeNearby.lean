/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.GermNullstellensatz
import MinimalModel.ForMathlib.SquarefreeWeierstrass

/-!
# A squarefree series stays squarefree at the points near the origin

Let `f` be a squarefree convergent power series over a complete field `𝕜` of characteristic zero.
For each point `a` near the origin, the series of `f` at `a`, that is the series `g` with
`sumAt g v = sumAt f (a + v)` near `0`, is squarefree
(`ConvergentPowerSeries.eventually_squarefree_of_isTranslate`). This is the series form of step
P7e of the plan `docs/fidelity/S59-instance.md`: reducedness of a hypersurface is an open
condition. The ideal of the hypersurface at the nearby points comes in a later step.

* **The series at a point** (`ConvergentPowerSeries.IsTranslate`): `g` is the series of `f` at `a`.
  It is unique, it exists for `a` near the origin (`ConvergentPowerSeries.eventually_exists_isTranslate`),
  and for `a` near the origin it is compatible with sums and products. The series of a unit at `a`
  is a unit, and the series of a nonzero series at `a` is not zero, by the identity theorem.
* **Polynomials in `w`** (`ConvergentPowerSeries.eventually_isTranslate_evalOption`): write `O'`
  for the series in the variables `τ` and `w = X none`. Let `P` be a polynomial in `w` over `O'`
  and `a = (a', b)`. If the polynomial `R` over `O'` has at `v'` the fibre of `P` at `a' + v'`,
  then the series of `P` at `a` is the series of the polynomial `R(w + b)`.
* **Squarefree persists** (`ConvergentPowerSeries.eventually_squarefree_of_weierstrass`): write
  `f = u * P` with `P` a monic polynomial and `P * A + P' * B = δ` with `δ ≠ 0` in `O'`
  (`ConvergentPowerSeries.exists_squarefree_weierstrass_discr`). At `a` near the origin the series of
  `f` is `u_a * Q` with `Q = R(w + b)` monic, and `Q * α + Q' * β = δ_a` with `δ_a ≠ 0` the series of
  `δ` at `a'`. The fibres of `P'` are the derivatives of the fibres of `P`, so `Q'` is the series of
  `P'` at `a`. If `g * g` divides `Q`, then `g` divides `Q'`
  (`ConvergentPowerSeries.dvd_evalOption_derivative_of_mul_dvd`), so `g` divides `δ_a`, and so `g`
  is a unit (`ConvergentPowerSeries.eq_zero_of_dvd_rename_some`).
* **Any squarefree series**: after a renaming of the variables and a shear, a nonzero series is
  regular in `w`, and both changes of coordinates are linear near the origin
  (`ConvergentPowerSeries.eventually_squarefree_of_ringEquiv`).

This file does not state S59 `KahlerThreefoldMMP` (Höring-Peternell).
-/

open Filter Topology
open scoped Polynomial Matrix
open MvPowerSeries (sumAt sumTerm IsRegularOfOrder)
open Polynomial (derivative)

noncomputable section

namespace ConvergentPowerSeries

section Translate

variable {σ 𝕜 : Type*} [Fintype σ] [NontriviallyNormedField 𝕜]

/-- The series `g` is the series of `f` at the point `a`: near the origin, the sum of `g` at `v` is
the sum of `f` at `a + v`. -/
def IsTranslate (a : σ → 𝕜) (g f : ConvergentPowerSeries σ 𝕜) : Prop :=
  ∀ᶠ v in 𝓝 0, sumAt (g : MvPowerSeries σ 𝕜) v = sumAt (f : MvPowerSeries σ 𝕜) (a + v)

theorem isTranslate_zero_left (f : ConvergentPowerSeries σ 𝕜) : IsTranslate 0 f f :=
  Eventually.of_forall fun v => by rw [zero_add]

theorem isTranslate_zero (a : σ → 𝕜) : IsTranslate a 0 (0 : ConvergentPowerSeries σ 𝕜) :=
  Eventually.of_forall fun v => by simp [sumAt, sumTerm]

theorem isTranslate_one (a : σ → 𝕜) : IsTranslate a 1 (1 : ConvergentPowerSeries σ 𝕜) :=
  Eventually.of_forall fun v => by
    rw [OneMemClass.coe_one, MvPowerSeries.sumAt_one, MvPowerSeries.sumAt_one]

/-- A property that holds near the origin holds near `a + 0` for each `a` near the origin. -/
theorem _root_.Filter.Eventually.eventually_add {E : Type*} [TopologicalSpace E] [AddGroup E]
    [IsTopologicalAddGroup E] {p : E → Prop} (h : ∀ᶠ z in 𝓝 0, p z) :
    ∀ᶠ a in 𝓝 0, ∀ᶠ v in 𝓝 0, p (a + v) := by
  filter_upwards [h.eventually_nhds] with a ha
  have ht : Tendsto (fun v => a + v) (𝓝 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add (tendsto_id (x := 𝓝 (0 : E)))
  exact ht.eventually ha

variable [CompleteSpace 𝕜]

/-- The series of `f` at `a` is unique: the sum of a convergent power series near the origin
determines it. -/
theorem IsTranslate.unique {a : σ → 𝕜} {g g' f : ConvergentPowerSeries σ 𝕜}
    (h : IsTranslate a g f) (h' : IsTranslate a g' f) : g = g' :=
  sub_eq_zero.mp (eq_zero_of_eventually_sumAt_eq_zero (by
    filter_upwards [h, h', eventually_sumAt_sub g g'] with v hv hv' hs
    rw [hs, hv, hv', sub_self]))

/-- At each point near the origin, a convergent power series has a series: its sum is analytic
there. -/
theorem eventually_exists_isTranslate (f : ConvergentPowerSeries σ 𝕜) :
    ∀ᶠ a in 𝓝 0, ∃ g, IsTranslate a g f := by
  filter_upwards [eventually_analyticAt_sumAt f] with a ha
  have hF : AnalyticAt 𝕜 (fun v => sumAt (f : MvPowerSeries σ 𝕜) (a + v)) 0 :=
    ha.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero a)
  obtain ⟨g, hg⟩ := exists_germHom_eq hF
  exact ⟨g, Germ.coe_eq.mp hg⟩

theorem eventually_isTranslate_add (f₁ f₂ : ConvergentPowerSeries σ 𝕜) :
    ∀ᶠ a in 𝓝 0, ∀ g₁ g₂, IsTranslate a g₁ f₁ → IsTranslate a g₂ f₂ →
      IsTranslate a (g₁ + g₂) (f₁ + f₂) := by
  filter_upwards [(eventually_sumAt_add f₁ f₂).eventually_add] with a ha g₁ g₂ h₁ h₂
  filter_upwards [ha, h₁, h₂, eventually_sumAt_add g₁ g₂] with v hv hv₁ hv₂ hs
  rw [hs, hv₁, hv₂, hv]

theorem eventually_isTranslate_mul (f₁ f₂ : ConvergentPowerSeries σ 𝕜) :
    ∀ᶠ a in 𝓝 0, ∀ g₁ g₂, IsTranslate a g₁ f₁ → IsTranslate a g₂ f₂ →
      IsTranslate a (g₁ * g₂) (f₁ * f₂) := by
  filter_upwards [(eventually_sumAt_mul f₁ f₂).eventually_add] with a ha g₁ g₂ h₁ h₂
  filter_upwards [ha, h₁, h₂, eventually_sumAt_mul g₁ g₂] with v hv hv₁ hv₂ hs
  rw [hs, hv₁, hv₂, hv]

/-- At the points near the origin, the series of a unit is a unit: its constant coefficient is the
value of the sum of the unit there, which does not vanish near the origin. -/
theorem eventually_isUnit_of_isTranslate {u : ConvergentPowerSeries σ 𝕜} (hu : IsUnit u) :
    ∀ᶠ a in 𝓝 0, ∀ g, IsTranslate a g u → IsUnit g := by
  have hc : ContinuousAt (sumAt (u : MvPowerSeries σ 𝕜)) 0 :=
    (eventually_analyticAt_sumAt u).self_of_nhds.continuousAt
  have h0 : sumAt (u : MvPowerSeries σ 𝕜) 0 ≠ 0 := by
    rw [MvPowerSeries.sumAt_zero_right]
    exact (isUnit_iff u).mp hu
  filter_upwards [hc.eventually_ne h0] with a ha g hg
  rw [isUnit_iff, ← MvPowerSeries.sumAt_zero_right, hg.self_of_nhds, add_zero]
  exact ha

/-- At the points near the origin, the series of a nonzero series is not zero. The sum of the
series is analytic on a ball, so by the identity theorem it does not vanish near any point of the
ball. -/
theorem eventually_ne_zero_of_isTranslate [NormedSpace ℝ 𝕜] {δ : ConvergentPowerSeries σ 𝕜} (hδ : δ ≠ 0) :
    ∀ᶠ a in 𝓝 0, ∀ g, IsTranslate a g δ → g ≠ 0 := by
  obtain ⟨r, hr, hδr⟩ := analyticAt_sumAt δ
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  filter_upwards [Metric.ball_mem_nhds (0 : σ → 𝕜) hr'] with a ha g hg hg0
  apply hδ
  have hz : sumAt (δ : MvPowerSeries σ 𝕜) =ᶠ[𝓝 a] 0 := by
    rw [← map_add_left_nhds_zero a, EventuallyEq, eventually_map]
    filter_upwards [hg] with v hv
    rw [← hv, hg0]
    simp [sumAt, sumTerm]
  have hEq := hδr.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : σ → 𝕜) r).isPreconnected ha hz
  exact eq_zero_of_eventually_sumAt_eq_zero
    (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr') fun y hy => hEq hy)

end Translate

section EvalOption

variable {τ 𝕜 : Type*} [Fintype τ] [NontriviallyNormedField 𝕜]

omit [Fintype τ] in
theorem tendsto_comp_some :
    Tendsto (fun v : Option τ → 𝕜 => v ∘ Option.some) (𝓝 0) (𝓝 0) :=
  (continuous_pi fun i => continuous_apply (Option.some i)).tendsto' 0 0 rfl

/-- The series of a series of `O'` seen in `O` at `a` is the series at `a' = a ∘ some`. -/
theorem IsTranslate.rename_some {a : Option τ → 𝕜} {h' h : ConvergentPowerSeries τ 𝕜}
    (hh : IsTranslate (a ∘ Option.some) h' h) :
    IsTranslate a (rename Option.some h') (rename Option.some h) := by
  filter_upwards [tendsto_comp_some.eventually hh] with v hv
  rw [coe_rename, coe_rename, MvPowerSeries.sumAt_rename (Option.some_injective τ),
    MvPowerSeries.sumAt_rename (Option.some_injective τ)]
  exact hv

variable [CompleteSpace 𝕜]

/-- Near the origin, the fibres of the derivative of `P` are the derivatives of the fibres. -/
theorem eventually_fiberPoly_derivative (P : (ConvergentPowerSeries τ 𝕜)[X]) :
    ∀ᶠ y in 𝓝 0, fiberPoly (derivative P) y = derivative (fiberPoly P y) := by
  have h := eventually_fiberPoly_eq (P := derivative P) (Z := derivative (funPoly P))
    (by rw [← Polynomial.derivative_map, ← Polynomial.derivative_map, map_funPoly])
  filter_upwards [h] with y hy
  rw [hy, fiberPoly, Polynomial.derivative_map]

/-- Near the origin, the sum of the series of a polynomial `P` in `w` is the fibre of `P`
evaluated at `w`. -/
theorem eventually_sumAt_evalOption (P : (ConvergentPowerSeries τ 𝕜)[X]) :
    ∀ᶠ z in 𝓝 0, sumAt (evalOption P : MvPowerSeries (Option τ) 𝕜) z =
      (fiberPoly P (z ∘ Option.some)).eval (z none) := by
  filter_upwards [eventually_sumAt_eval₂ (Option.some_injective τ) P (X none)] with z hz
  rw [sumAt_X'] at hz
  exact hz

/-- Near the origin, the sum of the series of the polynomial `R(w + c)` is the fibre of `R`
evaluated at `w + c`. -/
theorem eventually_sumAt_evalOption_comp (R : (ConvergentPowerSeries τ 𝕜)[X]) (c : 𝕜) :
    ∀ᶠ z in 𝓝 0, sumAt (evalOption (R.comp (Polynomial.X +
        Polynomial.C (algebraMap 𝕜 (ConvergentPowerSeries τ 𝕜) c))) :
      MvPowerSeries (Option τ) 𝕜) z = (fiberPoly R (z ∘ Option.some)).eval (z none + c) := by
  filter_upwards [eventually_sumAt_eval₂ (Option.some_injective τ) R
      (X none + algebraMap 𝕜 (ConvergentPowerSeries (Option τ) 𝕜) c),
    eventually_sumAt_add (X none) (algebraMap 𝕜 (ConvergentPowerSeries (Option τ) 𝕜) c)]
    with z hz hs
  have he : evalOption (R.comp (Polynomial.X +
      Polynomial.C (algebraMap 𝕜 (ConvergentPowerSeries τ 𝕜) c))) =
      R.eval₂ (rename Option.some).toRingHom
        (X none + algebraMap 𝕜 (ConvergentPowerSeries (Option τ) 𝕜) c) := by
    change (R.comp _).eval₂ (rename Option.some).toRingHom (X none) = _
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  rw [he, hz, hs, sumAt_X', sumAt_algebraMap]

/-- **The series of a polynomial in `w` at a point.** For `a = (a', b)` near the origin, if the
fibres of `R` near the origin are the fibres of `P` at the points near `a'`, then the series of `P`
at `a` is the series of the polynomial `R(w + b)`. -/
theorem eventually_isTranslate_evalOption (P : (ConvergentPowerSeries τ 𝕜)[X]) :
    ∀ᶠ a in 𝓝 0, ∀ R : (ConvergentPowerSeries τ 𝕜)[X],
      (∀ᶠ v in 𝓝 0, fiberPoly R (v ∘ Option.some) = fiberPoly P ((a + v) ∘ Option.some)) →
      IsTranslate a (evalOption (R.comp (Polynomial.X +
        Polynomial.C (algebraMap 𝕜 (ConvergentPowerSeries τ 𝕜) (a none))))) (evalOption P) := by
  filter_upwards [(eventually_sumAt_evalOption P).eventually_add] with a ha R hR
  filter_upwards [ha, hR, eventually_sumAt_evalOption_comp R (a none)] with v hv hRv hc
  rw [hc, hRv, hv, Pi.add_apply, add_comm (v none) (a none)]

/-- For `a` near the origin, a monic polynomial `P` has a monic polynomial `R` whose fibres near
the origin are the fibres of `P` at the points near `a' = a ∘ some`: its coefficients are the series
of those of `P` at `a'`. -/
theorem eventually_exists_fiberPoly_eq {P : (ConvergentPowerSeries τ 𝕜)[X]} (hP : P.Monic) :
    ∀ᶠ a in 𝓝 (0 : Option τ → 𝕜), ∃ R : (ConvergentPowerSeries τ 𝕜)[X], R.Monic ∧
      ∀ᶠ v in 𝓝 0, fiberPoly R (v ∘ Option.some) = fiberPoly P ((a + v) ∘ Option.some) := by
  classical
  have hall : ∀ᶠ a' in 𝓝 (0 : τ → 𝕜), ∀ k, ∃ c, IsTranslate a' c (P.coeff k) := by
    filter_upwards [(Finset.range (P.natDegree + 1)).eventually_all.mpr
      fun k _ => eventually_exists_isTranslate (P.coeff k)] with a' ha' k
    by_cases hk : k ≤ P.natDegree
    · exact ha' k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
      exact ⟨0, isTranslate_zero a'⟩
  filter_upwards [tendsto_comp_some.eventually hall] with a ha
  choose c hc using ha
  set R : (ConvergentPowerSeries τ 𝕜)[X] :=
    ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.monomial k (c k) with hR
  have hRc : ∀ k, R.coeff k = if k < P.natDegree + 1 then c k else 0 := fun k => by
    simp only [hR, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Finset.mem_range]
  have hcd : c P.natDegree = 1 := by
    have h := hc P.natDegree
    rw [hP.coeff_natDegree] at h
    exact h.unique (isTranslate_one _)
  refine ⟨R, Polynomial.monic_of_natDegree_le_of_coeff_eq_one P.natDegree
    (by
      rw [hR]
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk =>
        (Polynomial.natDegree_monomial_le _).trans (Finset.mem_range_succ_iff.mp hk))
    (by rw [hRc]; simp [hcd]), ?_⟩
  filter_upwards [(Finset.range (P.natDegree + 1)).eventually_all.mpr
    fun k _ => tendsto_comp_some.eventually (hc k)] with v hv
  ext k
  rw [coeff_fiberPoly, coeff_fiberPoly, hRc]
  split_ifs with hk
  · exact hv k (Finset.mem_range.mpr hk)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [sumAt, sumTerm]

omit [CompleteSpace 𝕜] in
/-- The series of a monic polynomial in `w` is regular in `w`. -/
theorem exists_isRegularOfOrder_evalOption {Q : (ConvergentPowerSeries τ 𝕜)[X]} (hQ : Q.Monic) :
    ∃ e, IsRegularOfOrder none e (evalOption Q : MvPowerSeries (Option τ) 𝕜) := by
  classical
  have hex : ∃ k, MvPowerSeries.coeff (Finsupp.single none k)
      (evalOption Q : MvPowerSeries (Option τ) 𝕜) ≠ 0 :=
    ⟨Q.natDegree, by
      rw [coeff_single_evalOption, hQ.coeff_natDegree, OneMemClass.coe_one, map_one]
      exact one_ne_zero⟩
  exact ⟨Nat.find hex, fun k hk => not_not.mp (Nat.find_min hex hk), Nat.find_spec hex⟩

omit [CompleteSpace 𝕜] in
/-- **Squarefree persists, with the discriminant.** If `P` is monic with `P * A + P' * B = δ` and
`δ ≠ 0`, then for `g` with `g * g` dividing the series of `P`, `g` is a unit. -/
theorem isUnit_of_mul_dvd_evalOption_of_isRegularOfOrder {P : (ConvergentPowerSeries τ 𝕜)[X]}
    {e : ℕ} (hP : IsRegularOfOrder none e (evalOption P : MvPowerSeries (Option τ) 𝕜))
    {α β : ConvergentPowerSeries (Option τ) 𝕜} {δ : ConvergentPowerSeries τ 𝕜} (hδ : δ ≠ 0)
    (hAB : evalOption P * α + evalOption (derivative P) * β = rename Option.some δ)
    {g : ConvergentPowerSeries (Option τ) 𝕜} (hg : g * g ∣ evalOption P) : IsUnit g := by
  by_contra hu
  refine hδ (eq_zero_of_dvd_rename_some hu (dvd_of_mul_right_dvd hg) hP ?_)
  rw [← hAB]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_of_mul_right_dvd hg) _)
    (dvd_mul_of_dvd_left (dvd_evalOption_derivative_of_mul_dvd hP hg) _)

/-- **Squarefree persists at the nearby points.** Let `f = u * P` with `u` a unit, `P` a monic
polynomial in `w` and `P * A + P' * B = δ` with `δ ≠ 0` in `O'`. For `a = (a', b)` near the origin,
the series of `f` at `a` is `u_a * Q` with `Q = R(w + b)` monic, and `Q * α + Q' * β = δ_a` with
`δ_a ≠ 0` the series of `δ` at `a'`. If `g * g` divides `Q`, then `g` divides `Q'`, so `g` divides
`δ_a`, so `g` is a unit. -/
theorem eventually_squarefree_of_weierstrass [NormedSpace ℝ 𝕜] {f u : ConvergentPowerSeries (Option τ) 𝕜}
    {P A B : (ConvergentPowerSeries τ 𝕜)[X]} {δ : ConvergentPowerSeries τ 𝕜} (hu : IsUnit u)
    (hP : P.Monic) (hf : f = u * evalOption P) (hδ : δ ≠ 0)
    (hAB : P * A + derivative P * B = Polynomial.C δ) :
    ∀ᶠ a in 𝓝 0, ∀ g, IsTranslate a g f → Squarefree g := by
  filter_upwards [eventually_exists_fiberPoly_eq hP, eventually_isTranslate_evalOption P,
    eventually_isTranslate_evalOption (derivative P), eventually_exists_isTranslate u,
    eventually_isUnit_of_isTranslate hu, eventually_exists_isTranslate (evalOption A),
    eventually_exists_isTranslate (evalOption B),
    tendsto_comp_some.eventually (eventually_exists_isTranslate δ),
    tendsto_comp_some.eventually (eventually_ne_zero_of_isTranslate hδ),
    eventually_isTranslate_mul u (evalOption P),
    eventually_isTranslate_mul (evalOption P) (evalOption A),
    eventually_isTranslate_mul (evalOption (derivative P)) (evalOption B),
    eventually_isTranslate_add (evalOption P * evalOption A)
      (evalOption (derivative P) * evalOption B),
    (tendsto_comp_some.eventually (eventually_fiberPoly_derivative P)).eventually_add]
    with a ⟨R, hRm, hR⟩ hPa hP'a ⟨u', hu'⟩ hunit ⟨α, hα⟩ ⟨β, hβ⟩ ⟨δ', hδ'⟩ hδ0 hmul hmulA hmulB
      hadd hderP g hg
  set S := Polynomial.X + Polynomial.C (algebraMap 𝕜 (ConvergentPowerSeries τ 𝕜) (a none))
    with hS
  have hRd : ∀ᶠ v in 𝓝 0, fiberPoly (derivative R) (v ∘ Option.some) =
      fiberPoly (derivative P) ((a + v) ∘ Option.some) := by
    filter_upwards [hR, tendsto_comp_some.eventually (eventually_fiberPoly_derivative R), hderP]
      with v hv hRv hPv
    rw [hRv, hv, hPv]
  have hQ' : derivative (R.comp S) = (derivative R).comp S := by
    rw [Polynomial.derivative_comp, hS, Polynomial.derivative_X_add_C, one_mul]
  have hg' : g = u' * evalOption (R.comp S) := by
    have h := hmul _ _ hu' (hPa R hR)
    rw [← hf] at h
    exact hg.unique h
  have hrel : evalOption (R.comp S) * α + evalOption (derivative (R.comp S)) * β =
      rename Option.some δ' := by
    have hQd : IsTranslate a (evalOption (derivative (R.comp S))) (evalOption (derivative P)) := by
      rw [hQ']
      exact hP'a _ hRd
    have h₁ := hadd _ _ (hmulA _ _ (hPa R hR) hα) (hmulB _ _ hQd hβ)
    have h₂ : IsTranslate a (rename Option.some δ')
        (evalOption P * evalOption A + evalOption (derivative P) * evalOption B) := by
      rw [← map_mul, ← map_mul, ← map_add, hAB, evalOption_C]
      exact hδ'.rename_some
    exact h₁.unique h₂
  obtain ⟨e, he⟩ := exists_isRegularOfOrder_evalOption (hRm.comp_X_add_C (algebraMap 𝕜 _ (a none)))
  intro h hh
  rw [hg'] at hh
  exact isUnit_of_mul_dvd_evalOption_of_isRegularOfOrder he (hδ0 δ' hδ') hrel
    ((hunit u' hu').dvd_mul_left.mp hh)

/-- A squarefree series regular in `w` stays squarefree at the points near the origin. -/
theorem eventually_squarefree_of_isRegularOfOrder [CharZero 𝕜] [NormedSpace ℝ 𝕜]
    {f : ConvergentPowerSeries (Option τ) 𝕜} (hf : Squarefree f) {d : ℕ}
    (hreg : IsRegularOfOrder none d (f : MvPowerSeries (Option τ) 𝕜)) :
    ∀ᶠ a in 𝓝 0, ∀ g, IsTranslate a g f → Squarefree g := by
  obtain ⟨u, P, A, B, δ, hu, hP, -, -, hfP, hδ, hAB⟩ := exists_squarefree_weierstrass_discr hf hreg
  exact eventually_squarefree_of_weierstrass hu hP.monic hfP hδ hAB

end EvalOption

section Coordinates

variable {σ σ' 𝕜 : Type*} [Fintype σ] [Fintype σ'] [NontriviallyNormedField 𝕜]

theorem squarefree_of_squarefree_map {A B : Type*} [Semiring A] [Semiring B] (φ : A ≃+* B) {x : A} (h : Squarefree (φ x)) : Squarefree x := fun y ⟨c, hc⟩ => by
  have hy := h (φ y) ⟨φ c, by rw [hc, map_mul, map_mul]⟩
  simpa using hy.map φ.symm

/-- The shear matrix acts on a point by `z ↦ z + z i • b` off `i`. -/
theorem shearMatrix_mulVec [DecidableEq σ] (i : σ) (b z : σ → 𝕜) :
    shearMatrix i b *ᵥ z = z + z i • fun j => if j = i then 0 else b j := by
  funext j
  change shearMatrix i b j ⬝ᵥ z = _
  simp only [shearMatrix]
  rw [add_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  ring

variable [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
/-- **Changes of coordinates.** Let `φ` be an isomorphism of rings of convergent power series that
is near the origin the pullback along an additive continuous map `L` with a continuous right
inverse `L'`. If the series of `φ f` at the points near the origin are squarefree, then so are the
series of `f`. -/
theorem eventually_squarefree_of_ringEquiv (φ : ConvergentPowerSeries σ 𝕜 ≃+* ConvergentPowerSeries σ' 𝕜)
    (L : (σ' → 𝕜) → σ → 𝕜) (L' : (σ → 𝕜) → σ' → 𝕜) (hL : Continuous L) (hL' : Continuous L')
    (hL0 : L 0 = 0) (hL'0 : L' 0 = 0) (hadd : ∀ x y, L (x + y) = L x + L y)
    (hLL' : ∀ a, L (L' a) = a)
    (hφ : ∀ f, ∀ᶠ z in 𝓝 0,
      sumAt (φ f : MvPowerSeries σ' 𝕜) z = sumAt (f : MvPowerSeries σ 𝕜) (L z))
    {f : ConvergentPowerSeries σ 𝕜} (h : ∀ᶠ a in 𝓝 0, ∀ g, IsTranslate a g (φ f) → Squarefree g) :
    ∀ᶠ a in 𝓝 0, ∀ g, IsTranslate a g f → Squarefree g := by
  have htL := hL.tendsto' 0 0 hL0
  have htL' := hL'.tendsto' 0 0 hL'0
  filter_upwards [htL'.eventually h, htL'.eventually (hφ f).eventually_add] with a ha haφ g hg
  refine squarefree_of_squarefree_map φ (ha (φ g) ?_)
  filter_upwards [hφ g, htL.eventually hg, haφ] with v hv hgv hfv
  rw [hv, hgv, hfv, hadd, hLL']

/-- A squarefree series in the variables `Option τ` stays squarefree at the points near the origin.
A shear makes it regular in `w`, and the shear is linear. -/
theorem eventually_squarefree_of_shear {τ : Type*} [Fintype τ] [CharZero 𝕜] [NormedSpace ℝ 𝕜]
    {f : ConvergentPowerSeries (Option τ) 𝕜} (hf : Squarefree f) :
    ∀ᶠ a in 𝓝 0, ∀ g, IsTranslate a g f → Squarefree g := by
  classical
  have : Infinite 𝕜 := Infinite.of_injective ((↑) : ℕ → 𝕜) Nat.cast_injective
  have hf0 : (f : MvPowerSeries (Option τ) 𝕜) ≠ 0 := fun h => hf.ne_zero (Subtype.ext h)
  obtain ⟨b, -, d, hreg⟩ := MvPowerSeries.exists_isRegularOfOrder_subst_shear none hf0
  let φ : ConvergentPowerSeries (Option τ) 𝕜 ≃+* ConvergentPowerSeries (Option τ) 𝕜 :=
    (shearEquiv none b).toRingEquiv
  have hφ : ∀ f, φ f = shearEquiv none b f := fun f => rfl
  let b₀ : Option τ → 𝕜 := fun j => if j = none then 0 else b j
  have hb₀ : b₀ none = 0 := by simp [b₀]
  refine eventually_squarefree_of_ringEquiv φ (fun z => shearMatrix none b *ᵥ z)
    (fun a => a - a none • b₀)
    (continuous_const.matrix_mulVec continuous_id)
    (continuous_id.sub ((continuous_apply none).smul continuous_const))
    (Matrix.mulVec_zero _) (by simp) (fun x y => Matrix.mulVec_add _ x y)
    (fun a => by
      rw [shearMatrix_mulVec]
      have h0 : (a - a none • b₀) none = a none := by
        rw [Pi.sub_apply, Pi.smul_apply, hb₀, smul_zero, sub_zero]
      rw [h0]
      exact sub_add_cancel a (a none • b₀))
    (fun f => by
      have h := eventually_sumAt_linSubst (shearMatrix none b) f
      rw [linSubst_shearMatrix] at h
      filter_upwards [h] with z hz
      exact (congrArg (fun g : ConvergentPowerSeries (Option τ) 𝕜 =>
        sumAt (g : MvPowerSeries (Option τ) 𝕜) z) (hφ f)).trans hz) ?_
  refine eventually_squarefree_of_isRegularOfOrder
    (squarefree_of_squarefree_map φ.symm (by rwa [RingEquiv.symm_apply_apply])) (d := d) ?_
  rw [hφ, coe_shearEquiv]
  exact hreg

/-- **A squarefree series stays squarefree at the points near the origin.** Over a complete field
of characteristic zero, the series of a squarefree convergent power series `f` at each point near
the origin is squarefree. After a renaming of the variables and a shear, `f` is regular in the last
variable `w`, and then `f` is a unit times a monic polynomial `P` in `w` with
`P * A + P' * B = δ ≠ 0`. -/
theorem eventually_squarefree_of_isTranslate [CharZero 𝕜] [NormedSpace ℝ 𝕜] {f : ConvergentPowerSeries σ 𝕜}
    (hf : Squarefree f) : ∀ᶠ a in 𝓝 0, ∀ g, IsTranslate a g f → Squarefree g := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨i⟩⟩
  · refine Eventually.of_forall fun a g hg => ?_
    rw [Subsingleton.elim a 0] at hg
    rwa [hg.unique (isTranslate_zero_left f)]
  let e := Equiv.optionSubtypeNe i
  let φ₁ : ConvergentPowerSeries σ 𝕜 ≃+* ConvergentPowerSeries (Option {j // j ≠ i}) 𝕜 :=
    (renameEquiv e.symm).toRingEquiv
  have hφ₁ : ∀ f, φ₁ f = rename e.symm f := fun f => rfl
  refine eventually_squarefree_of_ringEquiv φ₁ (fun z => z ∘ e.symm) (fun a => a ∘ e)
    (continuous_pi fun j => continuous_apply _) (continuous_pi fun j => continuous_apply _)
    rfl rfl (fun _ _ => rfl) (fun a => by funext j; simp)
    (fun f => Eventually.of_forall fun z => by
      rw [hφ₁, coe_rename]
      exact MvPowerSeries.sumAt_rename e.symm.injective _ z) ?_
  have hf₁ : Squarefree (φ₁ f) :=
    squarefree_of_squarefree_map φ₁.symm (by rwa [RingEquiv.symm_apply_apply])
  exact eventually_squarefree_of_shear hf₁

end Coordinates

end ConvergentPowerSeries
