/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.AnalyticRestrictionRing
import MinimalModel.ForMathlib.ConvergentAnalytic
import MinimalModel.ForMathlib.RuckertBasis

/-!
# The stalks of the sheaf of locally analytic functions are noetherian

Let `𝕜` be a complete nontrivially normed field, let `σ` be a finite type, and let `A` be a set in `𝕜^σ`. The stalk at `x ∈ A` of the sheaf `analyticRestrictionPresheafCommRing 𝕜 A` is the ring of germs at `x` of the functions on `A` that are locally restrictions of analytic functions. This file shows that it is a quotient of the ring `ConvergentPowerSeries σ 𝕜` of convergent power series, so it is noetherian when `𝕜` is infinite, by the Rückert basis theorem.

* `analyticRestrictionSheafCommRing.germOfAnalytic`: the germ at `x` of the restriction to `A` of a function that is analytic at `x`. It depends only on the germ of the function at `x` in `𝕜^σ` (`germOfAnalytic_congr`), and each element of the stalk is of this form (`exists_germOfAnalytic_eq`).
* `analyticRestrictionSheafCommRing.ofConvergent`: the ring homomorphism from `ConvergentPowerSeries σ 𝕜` to the stalk at `x` that sends `f` to the germ of `y ↦ ∑ a_m (y - x) ^ m`. It is surjective (`ofConvergent_surjective`).
* `analyticRestrictionSheafCommRing.isNoetherianRing_stalk`: the stalks are noetherian.

These are general facts that are not in Mathlib. They can go upstream.
-/

open Set Filter Topology TopologicalSpace CategoryTheory Opposite MvPowerSeries

noncomputable section

namespace analyticRestrictionSheafCommRing

universe u

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]

section Sections

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {A : Set E} {x : TopCat.of A}

/-- The germ at `x` of the sum of two sections over open sets that contain `x`, as one section. -/
theorem germ_add_germ {U U' : Opens (TopCat.of A)} (hx : x ∈ U) (hx' : x ∈ U')
    (f : (analyticRestrictionPresheafCommRing 𝕜 A).obj (op U))
    (g : (analyticRestrictionPresheafCommRing 𝕜 A).obj (op U')) :
    (analyticRestrictionPresheafCommRing 𝕜 A).germ U x hx f +
        (analyticRestrictionPresheafCommRing 𝕜 A).germ U' x hx' g =
      (analyticRestrictionPresheafCommRing 𝕜 A).germ (U ⊓ U') x ⟨hx, hx'⟩
        ((analyticRestrictionPresheafCommRing 𝕜 A).map (homOfLE inf_le_left).op f +
          (analyticRestrictionPresheafCommRing 𝕜 A).map (homOfLE inf_le_right).op g) := by
  rw [map_add, ← TopCat.Presheaf.germ_res_apply _ (homOfLE inf_le_left) x ⟨hx, hx'⟩ f,
    ← TopCat.Presheaf.germ_res_apply _ (homOfLE inf_le_right) x ⟨hx, hx'⟩ g]

/-- The germ at `x` of the product of two sections over open sets that contain `x`, as one section. -/
theorem germ_mul_germ {U U' : Opens (TopCat.of A)} (hx : x ∈ U) (hx' : x ∈ U')
    (f : (analyticRestrictionPresheafCommRing 𝕜 A).obj (op U))
    (g : (analyticRestrictionPresheafCommRing 𝕜 A).obj (op U')) :
    (analyticRestrictionPresheafCommRing 𝕜 A).germ U x hx f *
        (analyticRestrictionPresheafCommRing 𝕜 A).germ U' x hx' g =
      (analyticRestrictionPresheafCommRing 𝕜 A).germ (U ⊓ U') x ⟨hx, hx'⟩
        ((analyticRestrictionPresheafCommRing 𝕜 A).map (homOfLE inf_le_left).op f *
          (analyticRestrictionPresheafCommRing 𝕜 A).map (homOfLE inf_le_right).op g) := by
  rw [map_mul, ← TopCat.Presheaf.germ_res_apply _ (homOfLE inf_le_left) x ⟨hx, hx'⟩ f,
    ← TopCat.Presheaf.germ_res_apply _ (homOfLE inf_le_right) x ⟨hx, hx'⟩ g]

end Sections

section Germ

variable [CompleteSpace 𝕜] {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {A : Set E}

/-- The open set of `A` of the points where `F` is analytic. -/
def analyticOpens (F : E → 𝕜) : Opens (TopCat.of A) :=
  ⟨Subtype.val ⁻¹' {z | AnalyticAt 𝕜 F z}, isOpen_induced (isOpen_analyticAt 𝕜 F)⟩

/-- The restriction to `A` of `F`, as a section over the points where `F` is analytic. -/
def restrictAnalytic (F : E → 𝕜) :
    (analyticRestrictionPresheafCommRing 𝕜 A).obj (op (analyticOpens F)) :=
  ⟨fun y => F y.1.1, fun y => ⟨{z | AnalyticAt 𝕜 F z}, isOpen_analyticAt 𝕜 F, y.2, F,
    fun _ hz => hz, fun _ _ => rfl⟩⟩

variable (x : TopCat.of A)

/-- The germ at `x` of the restriction to `A` of a function `F` that is analytic at `x`. -/
def germOfAnalytic (F : E → 𝕜) (hF : AnalyticAt 𝕜 F x.1) :
    (analyticRestrictionPresheafCommRing 𝕜 A).stalk x :=
  (analyticRestrictionPresheafCommRing 𝕜 A).germ (analyticOpens F) x (show x ∈ analyticOpens F from hF)
    (restrictAnalytic F)

variable {x}

/-- The germ of the restriction of `F` at `x` is the germ of a section that agrees with `F` near `x`. -/
theorem germOfAnalytic_eq_germ {F : E → 𝕜} (hF : AnalyticAt 𝕜 F x.1) {U : Opens (TopCat.of A)}
    (hx : x ∈ U) (g : (analyticRestrictionPresheafCommRing 𝕜 A).obj (op U)) {V : Set E}
    (hV : IsOpen V) (hxV : x.1 ∈ V) (hg : ∀ y : U, y.1.1 ∈ V → g.1 y = F y.1.1) :
    germOfAnalytic x F hF = (analyticRestrictionPresheafCommRing 𝕜 A).germ U x hx g := by
  let W : Opens (TopCat.of A) := analyticOpens F ⊓ U ⊓ ⟨Subtype.val ⁻¹' V, isOpen_induced hV⟩
  have hWF : W ≤ analyticOpens F := inf_le_left.trans inf_le_left
  have hWU : W ≤ U := inf_le_left.trans inf_le_right
  exact germ_eq_of_forall hWF hWU (x := x) ⟨⟨hF, hx⟩, hxV⟩ _ _
    fun y => (hg ⟨y.1, hWU y.2⟩ y.2.2).symm

/-- The germ of the restriction of `F` at `x` depends only on the germ of `F` at `x`. -/
theorem germOfAnalytic_congr {F G : E → 𝕜} (hF : AnalyticAt 𝕜 F x.1) (hG : AnalyticAt 𝕜 G x.1)
    (h : F =ᶠ[𝓝 x.1] G) : germOfAnalytic x F hF = germOfAnalytic x G hG := by
  obtain ⟨V, hFG, hV, hxV⟩ := eventually_nhds_iff.1 h
  exact germOfAnalytic_eq_germ hF hG (restrictAnalytic G) hV hxV fun y hy => (hFG _ hy).symm

theorem germOfAnalytic_add {F G : E → 𝕜} (hF : AnalyticAt 𝕜 F x.1) (hG : AnalyticAt 𝕜 G x.1) :
    germOfAnalytic x (F + G) (hF.add hG) = germOfAnalytic x F hF + germOfAnalytic x G hG := by
  exact (germOfAnalytic_eq_germ (hF.add hG) (U := analyticOpens F ⊓ analyticOpens G)
    (show x ∈ analyticOpens F ⊓ analyticOpens G from ⟨hF, hG⟩) _ isOpen_univ (mem_univ _)
    fun _ _ => rfl).trans (germ_add_germ (show x ∈ analyticOpens F from hF)
      (show x ∈ analyticOpens G from hG) _ _).symm

theorem germOfAnalytic_mul {F G : E → 𝕜} (hF : AnalyticAt 𝕜 F x.1) (hG : AnalyticAt 𝕜 G x.1) :
    germOfAnalytic x (F * G) (hF.mul hG) = germOfAnalytic x F hF * germOfAnalytic x G hG := by
  exact (germOfAnalytic_eq_germ (hF.mul hG) (U := analyticOpens F ⊓ analyticOpens G)
    (show x ∈ analyticOpens F ⊓ analyticOpens G from ⟨hF, hG⟩) _ isOpen_univ (mem_univ _)
    fun _ _ => rfl).trans (germ_mul_germ (show x ∈ analyticOpens F from hF)
      (show x ∈ analyticOpens G from hG) _ _).symm

theorem germOfAnalytic_one : germOfAnalytic x (1 : E → 𝕜) analyticAt_const = 1 := by
  rw [← map_one ((analyticRestrictionPresheafCommRing 𝕜 A).germ ⊤ x trivial).hom]
  exact germOfAnalytic_eq_germ _ _ _ isOpen_univ (mem_univ _) fun _ _ => rfl

theorem germOfAnalytic_zero : germOfAnalytic x (0 : E → 𝕜) analyticAt_const = 0 := by
  rw [← map_zero ((analyticRestrictionPresheafCommRing 𝕜 A).germ ⊤ x trivial).hom]
  exact germOfAnalytic_eq_germ _ _ _ isOpen_univ (mem_univ _) fun _ _ => rfl

/-- Each element of the stalk at `x` is the germ of the restriction of a function that is analytic at `x`. -/
theorem exists_germOfAnalytic_eq (s : (analyticRestrictionPresheafCommRing 𝕜 A).stalk x) :
    ∃ (F : E → 𝕜) (hF : AnalyticAt 𝕜 F x.1), germOfAnalytic x F hF = s := by
  obtain ⟨U, hxU, g, rfl⟩ := (analyticRestrictionPresheafCommRing 𝕜 A).exists_germ_eq s
  obtain ⟨V, hV, hxV, F, hF, hg⟩ := g.2 ⟨x, hxU⟩
  exact ⟨F, hF _ hxV, germOfAnalytic_eq_germ _ hxU g hV hxV hg⟩

end Germ

section Convergent

variable [CompleteSpace 𝕜] {σ : Type u} [Fintype σ] {A : Set (σ → 𝕜)}

omit [CompleteSpace 𝕜] [Fintype σ] in
/-- An identity of germs at the origin, translated to the point `a`. -/
theorem eventuallyEq_comp_sub {F G : (σ → 𝕜) → 𝕜}
    (h : (F : Germ (𝓝 (0 : σ → 𝕜)) 𝕜) = G) (a : σ → 𝕜) :
    (fun z => F (z - a)) =ᶠ[𝓝 a] fun z => G (z - a) := by
  have ht : Tendsto (fun z => z - a) (𝓝 a) (𝓝 0) := tendsto_sub_nhds_zero_iff.2 tendsto_id
  exact (Germ.coe_eq.1 h).comp_tendsto ht

/-- The sum of a convergent power series in `z - a` is analytic at `a`. -/
theorem analyticAt_sumAt_sub (f : ConvergentPowerSeries σ 𝕜) (a : σ → 𝕜) :
    AnalyticAt 𝕜 (fun z => sumAt (f : MvPowerSeries σ 𝕜) (z - a)) a := by
  obtain ⟨r, hr, h⟩ := ConvergentPowerSeries.analyticAt_sumAt f
  have h0 : AnalyticAt 𝕜 (sumAt (f : MvPowerSeries σ 𝕜)) (a - a) := by
    rw [sub_self]
    exact h 0 (Metric.mem_ball_self (by exact_mod_cast hr))
  have hs : AnalyticAt 𝕜 (fun z : σ → 𝕜 => z - a) a := analyticAt_id.sub analyticAt_const
  exact h0.comp_of_eq hs rfl

variable (A) in
/-- The ring homomorphism from the convergent power series to the stalk at `x` that sends `f` to the germ of `y ↦ ∑ a_m (y - x) ^ m`. -/
def ofConvergent (x : TopCat.of A) :
    ConvergentPowerSeries σ 𝕜 →+* (analyticRestrictionPresheafCommRing 𝕜 A).stalk x where
  toFun f := germOfAnalytic x _ (analyticAt_sumAt_sub f x.1)
  map_one' := by
    refine (germOfAnalytic_congr _ analyticAt_const ?_).trans germOfAnalytic_one
    have h := (ConvergentPowerSeries.germHom σ 𝕜).map_one
    rw [ConvergentPowerSeries.germHom_apply, ← Germ.coe_one] at h
    exact eventuallyEq_comp_sub h x.1
  map_mul' f g := by
    refine (germOfAnalytic_congr _ ((analyticAt_sumAt_sub f x.1).mul
      (analyticAt_sumAt_sub g x.1)) ?_).trans (germOfAnalytic_mul _ _)
    have h := (ConvergentPowerSeries.germHom σ 𝕜).map_mul f g
    rw [ConvergentPowerSeries.germHom_apply, ConvergentPowerSeries.germHom_apply,
      ConvergentPowerSeries.germHom_apply, ← Germ.coe_mul] at h
    exact eventuallyEq_comp_sub h x.1
  map_zero' := by
    refine (germOfAnalytic_congr _ analyticAt_const ?_).trans germOfAnalytic_zero
    have h := (ConvergentPowerSeries.germHom σ 𝕜).map_zero
    rw [ConvergentPowerSeries.germHom_apply, ← Germ.coe_zero] at h
    exact eventuallyEq_comp_sub h x.1
  map_add' f g := by
    refine (germOfAnalytic_congr _ ((analyticAt_sumAt_sub f x.1).add
      (analyticAt_sumAt_sub g x.1)) ?_).trans (germOfAnalytic_add _ _)
    have h := (ConvergentPowerSeries.germHom σ 𝕜).map_add f g
    rw [ConvergentPowerSeries.germHom_apply, ConvergentPowerSeries.germHom_apply,
      ConvergentPowerSeries.germHom_apply, ← Germ.coe_add] at h
    exact eventuallyEq_comp_sub h x.1

theorem ofConvergent_apply (x : TopCat.of A) (f : ConvergentPowerSeries σ 𝕜) :
    ofConvergent A x f = germOfAnalytic x _ (analyticAt_sumAt_sub f x.1) :=
  rfl

/-- The variable `X i` goes to the germ of the coordinate `z i` minus its value at `x`. -/
theorem ofConvergent_X (x : TopCat.of A) (i : σ) :
    ofConvergent A x (ConvergentPowerSeries.X i) = germOfAnalytic x (fun z => z i - x.1 i)
      ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : σ => 𝕜) i).analyticAt _ |>.sub
        analyticAt_const) :=
  germOfAnalytic_congr (analyticAt_sumAt_sub _ x.1) _ (Eventually.of_forall fun z => by
    simp [ConvergentPowerSeries.coe_X, sumAt_X])

/-- Each germ of a locally analytic function on `A` at `x` is the germ of the sum of a convergent power series in `y - x`. -/
theorem ofConvergent_surjective (x : TopCat.of A) : Function.Surjective (ofConvergent A x) := by
  intro s
  obtain ⟨F, hF, rfl⟩ := exists_germOfAnalytic_eq s
  have hF' : AnalyticAt 𝕜 (fun y => F (x.1 + y)) 0 := by
    have h0 : AnalyticAt 𝕜 F (x.1 + 0) := by rwa [add_zero]
    exact h0.comp (analyticAt_const.add analyticAt_id)
  obtain ⟨f, hf⟩ := ConvergentPowerSeries.exists_germHom_eq hF'
  refine ⟨f, germOfAnalytic_congr (analyticAt_sumAt_sub f x.1) hF ?_⟩
  rw [ConvergentPowerSeries.germHom_apply] at hf
  simpa using eventuallyEq_comp_sub hf x.1

/-- The stalks of the sheaf of locally analytic functions on a set in `𝕜^σ` are noetherian. -/
instance isNoetherianRing_stalk (x : TopCat.of A) :
    IsNoetherianRing ((analyticRestrictionPresheafCommRing 𝕜 A).stalk x) :=
  isNoetherianRing_of_surjective _ _ (ofConvergent A x) (ofConvergent_surjective x)

end Convergent

end analyticRestrictionSheafCommRing
