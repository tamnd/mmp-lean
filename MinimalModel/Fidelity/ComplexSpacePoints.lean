/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import MinimalModel.Fidelity.ComplexSpaces
import MinimalModel.Kahler.ComplexSpacePoints

/-!
# Fidelity: normal points, regular points and dimension

Checks F2 of spec 06.3 for the local invariants of reduced complex spaces in `MinimalModel/Kahler/ComplexSpacePoints.lean`. This vocabulary does not state S59 `KahlerThreefoldMMP`, so these are checks of the vocabulary only.

* F2: the local ring of the complex line at each point is a discrete valuation ring. Each germ that is not zero is a unit times a power of the coordinate minus its value (`lineStalk_eq_zero_or`), by the order of vanishing of a holomorphic function of one variable. So the complex line is normal (`complexLineComplexSpace_isNormal`) and has dimension one (`complexLineComplexSpace_dimAt`, `complexLineComplexSpace_dim`). Each of its points is regular (`complexLineComplexSpace_isRegularAt`).
* F2: the cusp `z₁² = z₀³` in `ℂ²` is not normal at the origin (`cuspComplexSpace_not_isNormalAt`). The element `z₁ / z₀` of the field of fractions of the local ring is integral, because its square is `z₀`. It is not in the local ring (`not_exists_mul_cuspGerm₀`): on the cusp it is `s` at the point `(s², s³)`, and no holomorphic function `F` on `ℂ²` has `F (s², s³) = s` near `0`, because the derivative of `s ↦ F (s², s³)` at `0` is zero.

This file does not show that the origin of the cusp is a singular point. That needs the local rings of `ℂⁿ` for each `n`.
-/

open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace MinimalModel

/-- The structure sheaf of the complex line. -/
abbrev lineSheaf := analyticRestrictionPresheafCommRing ℂ complexLineLocalModel.A

/-- The point `w` of the complex line. -/
def linePoint (w : ℂ) : complexLineLocalModel.A := ⟨fun _ => w, mem_univ _⟩

/-- Each point of the line is the point given by its coordinate. -/
theorem linePoint_val_zero (y : complexLineLocalModel.A) : linePoint (y.1 0) = y :=
  Subtype.ext (funext fun i => by fin_cases i; rfl)

/-- The point `w` of the line depends continuously on `w`. -/
theorem continuous_linePoint : Continuous linePoint :=
  (continuous_pi fun _ => continuous_id).subtype_mk _

/-- A function on `ℂ¹` that is holomorphic at `(w)` gives a function on `ℂ` that is holomorphic at `w`. -/
theorem analyticAt_comp_const {F : (Fin 1 → ℂ) → ℂ} {w : ℂ} (hF : AnalyticAt ℂ F (fun _ => w)) :
    AnalyticAt ℂ (fun v : ℂ => F (fun _ => v)) w :=
  hF.comp ((ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℂ ℂ).analyticAt w)

/-- The coordinate of the line minus its value at `p`, as a global section. -/
def lineCoordSub (p : complexLineLocalModel.A) : lineSheaf.obj (op ⊤) :=
  ⟨fun y => y.1.1 0 - p.1 0, complexLineLocalModel.restrict_mem_sectionsSubring
    (f := fun z => z 0 - p.1 0) (fun z hz => (analyticOnNhd_coord 0 _ z hz).sub analyticAt_const) ⊤⟩

/-- The uniformizer at `p`: the germ at `p` of the coordinate minus its value at `p`. -/
def lineUniformizer (p : complexLineLocalModel.A) : lineSheaf.stalk p :=
  lineSheaf.germ ⊤ p trivial (lineCoordSub p)

/-- An open set of the line that contains `p` contains a point other than `p`. -/
theorem exists_ne_mem (p : complexLineLocalModel.A) (W : Opens (TopCat.of complexLineLocalModel.A))
    (hp : p ∈ W) : ∃ w : ℂ, w ≠ p.1 0 ∧ linePoint w ∈ W := by
  have h : linePoint ⁻¹' (W : Set complexLineLocalModel.A) ∈ 𝓝 (p.1 0) :=
    continuous_linePoint.continuousAt.preimage_mem_nhds
      (W.isOpen.mem_nhds (by rwa [linePoint_val_zero]))
  have h2 : ∀ᶠ w in 𝓝[≠] (p.1 0), w ∈ linePoint ⁻¹' (W : Set complexLineLocalModel.A) ∧
      w ≠ p.1 0 :=
    (eventually_nhdsWithin_of_eventually_nhds h).and self_mem_nhdsWithin
  obtain ⟨w, hw, hne⟩ := h2.exists
  exact ⟨w, hne, hw⟩

/-- The powers of the uniformizer are not zero, because the coordinate minus its value at `p` is not zero near `p`. -/
theorem lineUniformizer_pow_ne_zero (p : complexLineLocalModel.A) (k : ℕ) :
    lineUniformizer p ^ k ≠ 0 := by
  intro h
  have h0 : lineSheaf.germ ⊤ p trivial 0 = 0 := map_zero _
  rw [lineUniformizer, ← map_pow, ← h0] at h
  obtain ⟨W, hpW, hWU, hWU', hW⟩ := analyticRestrictionSheafCommRing.exists_forall_of_germ_eq _ _ _ _ h
  obtain ⟨w, hw, hwW⟩ := exists_ne_mem p W hpW
  have := hW ⟨linePoint w, hwW⟩
  change (w - p.1 0) ^ k = 0 at this
  exact hw (sub_eq_zero.mp (eq_zero_of_pow_eq_zero this))

/-- The germ at `p` of the coordinate minus its value at `p`, restricted to an open set `W`, is the uniformizer. -/
theorem germ_lineCoordSub (p : complexLineLocalModel.A) (W : Opens (TopCat.of complexLineLocalModel.A))
    (hpW : p ∈ W) :
    lineSheaf.germ W p hpW (lineSheaf.map (homOfLE le_top).op (lineCoordSub p)) =
      lineUniformizer p := by
  exact lineSheaf.germ_res_apply (homOfLE le_top) p hpW (lineCoordSub p)

/-- Each germ on the line is zero, or a unit times a power of the uniformizer. -/
theorem lineStalk_eq_zero_or (p : complexLineLocalModel.A) (s : lineSheaf.stalk p) :
    s = 0 ∨ ∃ (u : lineSheaf.stalk p) (k : ℕ), IsUnit u ∧ s = u * lineUniformizer p ^ k := by
  obtain ⟨U, hpU, f, rfl⟩ := lineSheaf.exists_germ_eq s
  obtain ⟨V, hV, hpV, F, hF, hfF⟩ := f.2 ⟨p, hpU⟩
  set p0 := p.1 0
  have hpe : (fun _ : Fin 1 => p0) = p.1 := congrArg Subtype.val (linePoint_val_zero p)
  set G : ℂ → ℂ := fun v => F (fun _ => v) with hGdef
  have hG : AnalyticAt ℂ G p0 := analyticAt_comp_const (by rw [hpe]; exact hF _ hpV)
  have hFG : ∀ y : U, y.1.1 ∈ V → f.1 y = G (y.1.1 0) := fun y hy => by
    rw [hfF y hy, hGdef]
    exact congrArg F (congrArg Subtype.val (linePoint_val_zero y.1)).symm
  have hopen : ∀ T : Set ℂ, IsOpen T →
      IsOpen (Subtype.val ⁻¹' (V ∩ (fun z : Fin 1 → ℂ => z 0) ⁻¹' T) : Set complexLineLocalModel.A) :=
    fun T hT => isOpen_induced (hV.inter (hT.preimage (continuous_apply 0)))
  have h0 : lineSheaf.germ ⊤ p trivial 0 = 0 := map_zero _
  by_cases htop : analyticOrderAt G p0 = ⊤
  · obtain ⟨T, hT0, hT, hpT⟩ := eventually_nhds_iff.mp (analyticOrderAt_eq_top.mp htop)
    let W : Opens (TopCat.of complexLineLocalModel.A) := U ⊓ ⟨_, hopen T hT⟩
    have hpW : p ∈ W := ⟨hpU, hpV, hpT⟩
    left
    rw [← h0]
    refine analyticRestrictionSheafCommRing.germ_eq_of_forall (W := W) inf_le_left le_top hpW f 0 fun y => ?_
    rw [hFG _ y.2.2.1]
    exact hT0 _ y.2.2.2
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    obtain ⟨g, hg, hg0, hGg⟩ := hG.analyticOrderAt_eq_natCast.mp hk.symm
    obtain ⟨T, hT0, hT, hpT⟩ := eventually_nhds_iff.mp
      ((hGg.and hg.eventually_analyticAt).and (hg.continuousAt.eventually_ne hg0))
    let W : Opens (TopCat.of complexLineLocalModel.A) := U ⊓ ⟨_, hopen T hT⟩
    have hpW : p ∈ W := ⟨hpU, hpV, hpT⟩
    let h : lineSheaf.obj (op W) := ⟨fun y => g (y.1.1 0), fun y =>
      ⟨(fun z : Fin 1 → ℂ => z 0) ⁻¹' T, hT.preimage (continuous_apply 0), y.2.2.2,
        fun z => g (z 0), fun z hz => AnalyticAt.comp (g := g) (f := fun z : Fin 1 → ℂ => z 0) (hT0 _ hz).1.2
          (analyticOnNhd_coord 0 univ z (mem_univ _)),
        fun _ _ => rfl⟩⟩
    have hu : IsUnit (lineSheaf.germ W p hpW h) := by
      rw [analyticRestrictionSheafCommRing.isUnit_stalk_iff, analyticRestrictionSheafCommRing.eval_germ]
      exact hg0
    refine Or.inr ⟨_, k, hu, ?_⟩
    rw [← germ_lineCoordSub p W hpW, ← map_pow, ← map_mul]
    refine analyticRestrictionSheafCommRing.germ_eq_of_forall (W := W) inf_le_left le_rfl hpW f _ fun y => ?_
    rw [hFG _ y.2.2.1, (hT0 _ y.2.2.2).1.1, smul_eq_mul, mul_comm]
    rfl

/-- The uniformizer is not zero. -/
theorem lineUniformizer_ne_zero (p : complexLineLocalModel.A) : lineUniformizer p ≠ 0 := by
  simpa using lineUniformizer_pow_ne_zero p 1

/-- The uniformizer is not a unit, because it vanishes at `p`. -/
theorem not_isUnit_lineUniformizer (p : complexLineLocalModel.A) :
    ¬ IsUnit (lineUniformizer p) := by
  rw [lineUniformizer, analyticRestrictionSheafCommRing.isUnit_stalk_iff, not_not]
  exact (analyticRestrictionSheafCommRing.eval_germ _ _ _ _).trans (sub_self (p.1 0))

/-- The local ring of the line at a point has no zero divisors. -/
instance (p : complexLineLocalModel.A) : NoZeroDivisors (lineSheaf.stalk p) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    rcases lineStalk_eq_zero_or p a with ha | ⟨u, k, hu, rfl⟩
    · exact Or.inl ha
    rcases lineStalk_eq_zero_or p b with hb | ⟨v, m, hv, rfl⟩
    · exact Or.inr hb
    exfalso
    have h : u * v * lineUniformizer p ^ (k + m) = 0 := by rw [← hab]; ring
    exact lineUniformizer_pow_ne_zero p (k + m) ((hu.mul hv).mul_right_eq_zero.mp h)

/-- The local ring of the line at a point is a domain. -/
instance (p : complexLineLocalModel.A) : IsDomain (lineSheaf.stalk p) :=
  NoZeroDivisors.to_isDomain _

/-- The uniformizer divides each germ that is not a unit. -/
theorem lineUniformizer_dvd (p : complexLineLocalModel.A) {a : lineSheaf.stalk p}
    (ha : ¬ IsUnit a) : lineUniformizer p ∣ a := by
  rcases lineStalk_eq_zero_or p a with rfl | ⟨u, k, hu, rfl⟩
  · exact dvd_zero _
  · cases k with
    | zero => exact absurd (by simpa using hu) ha
    | succ k => exact Dvd.intro_left (u * lineUniformizer p ^ k) (by ring)

/-- The uniformizer is a prime element. -/
theorem prime_lineUniformizer (p : complexLineLocalModel.A) : Prime (lineUniformizer p) := by
  refine ⟨lineUniformizer_ne_zero p, not_isUnit_lineUniformizer p, fun a b hab => ?_⟩
  by_contra h
  rw [not_or] at h
  have ha : IsUnit a := by_contra fun ha => h.1 (lineUniformizer_dvd p ha)
  have hb : IsUnit b := by_contra fun hb => h.2 (lineUniformizer_dvd p hb)
  exact not_isUnit_lineUniformizer p (isUnit_of_dvd_unit hab (ha.mul hb))

/-- The local ring of the line at a point is a discrete valuation ring: each germ that is not zero is a unit times a power of the uniformizer. -/
instance (p : complexLineLocalModel.A) : IsDiscreteValuationRing (lineSheaf.stalk p) :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨lineUniformizer p, (prime_lineUniformizer p).irreducible, fun {x} hx => by
      obtain ⟨u, k, hu, rfl⟩ := (lineStalk_eq_zero_or p x).resolve_left hx
      exact ⟨k, hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩⟩

/-- F2: the complex line is normal. -/
theorem complexLineComplexSpace_isNormal : complexLineComplexSpace.IsNormal := fun p => by
  let q : complexLineLocalModel.A := p
  exact ⟨inferInstanceAs (IsDomain (lineSheaf.stalk q)),
    inferInstanceAs (IsIntegrallyClosed (lineSheaf.stalk q))⟩

/-- F2: the complex line has dimension one at each point. -/
theorem complexLineComplexSpace_dimAt (p : complexLineComplexSpace.toLocallyRingedSpace) :
    complexLineComplexSpace.dimAt p = 1 := by
  let q : complexLineLocalModel.A := p
  exact IsDiscreteValuationRing.ringKrullDim_eq_one (lineSheaf.stalk q)

/-- F2: the complex line has dimension one. -/
theorem complexLineComplexSpace_dim : complexLineComplexSpace.dim = 1 := by
  have : Nonempty complexLineComplexSpace.toLocallyRingedSpace := ⟨linePoint 0⟩
  simp [ReducedComplexSpace.dim, complexLineComplexSpace_dimAt]

/-- F2: each point of the complex line is regular. -/
theorem complexLineComplexSpace_isRegularAt (p : complexLineComplexSpace.toLocallyRingedSpace) :
    complexLineComplexSpace.IsRegularAt p :=
  ComplexLocalModel.isRegularAt_ofOpen isOpen_univ p

/-- The structure sheaf of the cusp. -/
abbrev cuspSheaf := analyticRestrictionPresheafCommRing ℂ cuspLocalModel.A

/-- The map `s ↦ (s², s³)` from `ℂ` to `ℂ²`. -/
def cuspCurve (s : ℂ) : Fin 2 → ℂ := ![s ^ 2, s ^ 3]

/-- The point `(s², s³)` of the cusp. -/
def cuspPoint (s : ℂ) : cuspLocalModel.A :=
  ⟨cuspCurve s, (mem_cuspLocalModel _).mpr (by simp [cuspCurve]; ring)⟩

/-- The point `(0, 0)` of the cusp is the origin. -/
theorem cuspPoint_zero : cuspPoint 0 = cuspOrigin :=
  Subtype.ext (funext fun i => by fin_cases i <;> simp [cuspPoint, cuspCurve, cuspOrigin])

/-- The map `s ↦ (s², s³)` is continuous. -/
theorem continuous_cuspCurve : Continuous cuspCurve :=
  continuous_pi fun i => by fin_cases i <;> simp [cuspCurve] <;> fun_prop

/-- The point `(s², s³)` of the cusp depends continuously on `s`. -/
theorem continuous_cuspPoint : Continuous cuspPoint :=
  continuous_cuspCurve.subtype_mk _

/-- The derivative of `s ↦ (s², s³)` at `0` is zero. -/
theorem hasDerivAt_cuspCurve_zero : HasDerivAt cuspCurve 0 0 := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · have h := hasDerivAt_pow 2 (0 : ℂ)
    norm_num at h
    exact h
  · have h := hasDerivAt_pow 3 (0 : ℂ)
    norm_num at h
    exact h

/-- The coordinate `z₁` as a global section of the structure sheaf of the cusp. -/
def cuspCoord₁ : cuspSheaf.obj (op ⊤) :=
  ⟨fun x => x.1.1 1, cuspLocalModel.restrict_mem_sectionsSubring (analyticOnNhd_coord 1 _) ⊤⟩

/-- The germ of `z₀` at the origin of the cusp. -/
def cuspGerm₀ : cuspSheaf.stalk cuspOrigin :=
  cuspSheaf.germ ⊤ cuspOrigin trivial cuspCoord

/-- The germ of `z₁` at the origin of the cusp. -/
def cuspGerm₁ : cuspSheaf.stalk cuspOrigin :=
  cuspSheaf.germ ⊤ cuspOrigin trivial cuspCoord₁

/-- The germs of the coordinates at the origin satisfy the equation of the cusp. -/
theorem cuspGerm₁_sq : cuspGerm₁ ^ 2 = cuspGerm₀ ^ 3 := by
  have h : cuspCoord₁ ^ 2 = cuspCoord ^ 3 :=
    Subtype.ext (funext fun y => (mem_cuspLocalModel _).mp y.1.2)
  calc cuspGerm₁ ^ 2 = cuspSheaf.germ ⊤ cuspOrigin trivial (cuspCoord₁ ^ 2) := (map_pow _ _ _).symm
    _ = cuspSheaf.germ ⊤ cuspOrigin trivial (cuspCoord ^ 3) := by rw [h]
    _ = cuspGerm₀ ^ 3 := map_pow _ _ _

/-- An open set of the cusp that contains the origin contains the points `(s², s³)` for `s` near `0`. -/
theorem eventually_cuspPoint_mem (W : Opens (TopCat.of cuspLocalModel.A)) (hW : cuspOrigin ∈ W) :
    ∀ᶠ s in 𝓝 (0 : ℂ), cuspPoint s ∈ W :=
  continuous_cuspPoint.continuousAt.preimage_mem_nhds
    (W.isOpen.mem_nhds (by rwa [cuspPoint_zero]))

/-- The germ of `z₀` at the origin is not zero, because `z₀` is not zero at the points `(s², s³)` with `s ≠ 0`. -/
theorem cuspGerm₀_ne_zero : cuspGerm₀ ≠ 0 := by
  intro h
  have h0 : cuspSheaf.germ ⊤ cuspOrigin trivial 0 = 0 := map_zero _
  rw [cuspGerm₀, ← h0] at h
  obtain ⟨W, hW, hWU, hWU', hfW⟩ := analyticRestrictionSheafCommRing.exists_forall_of_germ_eq _ _ _ _ h
  obtain ⟨s, hsW, hs⟩ := ((eventually_nhdsWithin_of_eventually_nhds (eventually_cuspPoint_mem W hW)).and
    (self_mem_nhdsWithin (s := ({0}ᶜ : Set ℂ)))).exists
  have := hfW ⟨cuspPoint s, hsW⟩
  change s ^ 2 = 0 at this
  exact hs (eq_zero_of_pow_eq_zero this)

/-- The function `z₁ / z₀` is not holomorphic at the origin of the cusp: on the cusp, it is `s` at the point `(s², s³)`, and `s` is not a holomorphic function of `(s², s³)`. -/
theorem not_exists_mul_cuspGerm₀ : ¬ ∃ h : cuspSheaf.stalk cuspOrigin, h * cuspGerm₀ = cuspGerm₁ := by
  rintro ⟨h, hh⟩
  obtain ⟨U, hU, f, rfl⟩ := cuspSheaf.exists_germ_eq h
  have hres : cuspGerm₀ =
      cuspSheaf.germ U cuspOrigin hU (cuspSheaf.map (homOfLE le_top).op cuspCoord) :=
    (cuspSheaf.germ_res_apply (homOfLE le_top) cuspOrigin hU cuspCoord).symm
  rw [hres, ← map_mul, cuspGerm₁] at hh
  obtain ⟨W, hW, hWU, hWU', hfW⟩ := analyticRestrictionSheafCommRing.exists_forall_of_germ_eq _ _ _ _ hh
  obtain ⟨V, hV, h0V, F, hF, hfF⟩ := f.2 ⟨cuspOrigin, hU⟩
  have h0V' : cuspCurve 0 ∈ V := by
    rw [show cuspCurve 0 = cuspOrigin.1 from congrArg Subtype.val cuspPoint_zero]
    exact h0V
  have hN : ∀ᶠ s in 𝓝 (0 : ℂ), cuspPoint s ∈ W ∧ cuspCurve s ∈ V :=
    (eventually_cuspPoint_mem W hW).and
      (continuous_cuspCurve.continuousAt.preimage_mem_nhds (hV.mem_nhds h0V'))
  have hFs : ∀ᶠ s in 𝓝 (0 : ℂ), F (cuspCurve s) * s ^ 2 = s ^ 3 := by
    filter_upwards [hN] with s hs
    have h1 := hfW ⟨cuspPoint s, hs.1⟩
    have h2 := hfF ⟨cuspPoint s, hWU hs.1⟩ hs.2
    change f.1 ⟨cuspPoint s, hWU hs.1⟩ * s ^ 2 = s ^ 3 at h1
    rwa [h2] at h1
  have hg : ContinuousAt (fun s => F (cuspCurve s)) 0 :=
    (hF _ h0V').continuousAt.comp continuous_cuspCurve.continuousAt
  have hne : ∀ᶠ s in 𝓝[≠] (0 : ℂ), F (cuspCurve s) = s := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hFs, self_mem_nhdsWithin] with s hs hs0
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
    rw [← mul_left_inj' hs2, hs]
    ring
  have hg0 : F (cuspCurve 0) = 0 :=
    tendsto_nhds_unique (hg.tendsto.mono_left nhdsWithin_le_nhds)
      ((continuous_id.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds |>.congr' (hne.mono fun _ h => h.symm))
  have heq : (fun s => F (cuspCurve s)) =ᶠ[𝓝 0] id := by
    filter_upwards [hFs] with s hs
    by_cases hs0 : s = 0
    · rw [hs0, hg0]; rfl
    · have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
      rw [id, ← mul_left_inj' hs2, hs]
      ring
  have h1 : HasDerivAt (fun s => F (cuspCurve s)) 1 0 := (hasDerivAt_id 0).congr_of_eventuallyEq heq
  have h2 : HasDerivAt (fun s => F (cuspCurve s)) 0 0 := by
    have h := ((hF _ h0V').differentiableAt.hasFDerivAt).comp_hasDerivAt (0 : ℂ)
      hasDerivAt_cuspCurve_zero
    rw [map_zero] at h
    exact h
  exact one_ne_zero (h1.unique h2)

/-- F2: the cusp is not normal at the origin. The element `z₁ / z₀` of the field of fractions of the local ring is integral, because its square is `z₀`, but it is not in the local ring. -/
theorem cuspComplexSpace_not_isNormalAt : ¬ cuspComplexSpace.IsNormalAt cuspOrigin := by
  rintro ⟨hdom, hic⟩
  let R := cuspSheaf.stalk cuspOrigin
  have : IsDomain R := hdom
  have : IsIntegrallyClosed R := hic
  let K := FractionRing R
  have hx0 : cuspGerm₀ ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero cuspGerm₀_ne_zero
  let t : K := IsLocalization.mk' K cuspGerm₁ ⟨cuspGerm₀, hx0⟩
  have ht : t * algebraMap R K cuspGerm₀ = algebraMap R K cuspGerm₁ :=
    IsLocalization.mk'_spec K _ _
  have ha0 : algebraMap R K cuspGerm₀ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hx0
  have ht2 : t ^ 2 = algebraMap R K cuspGerm₀ := by
    have h : t ^ 2 * algebraMap R K cuspGerm₀ ^ 2 =
        algebraMap R K cuspGerm₀ * algebraMap R K cuspGerm₀ ^ 2 := by
      rw [← mul_pow, ht, ← map_pow, cuspGerm₁_sq, map_pow]
      ring
    exact mul_right_cancel₀ (pow_ne_zero 2 ha0) h
  have hint : IsIntegral R t :=
    ⟨Polynomial.X ^ 2 - Polynomial.C cuspGerm₀, Polynomial.monic_X_pow_sub_C _ two_ne_zero,
      by simp [ht2]⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine not_exists_mul_cuspGerm₀ ⟨y, IsFractionRing.injective R K ?_⟩
  rw [map_mul, hy, ht]

/-- F2: the cusp is not normal. -/
theorem cuspComplexSpace_not_isNormal : ¬ cuspComplexSpace.IsNormal :=
  fun h => cuspComplexSpace_not_isNormalAt (h _)

end MinimalModel
