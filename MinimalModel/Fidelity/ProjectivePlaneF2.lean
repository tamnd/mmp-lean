/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectivePlaneCanonical
import MinimalModel.Fidelity.Surfaces
import MinimalModel.ForMathlib.MvPolynomialPoint
import MinimalModel.ForMathlib.PlaceOfTranscendental

/-!
# Fidelity: the checks F2 of S11 and S12 on the projective plane

Check F2 of spec 06.3 asks for an instance of the hypotheses of each statement. This file gives instances of S11 and S12 on the projective plane `ℙ²` over a field `k` of characteristic zero. The model is `(ℙ², 0)` with the canonical divisor `K = -3 L` (`projectivePlanePairModel`).

* The degree of a curve is not negative (`planeCurveDegree_nonneg`). So the cone of curves of `ℙ²` is the ray of the class of a line `L` (`mem_coneOfCurves_projectivePlane_iff`).
* F2 for S11: the model `(ℙ², 0)` is a smooth projective surface, and the conclusion of the cone theorem holds for it, with the one ray of `L`. The cone of curves is this ray, and `K · L = -3 < 0` (`projectivePlanePairModel_surfaceConeTheorem`).
* Let `k` also be algebraically closed. The degree of each curve is positive (`planeCurveDegree_pos`). The residue field at a curve is not `k`, so a coordinate `t` of a chart is transcendental. A place at a pole of `t` has its centre outside of the chart, and the order of the curve at this place is positive.
* F2 for S12: let `k` be algebraically closed. The structure morphism `ℙ² → Spec k` is a contraction (`isContraction_projectivePlane_str`), because the global functions on `ℙ²` are the constants. It contracts each curve, and the class of each curve is a positive multiple of the class of `L`. The divisor `-K = 3 L` is ample. So `(ℙ², 0)` is a Mori fibre space (`projectivePlanePairModel_isMoriFibreSpace`), and the identity of `ℙ²` is an output of the program for surfaces (`projectivePlanePairModel_surfaceMMP`). The model is not minimal, because `K · L < 0` (`projectivePlanePairModel_not_isMinimal`).

The general facts are in `MinimalModel/ForMathlib/PlaceOfTranscendental.lean` (a place at a zero of a transcendental element) and `MinimalModel/ForMathlib/MvPolynomialPoint.lean` (the ideal of a rational point).
-/

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The degree of a curve is not negative -/

section Nonneg

variable {C : Curve (projectivePlane k)}

/-- Let `p` be a centre of the place `w`, and let `p` be the point `y` of the chart `j`. Then `w` is less than one on the residue of the germ of each polynomial `f` in the prime ideal of `y`. -/
theorem Place.lt_one_chartGerm (w : Place C) {p : (projectivePlane k).toScheme} {h : C.1 ⤳ p}
    (hc : IsPlaceCentre w p h) {j : Fin 3} {y : (affinePlane k).toScheme} (hy : chartHom j y = p)
    (h' : C.1 ⤳ chartHom j y) {f : PlaneRing k} (hf : f ∈ (toPlanePrime y).asIdeal) :
    w.1 ((projectivePlane k).toScheme.residue C.1 (chartGerm j y h' f)) < 1 := by
  subst hy
  refine hc.2 ((stalkRingEquivOfIsOpenImmersion (chartHom j) y).symm (algebraMap _ _ f)) ?_
  have hm : algebraMap (PlaneRing k) ((affinePlane k).toScheme.presheaf.stalk y) f ∈
      IsLocalRing.maximalIdeal _ :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (toPlanePrime y).asIdeal f).mpr hf
  refine (IsLocalRing.mem_maximalIdeal _).mpr fun hu => (IsLocalRing.mem_maximalIdeal _).mp hm ?_
  have := hu.map (stalkRingEquivOfIsOpenImmersion (chartHom j) y)
  rwa [RingEquiv.apply_symm_apply] at this

/-- The order of `Xᵢ / Xⱼ` at a place is not negative. Here `i` is the first chart of the curve, and `j` is the first chart of the centre of the place. -/
theorem placeOrder_nonneg (w : Place C) : 0 ≤ placeOrder w := by
  obtain ⟨h, hc⟩ := w.isPlaceCentre_centre
  obtain ⟨y, hy⟩ := mem_range_firstChart w.centre
  have hC : C.1 ∈ Set.range (planeChart k (firstChart w.centre)) :=
    h.mem_open (planeChart k _).opensRange.isOpen ⟨y, hy⟩
  have hle : w.1 ((projectivePlane k).toScheme.residue C.1
      (curveGerm C.1 (firstChart w.centre))) ≤ 1 := by
    rw [curveGerm, dite_eq_left_of_eq_true (eq_true hC),
      chartGerm_eq _ _ (h.trans (specializes_of_eq hy.symm))]
    exact Place.le_one_chartGerm w hc hy _ _
  have hne : w.1 ((projectivePlane k).toScheme.residue C.1
      (curveGerm C.1 (firstChart w.centre))) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (residue_curveGerm_ne_zero _ _)
  have hlog := (WithZero.log_le_log hne one_ne_zero).mpr hle
  rw [WithZero.log_one] at hlog
  rw [placeOrder_eq]
  omega

/-- The degree of a curve of `ℙ²` is not negative. -/
theorem planeCurveDegree_nonneg (C : Curve (projectivePlane k)) : 0 ≤ planeCurveDegree C :=
  finsum_nonneg fun w => mul_nonneg (placeOrder_nonneg w) (Nat.cast_nonneg _)

end Nonneg

/-! ## The cone of curves of the projective plane -/

section Cone

variable (k) in
/-- The line `X₀ = 0` as an `ℝ`-Cartier divisor. -/
def lineRC : RCartier (projectivePlane k) :=
  ⟨Divisor.toReal (Finsupp.single (planeLine k 0) (1 : ℤ)),
    Submodule.subset_span ⟨_, isCartier_projectivePlane _, rfl⟩⟩

/-- The class `D ↦ deg D` takes the value one on a line. -/
theorem degreeClass_lineRC : degreeClass k (lineRC k) = 1 := by
  change planeDegreeReal k (Divisor.toReal (Finsupp.single (planeLine k 0) (1 : ℤ))) = 1
  rw [planeDegreeReal_toReal, planeDegree_planeLine, Int.cast_one]

variable [CharZero k]

/-- The class of the line `X₁ = 0` is the class `D ↦ deg D`. -/
theorem curveClass_lineCurve : (planeIntersectionData k).curveClass (lineCurve k) = degreeClass k := by
  rw [curveClass_projectivePlane, planeCurveDegree_lineCurve, Int.cast_one, one_smul]

/-- Each class of the cone of curves of `ℙ²` is in the ray of the class of the line `X₁ = 0`. -/
theorem mem_ray_of_mem_coneOfCurves_projectivePlane {z : CurveSpace (projectivePlane k)}
    (hz : z ∈ (planeIntersectionData k).coneOfCurves) :
    z ∈ ray ((planeIntersectionData k).curveClass (lineCurve k)) := by
  rw [curveClass_lineCurve]
  set c := degreeClass k
  have hc : c (lineRC k) = 1 := degreeClass_lineRC
  have hclosed : IsClosed (ray c) := by
    have h : ray c = (⋂ D, {y : CurveSpace (projectivePlane k) | y D = y (lineRC k) * c D}) ∩
        {y | 0 ≤ y (lineRC k)} := by
      ext y
      simp only [ray, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨fun D => ?_, ?_⟩
        · rw [Pi.smul_apply, Pi.smul_apply, hc, smul_eq_mul, smul_eq_mul, mul_one]
        · rwa [Pi.smul_apply, hc, smul_eq_mul, mul_one]
      · rintro ⟨h1, h2⟩
        exact ⟨y (lineRC k), h2, funext fun D => by rw [h1 D, Pi.smul_apply, smul_eq_mul]⟩
    rw [h]
    exact (isClosed_iInter fun D => isClosed_eq (continuous_apply D)
      ((continuous_apply (lineRC k)).mul continuous_const)).inter
      (isClosed_le (continuous_const : Continuous fun _ : CurveSpace (projectivePlane k) => (0 : ℝ))
        (continuous_apply (lineRC k)))
  have hle : Submodule.span (Nonneg ℝ) (Set.range (planeIntersectionData k).curveClass) ≤
      Submodule.span (Nonneg ℝ) {c} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨C, rfl⟩
    refine Submodule.mem_span_singleton.mpr
      ⟨⟨(planeCurveDegree C : ℝ), by exact_mod_cast planeCurveDegree_nonneg C⟩, ?_⟩
    rw [curveClass_projectivePlane]
    rfl
  have hsub : (Submodule.span (Nonneg ℝ) (Set.range (planeIntersectionData k).curveClass) :
      Set (CurveSpace (projectivePlane k))) ⊆ ray c := by
    intro y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hle hy)
    exact ⟨a.1, a.2, rfl⟩
  exact closure_minimal hsub hclosed hz

/-- The class of the line `X₁ = 0` is in the cone of curves. -/
theorem curveClass_lineCurve_mem_coneOfCurves :
    (planeIntersectionData k).curveClass (lineCurve k) ∈ (planeIntersectionData k).coneOfCurves :=
  subset_closure (Submodule.subset_span ⟨lineCurve k, rfl⟩)

/-- The cone of curves of `ℙ²` is the ray of the class of the line `X₁ = 0`. -/
theorem mem_coneOfCurves_projectivePlane_iff (z : CurveSpace (projectivePlane k)) :
    z ∈ (planeIntersectionData k).coneOfCurves ↔
      z ∈ ray ((planeIntersectionData k).curveClass (lineCurve k)) := by
  refine ⟨mem_ray_of_mem_coneOfCurves_projectivePlane, ?_⟩
  rintro ⟨t, ht, rfl⟩
  exact (planeIntersectionData k).coneOfCurves.smul_mem ht curveClass_lineCurve_mem_coneOfCurves

/-- The conclusion of the cone theorem holds for `(ℙ², 0)`, with the line `L` given by `X₁ = 0`: the cone of curves is the ray of `[L]`, the ray is extremal and `K · L = -3 < 0`. -/
theorem projectivePlanePairModel_coneDecomposition :
    ConeDecomposition (projectivePlanePairModel k) := by
  let C0 : Curve (projectivePlane k) := lineCurve k
  have hneg : (projectivePlanePairModel k).I.dot (projectivePlanePairModel k).P.KΔ C0 < 0 := by
    change (planeIntersectionData k).dot (projectivePlanePair k).KΔ (lineCurve k) < 0
    rw [dot_projectivePlaneCanonical_lineCurve]
    norm_num
  have hmem := curveClass_lineCurve_mem_coneOfCurves (k := k)
  refine ⟨PUnit.{u + 1}, inferInstance, fun _ => C0, fun _ => hneg, fun z => ⟨fun hz => ?_, ?_⟩,
    fun _ => ⟨⟨(planeIntersectionData k).curveClass C0, hmem, ?_, ?_⟩, rfl⟩,
    fun _ _ _ _ => Set.toFinite _⟩
  · obtain ⟨t, ht, rfl⟩ := mem_ray_of_mem_coneOfCurves_projectivePlane hz
    refine ⟨0, (planeIntersectionData k).coneOfCurves.zero_mem, le_rfl, Finset.univ,
      fun _ => t, fun _ => ht, ?_⟩
    rw [zero_add, Finset.univ_unique, Finset.sum_singleton]
    rfl
  · rintro ⟨y, hy, -, s, t, ht, rfl⟩
    refine (planeIntersectionData k).coneOfCurves.add_mem hy
      ((planeIntersectionData k).coneOfCurves.sum_mem fun i _ => ?_)
    exact (planeIntersectionData k).coneOfCurves.smul_mem (ht i) hmem
  · intro h0
    have h1 := congrFun h0 (lineRC k)
    rw [curveClass_lineCurve, degreeClass_lineRC] at h1
    exact one_ne_zero h1
  · intro a b ha hb _
    exact ⟨mem_ray_of_mem_coneOfCurves_projectivePlane ha,
      mem_ray_of_mem_coneOfCurves_projectivePlane hb⟩

/-- F2 for S11: the model `(ℙ², 0)` is a smooth projective surface, and the conclusion of the cone theorem holds for it. The cone of curves is the one ray of the class of the line `L` given by `X₁ = 0`, and `K · L = -3`. -/
theorem projectivePlanePairModel_surfaceConeTheorem :
    (projectivePlanePairModel k).IsSmoothSurface ∧ ConeDecomposition (projectivePlanePairModel k) ∧
      (∀ z, z ∈ (projectivePlanePairModel k).I.coneOfCurves ↔
        z ∈ ray ((projectivePlanePairModel k).I.curveClass (lineCurve k))) ∧
      (projectivePlanePairModel k).I.dot (projectivePlanePairModel k).P.KΔ (lineCurve k) = -3 :=
  ⟨projectivePlanePairModel_isSmoothSurface, projectivePlanePairModel_coneDecomposition,
    mem_coneOfCurves_projectivePlane_iff, dot_projectivePlaneCanonical_lineCurve⟩

end Cone

/-! ## The degree of a curve is positive -/

section Pos

/-- At a curve `C` of `ℙ²`, the map from `k` to the residue field is not onto. Otherwise the coordinates of a chart are constants at `C`, so `C` is a closed point of the chart. -/
theorem not_surjective_toResidueField (C : Curve (projectivePlane k)) :
    ¬Function.Surjective ((projectivePlane k).toResidueField C.1) := by
  intro hsurj
  have h0 : 0 < Order.height C.1 := by
    rw [C.2]
    exact zero_lt_one
  obtain ⟨z, hz⟩ := not_isMin_iff.mp (Order.height_pos.mp h0)
  obtain ⟨j, y', rfl⟩ := exists_mem_range_planeChart k z
  have hCz : C.1 ⤳ planeChart k j y' := hz.le
  obtain ⟨yC, hyC⟩ : C.1 ∈ Set.range (planeChart k j) :=
    hCz.mem_open (planeChart k j).opensRange.isOpen ⟨y', rfl⟩
  have hc : ∀ l : Fin 2, ∃ c : k, (X l - MvPolynomial.C c : PlaneRing k) ∈ (toPlanePrime yC).asIdeal := fun l => by
    obtain ⟨c, hc⟩ := hsurj ((projectivePlane k).toScheme.residue C.1
      (chartGerm j yC (specializes_of_eq hyC.symm) (X l)))
    refine ⟨c, (residue_chartGerm_eq_zero_iff j yC hyC _).mp ?_⟩
    rw [map_sub, map_sub, residue_chartGerm_C, hc, sub_self]
  choose c hc using hc
  have hsp : yC ⤳ y' := (planeChart k j).isOpenEmbedding.isInducing.specializes_iff.mp (by
    rw [hyC]
    exact hCz)
  have hle : (toPlanePrime yC).asIdeal ≤ (toPlanePrime y').asIdeal :=
    (PrimeSpectrum.le_iff_specializes (toPlanePrime yC) (toPlanePrime y')).mpr hsp
  have heq : toPlanePrime y' = toPlanePrime yC := PrimeSpectrum.ext (le_antisymm
    (MvPolynomial.le_of_X_sub_C_mem c hc hle (toPlanePrime y').isPrime.ne_top) hle)
  have heq' : y' = yC := heq
  exact hz.ne (by rw [heq']; exact hyC)

variable [IsAlgClosed k] [CharZero k]

/-- Let `k` be algebraically closed of characteristic zero. The degree of a curve `C` of `ℙ²` is positive. Let `i` be the first chart of `C`. A coordinate `t` of the chart `i` is transcendental at `C`, and a place `w` with `w t > 1` has its centre outside of the chart `i`. The order of `Xᵢ / Xⱼ` at `w` is positive, and each other order is not negative. -/
theorem planeCurveDegree_pos (C : Curve (projectivePlane k)) : 0 < planeCurveDegree C := by
  let : Algebra k ((projectivePlane k).toScheme.residueField C.1) :=
    ((projectivePlane k).toResidueField C.1).toAlgebra
  obtain ⟨y, hy⟩ := mem_range_firstChart C.1
  have hs : C.1 ⤳ chartHom (firstChart C.1) y := specializes_of_eq hy.symm
  -- a coordinate of the chart is transcendental at `C`
  have htr : ∃ l : Fin 2, Transcendental k
      ((projectivePlane k).toScheme.residue C.1 (chartGerm (firstChart C.1) y hs (X l))) := by
    by_contra hno
    have halg : ∀ l : Fin 2, IsIntegral k
        ((projectivePlane k).toScheme.residue C.1 (chartGerm (firstChart C.1) y hs (X l))) :=
      fun l => isAlgebraic_iff_isIntegral.mp (not_not.mp fun h => hno ⟨l, h⟩)
    have hint : ∀ f : PlaneRing k, IsIntegral k
        ((projectivePlane k).toScheme.residue C.1 (chartGerm (firstChart C.1) y hs f)) := fun f => by
      induction f using MvPolynomial.induction_on with
      | C a =>
        rw [residue_chartGerm_C]
        exact isIntegral_algebraMap
      | add p q hp hq =>
        rw [map_add, map_add]
        exact hp.add hq
      | mul_X p i hp =>
        rw [map_mul, map_mul]
        exact hp.mul (halg i)
    refine not_surjective_toResidueField C
      (IsAlgClosed.ringHom_bijective_of_isIntegral ((projectivePlane k).toResidueField C.1)
        fun z => ?_).2
    obtain ⟨a, b, hb, hab⟩ := exists_residue_chartGerm (firstChart C.1) y hy z
    have hz : z = (projectivePlane k).toScheme.residue C.1 (chartGerm (firstChart C.1) y hs a) *
        ((projectivePlane k).toScheme.residue C.1 (chartGerm (firstChart C.1) y hs b))⁻¹ := by
      rw [← hab, mul_inv_cancel_right₀ hb]
    rw [hz]
    exact (hint a).mul (isAlgebraic_iff_isIntegral.mp (IsAlgebraic.inv_iff.mpr (hint b).isAlgebraic))
  obtain ⟨l, ht⟩ := htr
  set t := (projectivePlane k).toScheme.residue C.1 (chartGerm (firstChart C.1) y hs (X l))
    with ht_def
  have ht0 : t ≠ 0 := fun h => ht (by
    rw [h]
    exact isAlgebraic_zero)
  have ht' : Transcendental k t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
  -- a place at a pole of `t`
  obtain ⟨h1, h2⟩ := essFiniteType_and_trdeg_residueField C
  obtain ⟨v, hv1, ⟨π, hπ⟩, hvt, hres⟩ := Valuation.exists_lt_one_of_transcendental h2 ht'
  let w : Place C := ⟨v, hv1, π, hπ⟩
  have hvt1 : ¬v t ≤ 1 := fun hle => by
    have h := mul_le_of_le_one_left' (a := v t⁻¹) hle
    rw [← map_mul, mul_inv_cancel₀ ht0, map_one] at h
    exact absurd hvt (not_lt.mpr h)
  -- the centre of `w` is not in the chart `i`
  obtain ⟨h, hc⟩ := w.isPlaceCentre_centre
  have hnot : w.centre ∉ Set.range (planeChart k (firstChart C.1)) := fun ⟨y'', hy''⟩ =>
    hvt1 (by
      rw [ht_def, chartGerm_eq _ hs (h.trans (specializes_of_eq hy''.symm))]
      exact Place.le_one_chartGerm w hc hy'' _ _)
  have hne : firstChart C.1 ≠ firstChart w.centre := fun heq => hnot (by
    rw [heq]
    exact mem_range_firstChart w.centre)
  obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hne
  obtain ⟨yp, hyp⟩ := mem_range_firstChart w.centre
  have hCj : C.1 ∈ Set.range (planeChart k (firstChart w.centre)) :=
    h.mem_open (planeChart k _).opensRange.isOpen ⟨yp, hyp⟩
  have h' : C.1 ⤳ chartHom (firstChart w.centre) yp := h.trans (specializes_of_eq hyp.symm)
  have hX : (X m : PlaneRing k) ∈ (toPlanePrime yp).asIdeal := by
    by_contra hX
    have hmem := (planeChart_mem_range_iff (firstChart w.centre) m yp).mpr hX
    rw [hm, hyp] at hmem
    exact hnot hmem
  -- the order of `Xᵢ / Xⱼ` at `w` is positive
  have hgerm : (projectivePlane k).toScheme.residue C.1 (curveGerm C.1 (firstChart w.centre)) =
      (projectivePlane k).toScheme.residue C.1 (chartGerm (firstChart w.centre) yp h' (X m)) := by
    rw [curveGerm, dite_eq_left_of_eq_true (eq_true hCj), chartGerm_eq _ _ h',
      chartFun_of_succAbove hm]
  have hne0 : w.1 ((projectivePlane k).toScheme.residue C.1
      (curveGerm C.1 (firstChart w.centre))) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (residue_curveGerm_ne_zero _ _)
  have hlt := Place.lt_one_chartGerm w hc hyp h' hX
  rw [← hgerm] at hlt
  have hlog := (WithZero.log_lt_log hne0 one_ne_zero).mpr hlt
  rw [WithZero.log_one] at hlog
  have hord : 0 < placeOrder w := by
    rw [placeOrder_eq]
    omega
  -- the degree of `w` is one
  have hdeg : w.degree = 1 := Place.degree_eq_one w fun a ha => hres a ha
  have hfin : (Function.support fun w' : Place C => placeOrder w' * (w'.degree : ℤ)).Finite :=
    (finite_support_placeOrder C).subset (Function.support_mul_subset_left _ _)
  calc 0 < placeOrder w * (w.degree : ℤ) := by
        rw [hdeg, Nat.cast_one, mul_one]
        exact hord
    _ ≤ planeCurveDegree C :=
        single_le_finsum w hfin fun w' => mul_nonneg (placeOrder_nonneg w') (Nat.cast_nonneg _)

end Pos

/-! ## The structure morphism of the projective plane -/

section Contraction

/-- The global functions on `ℙ²` are the constants: the map from `k` to the global sections is onto. A global function `s` gives a polynomial `f` on the chart `0`. The function `s` has no pole on the line `X₀ = 0`, so `f` has degree zero. -/
theorem toΓ_surjective_projectivePlane : Function.Surjective (projectivePlane k).toΓ := by
  intro s
  have : Nonempty (⊤ : (projectivePlane k).toScheme.Opens) :=
    ⟨⟨genericPoint (projectivePlane k).toScheme, trivial⟩⟩
  obtain ⟨f, hf⟩ : ∃ f : PlaneRing k,
      (Scheme.ΓSpecIso (CommRingCat.of (PlaneRing k))).inv f = (planeChart k 0).appTop s :=
    ⟨_, (Scheme.ΓSpecIso (CommRingCat.of (PlaneRing k))).hom_inv_id_apply _⟩
  have hgerm : (projectivePlane k).toScheme.presheaf.germ ⊤
      (genericPoint (projectivePlane k).toScheme) trivial s = planeFun f := by
    rw [planeFun, RingEquiv.eq_symm_apply]
    refine (functionFieldEquivOfIsOpenImmersion_germ_top (X := (projectivePlane k).toScheme)
      (planeChart k 0) s).trans ?_
    exact (congrArg (ConcreteCategory.hom ((affinePlane k).toScheme.presheaf.germ ⊤
      (genericPoint (affinePlane k).toScheme) trivial)) hf).symm
  have hmem : planeFun f ∈ stalkSubring (planeLine k 0).1 := by
    rw [← hgerm]
    exact RingHom.mem_range.mpr ⟨(projectivePlane k).toScheme.presheaf.germ ⊤ (planeLine k 0).1
      trivial s, Scheme.algebraMap_germ_eq_germToFunctionField (X := (projectivePlane k).toScheme)
      (U := ⊤) (x := (planeLine k 0).1) trivial s⟩
  have hfC : f = MvPolynomial.C (f.coeff 0) := by
    by_cases h0 : f = 0
    · simp [h0]
    · have h1 := (mem_stalkSubring_iff (planeLine k 0) (planeFun_ne_zero h0)).mp hmem
      rw [ordAt_planeFun_planeLine_zero h0] at h1
      exact totalDegree_eq_zero_iff_eq_C.mp (by omega)
  have h2 : algebraMap k (FF (projectivePlane k)) (f.coeff 0) =
      (projectivePlane k).toScheme.presheaf.germ ⊤ (genericPoint (projectivePlane k).toScheme)
        trivial s := by
    rw [hgerm, ← planeFun_C, ← hfC]
  exact ⟨f.coeff 0, Scheme.germToFunctionField_injective (projectivePlane k).toScheme ⊤ h2⟩

/-- The map from `k` to the global sections of `ℙ²` is bijective. -/
theorem toΓ_bijective_projectivePlane : Function.Bijective (projectivePlane k).toΓ :=
  ⟨RingHom.injective _, toΓ_surjective_projectivePlane⟩

/-- The structure morphism `ℙ² → Spec k` gives isomorphisms of the sections over each open set of `Spec k`. The open sets of `Spec k` are `∅` and `Spec k`. -/
theorem isIso_app_projectivePlane_str (U : (Spec (CommRingCat.of k)).Opens) :
    IsIso ((projectivePlane k).str.app U) := by
  have : Subsingleton (Spec (CommRingCat.of k)) :=
    (inferInstance : Subsingleton (pointVariety k).toScheme)
  by_cases hU : (U : Set (Spec (CommRingCat.of k))).Nonempty
  · have hU' : U = ⊤ := SetLike.coe_injective hU.eq_univ
    subst hU'
    have : IsIso ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (projectivePlane k).str.appTop) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr toΓ_bijective_projectivePlane
    exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (CommRingCat.of k)).inv
      (projectivePlane k).str.appTop
  · have hU' : U = ⊥ := SetLike.coe_injective (Set.not_nonempty_iff_eq_empty.mp hU)
    subst hU'
    exact Limits.isIso_of_isTerminal (Spec (CommRingCat.of k)).sheaf.isTerminalOfEmpty
      ((projectivePlane k).toScheme.sheaf.isTerminalOfEqEmpty rfl) _

/-- The structure morphism `ℙ² → Spec k` is a contraction. -/
theorem isContraction_projectivePlane_str :
    IsContraction (Z := pointVariety k) (projectivePlane k).str :=
  ⟨isProjective_projectivePlane, isIso_app_projectivePlane_str⟩

/-- The structure morphism `ℙ² → Spec k` contracts each curve, because `Spec k` is a point. -/
theorem isContracted_projectivePlane_str (C : Curve (projectivePlane k)) :
    IsContracted (projectivePlane k).str C := by
  have : Subsingleton (Spec (CommRingCat.of k)) :=
    (inferInstance : Subsingleton (pointVariety k).toScheme)
  have h : ∀ x : Spec (CommRingCat.of k), IsClosed ({x} : Set (Spec (CommRingCat.of k))) := fun x => by
    rw [show ({x} : Set (Spec (CommRingCat.of k))) = Set.univ from
      Set.eq_univ_of_forall fun p => Subsingleton.elim p x]
    exact isClosed_univ
  exact h _

end Contraction

/-! ## F2 for S12 -/

section MMP

variable [CharZero k]

/-- The model `(ℙ², 0)` is not minimal: `K · L = -3 < 0` for the line `L` given by `X₁ = 0`. -/
theorem projectivePlanePairModel_not_isMinimal : ¬IsMinimal (projectivePlanePairModel k) := by
  intro h
  have h1 := h (lineCurve k)
  change 0 ≤ (planeIntersectionData k).dot (projectivePlanePair k).KΔ (lineCurve k) at h1
  rw [dot_projectivePlaneCanonical_lineCurve] at h1
  norm_num at h1

variable [IsAlgClosed k]

/-- The model `(ℙ², 0)` is a Mori fibre space over `Spec k`. The structure morphism is a contraction to a point, the class of each curve is a positive multiple of the class of a line, and `-K = 3 L` is ample. -/
theorem projectivePlanePairModel_isMoriFibreSpace : IsMoriFibreSpace (projectivePlanePairModel k) := by
  refine ⟨pointVariety k, (projectivePlane k).str, Category.comp_id _,
    isContraction_projectivePlane_str, ?_, ⟨lineCurve k, isContracted_projectivePlane_str _,
      fun C _ => ⟨planeCurveDegree C, Int.cast_pos.mpr (planeCurveDegree_pos C), ?_⟩⟩,
    1, fun _ => 3, fun _ => Finsupp.single (planeLine k 0) 1, one_pos, fun _ => by norm_num,
      fun _ => isRelAmple_planeLine, ?_⟩
  · change (pointVariety k).dim < (projectivePlane k).dim
    rw [pointVariety_dim, projectivePlane_dim]
    norm_num
  · change (planeIntersectionData k).curveClass C =
      (planeCurveDegree C : ℝ) • (planeIntersectionData k).curveClass (lineCurve k)
    rw [curveClass_lineCurve]
    exact curveClass_projectivePlane C
  · rw [RLinEquiv, Fin.sum_univ_one]
    convert Submodule.zero_mem _ using 1
    change -(projectivePlanePair k).KΔ -
      (3 : ℝ) • Divisor.toReal (Finsupp.single (planeLine k 0) (1 : ℤ)) = 0
    rw [projectivePlanePair_KΔ, Divisor.toReal, Divisor.toReal, Finsupp.mapRange_single,
      Finsupp.mapRange_single, Finsupp.smul_single, ← Finsupp.single_neg, ← Finsupp.single_sub,
      Finsupp.single_eq_zero]
    norm_num

/-- F2 for S12: the model `(ℙ², 0)` is a smooth projective surface, and the conclusion of the program for surfaces holds for it with the identity of `ℙ²`. The output is a Mori fibre space over `Spec k`. -/
theorem projectivePlanePairModel_surfaceMMP :
    (projectivePlanePairModel k).IsSmoothSurface ∧
      ∃ B : PairModel k, B.IsSmoothSurface ∧
        ∃ f : (projectivePlanePairModel k).X.toScheme ⟶ B.X.toScheme,
          f ≫ B.X.str = (projectivePlanePairModel k).X.str ∧ IsProper f ∧ IsBirationalHom f ∧
            (IsMinimal B ∨ IsMoriFibreSpace B) :=
  ⟨projectivePlanePairModel_isSmoothSurface, projectivePlanePairModel k,
    projectivePlanePairModel_isSmoothSurface, 𝟙 _, Category.id_comp _, inferInstance,
    isBirationalHom_id _, Or.inr projectivePlanePairModel_isMoriFibreSpace⟩

end MMP

end MinimalModel
