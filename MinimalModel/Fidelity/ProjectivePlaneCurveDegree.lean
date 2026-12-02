/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectivePlaneIntersection
import MinimalModel.ForMathlib.PlaneCurveDegree

/-!
# The degree of a plane curve is the degree of its equation

Let `k` be an algebraically closed field of characteristic zero. This file proves that the degree `planeCurveDegree C` of a curve `C` of `ℙ²`, defined from the places of `C`, is the degree `primeDegree C` of the equation of `C` (`MinimalModel.planeCurveDegree_eq_primeDegree`).

* Chart transitions: for two charts `i ≠ j`, the rational functions `Xⱼ / Xᵢ` and `Xᵢ / Xⱼ` multiply to one, and `Xₐ / Xᵢ = (Xₐ / Xⱼ) (Xⱼ / Xᵢ)` for the third index `a` (`MinimalModel.planeChartEquiv_symm_mul_eq_one` and `MinimalModel.planeChartEquiv_symm_eq_mul`).
* The order at a place: let `i` be the first chart of `C`, and let `x` and `y` be the coordinates of the chart `i` on `C`. The order `placeOrder w` is `log max (1, w x, w y)` (`MinimalModel.placeOrder_eq_log_max`). When the centre of `w` is in the chart `j ≠ i`, the function `Xⱼ / Xᵢ` is the largest of `1`, `x` and `y` at `w`.
* The degree: let `p` be the equation of `C` on the chart `i`. By `Valuation.finsum_log_max_eq_totalDegree`, the sum of `log max (1, w x, w y)` over the places is the total degree of `p` (`MinimalModel.planeCurveDegree_eq_totalDegree`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order HomogeneousLocalization MvPolynomial MvPolynomial.ProjSpace

noncomputable section

namespace MinimalModel

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ## Chart transitions -/

section Transition

variable (k : Type u) [Field k]

/-- The ring `A_(Xᵢ Xⱼ)` of the open set `Xᵢ Xⱼ ≠ 0` of `ℙ²`. -/
abbrev AwayPair (i j : Fin 3) : Type u := Away (grading k 2) (X i * X j : MvPolynomial (Fin 3) k)

/-- The ring `A_(Xᵢ Xⱼ)` is a domain, because it is a subring of the localization `A[1 / (Xᵢ Xⱼ)]`. -/
instance (i j : Fin 3) : IsDomain (AwayPair k i j) := by
  have hne : (X i * X j : MvPolynomial (Fin 3) k) ≠ 0 := mul_ne_zero (X_ne_zero i) (X_ne_zero j)
  have : IsDomain (Localization.Away (X i * X j : MvPolynomial (Fin 3) k)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  exact Function.Injective.isDomain (algebraMap (AwayPair k i j) (Localization.Away _))
    fun a b h => val_injective _ h

/-- The open immersion of `Spec A_(Xᵢ Xⱼ)` onto the open set `Xᵢ Xⱼ ≠ 0` of `ℙ²`. -/
def ιPair (i j : Fin 3) : Spec (CommRingCat.of (AwayPair k i j)) ⟶ P2 k :=
  Proj.awayι (grading k 2) (X i * X j)
    (SetLike.mul_mem_graded (X_mem_grading k 2 i) (X_mem_grading k 2 j)) (Nat.lt_add_right 1 one_pos)

/-- The map `ιPair k i j` is an open immersion. -/
instance (i j : Fin 3) : IsOpenImmersion (ιPair k i j) := by
  unfold ιPair
  infer_instance

variable {k}

/-- Let `g : A_(Xₐ) → A_(Xᵢ Xⱼ)` be the restriction map. Then the function field of `ℙ²` and the function field of the chart `a` map to the function field of `Spec A_(Xᵢ Xⱼ)` in the same way, and a polynomial `f` goes to the class of `g f`. -/
theorem exists_planeChartEquiv_transition_pair {i j : Fin 3} (a : Fin 3)
    (g : Away (grading k 2) (X a) →+* AwayPair k i j)
    (hg : Spec.map (CommRingCat.ofHom g) ≫
      Proj.awayι (grading k 2) (X a) (X_mem_grading k 2 a) one_pos = ιPair k i j) :
    ∃ e : FF (affinePlane k) ≃+* (Spec (CommRingCat.of (AwayPair k i j))).functionField,
      (∀ φ : FF (projectivePlane k),
        functionFieldEquivOfIsOpenImmersion (ιPair k i j) φ = e (planeChartEquiv k a φ)) ∧
      ∀ f : PlaneRing k, e (algebraMap (PlaneRing k) (FF (affinePlane k)) f) =
        (Spec (CommRingCat.of (AwayPair k i j))).presheaf.germ ⊤ (genericPoint _) trivial
          ((Scheme.ΓSpecIso (CommRingCat.of (AwayPair k i j))).inv.hom (g (ProjSpace.awayEquiv a f))) := by
  let φJ : CommRingCat.of (PlaneRing k) ⟶ CommRingCat.of (AwayPair k i j) :=
    CommRingCat.ofHom (g.comp (ProjSpace.awayEquiv a).toRingHom)
  let J : Spec (CommRingCat.of (AwayPair k i j)) ⟶ (affinePlane k).toScheme := Spec.map φJ
  have hJ : J ≫ planeChart k a = ιPair k i j := by
    rw [← hg]
    change Spec.map φJ ≫ Spec.map (planeChartRingIso k a).hom ≫ _ = _
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun f => ?_)
    change g ((ProjSpace.awayEquiv a) ((ProjSpace.awayEquiv a).symm f)) = g f
    rw [RingEquiv.apply_symm_apply]
  have : IsOpenImmersion (J ≫ planeChart k a) := by
    rw [hJ]
    infer_instance
  have : IsOpenImmersion J := IsOpenImmersion.of_comp J (planeChart k a)
  refine ⟨functionFieldEquivOfIsOpenImmersion J, fun φ => ?_, fun f => ?_⟩
  · exact (functionFieldEquivOfIsOpenImmersion_congr _ hJ.symm φ).trans
      (functionFieldEquivOfIsOpenImmersion_comp (planeChart k a) J φ)
  · refine (functionFieldEquivOfIsOpenImmersion_germ_top J
      ((Scheme.ΓSpecIso (CommRingCat.of (PlaneRing k))).inv.hom f)).trans ?_
    congr 1
    exact (congrArg (fun F => F.hom f) (Scheme.ΓSpecIso_inv_naturality φJ)).symm

/-- The images of the polynomials of the charts `i` and `j` in the function field of `Spec A_(Xᵢ Xⱼ)`. -/
theorem exists_pair_germ (i j : Fin 3) :
    ∃ ψ : FF (projectivePlane k) ≃+* (Spec (CommRingCat.of (AwayPair k i j))).functionField,
      (∀ f : PlaneRing k,
        ψ ((planeChartEquiv k i).symm (algebraMap (PlaneRing k) (FF (affinePlane k)) f)) =
          (Spec (CommRingCat.of (AwayPair k i j))).presheaf.germ ⊤ (genericPoint _) trivial
            ((Scheme.ΓSpecIso (CommRingCat.of (AwayPair k i j))).inv.hom
              (awayMap (grading k 2) (X_mem_grading k 2 j) rfl (ProjSpace.awayEquiv i f)))) ∧
      ∀ f : PlaneRing k,
        ψ ((planeChartEquiv k j).symm (algebraMap (PlaneRing k) (FF (affinePlane k)) f)) =
          (Spec (CommRingCat.of (AwayPair k i j))).presheaf.germ ⊤ (genericPoint _) trivial
            ((Scheme.ΓSpecIso (CommRingCat.of (AwayPair k i j))).inv.hom
              (awayMap (grading k 2) (X_mem_grading k 2 i) (mul_comm (X i) (X j))
                (ProjSpace.awayEquiv j f))) := by
  obtain ⟨ei, hi, hci⟩ := exists_planeChartEquiv_transition_pair (k := k) (i := i) (j := j) i
    (awayMap (grading k 2) (X_mem_grading k 2 j) rfl)
    (Proj.SpecMap_awayMap_awayι (grading k 2) (f_deg := X_mem_grading k 2 i) (hm := one_pos)
      (g_deg := X_mem_grading k 2 j) (hx := rfl))
  obtain ⟨ej, hj, hcj⟩ := exists_planeChartEquiv_transition_pair (k := k) (i := i) (j := j) j
    (awayMap (grading k 2) (X_mem_grading k 2 i) (mul_comm (X i) (X j)))
    (Proj.SpecMap_awayMap_awayι (grading k 2) (f_deg := X_mem_grading k 2 j) (hm := one_pos)
      (g_deg := X_mem_grading k 2 i) (hx := mul_comm (X i) (X j)))
  exact ⟨functionFieldEquivOfIsOpenImmersion (ιPair k i j),
    fun f => (hi _).trans (by rw [RingEquiv.apply_symm_apply, hci]),
    fun f => (hj _).trans (by rw [RingEquiv.apply_symm_apply, hcj])⟩

/-- Let `j.succAbove l = i` and `i.succAbove m = j`. The rational functions `Xⱼ / Xᵢ` and `Xᵢ / Xⱼ` multiply to one. -/
theorem planeChartEquiv_symm_mul_eq_one {i j : Fin 3} {l m : Fin 2} (hl : j.succAbove l = i)
    (hm : i.succAbove m = j) :
    (planeChartEquiv k i).symm (algebraMap (PlaneRing k) (FF (affinePlane k)) (X m)) *
      (planeChartEquiv k j).symm (algebraMap (PlaneRing k) (FF (affinePlane k)) (X l)) = 1 := by
  obtain ⟨ψ, hI, hJ⟩ := exists_pair_germ (k := k) i j
  have hA : awayMap (grading k 2) (X_mem_grading k 2 j)
      (rfl : (X i * X j : MvPolynomial (Fin 3) k) = X i * X j) (ProjSpace.awayCoord i m) *
      awayMap (grading k 2) (X_mem_grading k 2 i) (mul_comm (X i) (X j))
        (ProjSpace.awayCoord j l) = 1 := by
    apply val_injective
    simp only [val_mul, val_one, ProjSpace.awayCoord, awayMap_mk, Away.val_mk,
      Localization.mk_mul, hl, hm]
    rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [Submonoid.coe_mul, OneMemClass.coe_one]; ring⟩
  apply ψ.injective
  rw [map_mul, map_one, hI, hJ, ProjSpace.awayEquiv_X, ProjSpace.awayEquiv_X, ← map_mul,
    ← map_mul, hA, map_one, map_one]

/-- Let `j.succAbove l' = i.succAbove m'` and `i.succAbove m = j`. Then `Xₐ / Xᵢ = (Xₐ / Xⱼ) (Xⱼ / Xᵢ)` for `a = i.succAbove m'`. -/
theorem planeChartEquiv_symm_eq_mul {i j : Fin 3} {m l' m' : Fin 2} (hm : i.succAbove m = j)
    (h' : j.succAbove l' = i.succAbove m') :
    (planeChartEquiv k i).symm (algebraMap (PlaneRing k) (FF (affinePlane k)) (X m')) =
      (planeChartEquiv k j).symm (algebraMap (PlaneRing k) (FF (affinePlane k)) (X l')) *
        (planeChartEquiv k i).symm (algebraMap (PlaneRing k) (FF (affinePlane k)) (X m)) := by
  obtain ⟨ψ, hI, hJ⟩ := exists_pair_germ (k := k) i j
  have hB : awayMap (grading k 2) (X_mem_grading k 2 j)
      (rfl : (X i * X j : MvPolynomial (Fin 3) k) = X i * X j) (ProjSpace.awayCoord i m') =
      awayMap (grading k 2) (X_mem_grading k 2 i) (mul_comm (X i) (X j)) (ProjSpace.awayCoord j l') *
        awayMap (grading k 2) (X_mem_grading k 2 j)
          (rfl : (X i * X j : MvPolynomial (Fin 3) k) = X i * X j) (ProjSpace.awayCoord i m) := by
    apply val_injective
    simp only [val_mul, ProjSpace.awayCoord, awayMap_mk, Away.val_mk, Localization.mk_mul, hm,
      h']
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [Submonoid.coe_mul, OneMemClass.coe_one]; ring⟩
  apply ψ.injective
  rw [map_mul, hI, hJ, hI]
  simp only [ProjSpace.awayEquiv_X]
  rw [← map_mul, ← map_mul, hB]

end Transition

/-! ## The order at a place -/

section Order

variable {k : Type u} [Field k] {C : Curve (projectivePlane k)}

/-- Let `C` be the point `y` of the chart `i`, and let `i` be the first chart of `C`. Let `x` and `y` be the coordinates of the chart `i` on `C`. Then the order `placeOrder w` is `log max (1, w x, w y)`. -/
theorem placeOrder_eq_log_max {i : Fin 3} {y : (affinePlane k).toScheme} (hy : chartHom i y = C.1)
    (hfirst : firstChart C.1 = i) (w : Place C) :
    placeOrder w = WithZero.log (max 1 (max
      (w.1 ((projectivePlane k).toScheme.residue C.1 (chartGerm i y (specializes_of_eq hy.symm) (X 0))))
      (w.1 ((projectivePlane k).toScheme.residue C.1
        (chartGerm i y (specializes_of_eq hy.symm) (X 1)))))) := by
  let hs : C.1 ⤳ chartHom i y := specializes_of_eq hy.symm
  let ρ : PlaneRing k →+* (projectivePlane k).toScheme.residueField C.1 :=
    ((projectivePlane k).toScheme.residue C.1).hom.comp (chartGerm i y hs)
  change placeOrder w = WithZero.log (max 1 (max (w.1 (ρ (X 0))) (w.1 (ρ (X 1)))))
  obtain ⟨h, hc⟩ := w.isPlaceCentre_centre
  obtain ⟨y', hy'⟩ := mem_range_firstChart w.centre
  rw [placeOrder_eq]
  generalize firstChart w.centre = j at hy'
  let h' : C.1 ⤳ chartHom j y' := h.trans (specializes_of_eq hy'.symm)
  have hCj : C.1 ∈ Set.range (planeChart k j) :=
    h.mem_open (planeChart k j).opensRange.isOpen ⟨y', hy'⟩
  have hgerm : curveGerm C.1 j = chartGerm j y' h' (chartFun k i j) :=
    algebraMap_stalk_injective C.1 (by rw [algebraMap_curveGerm hCj, algebraMap_chartGerm, hfirst])
  let r : PlaneRing k →+* (projectivePlane k).toScheme.residueField C.1 :=
    ((projectivePlane k).toScheme.residue C.1).hom.comp (chartGerm j y' h')
  have hle : ∀ f, w.1 (r f) ≤ 1 := Place.le_one_chartGerm w hc hy' h'
  rw [hgerm]
  change -WithZero.log (w.1 (r (chartFun k i j))) = _
  rcases eq_or_ne j i with rfl | hij
  · have hρ : ∀ f, w.1 (ρ f) ≤ 1 := fun f => by
      change w.1 ((projectivePlane k).toScheme.residue C.1 (chartGerm j y hs f)) ≤ 1
      rw [chartGerm_eq j hs h']
      exact hle f
    rw [chartFun_self, map_one, map_one, WithZero.log_one, neg_zero]
    exact (congrArg WithZero.log (max_eq_left (max_le (hρ 0) (hρ 1)))).symm
  · obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hij
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    rw [chartFun_of_succAbove hl]
    have h1 : w.1 (ρ (X m)) * w.1 (r (X l)) = 1 := by
      have hprod : chartGerm i y hs (X m) * chartGerm j y' h' (X l) = 1 :=
        algebraMap_stalk_injective C.1 (by
          rw [map_mul, algebraMap_chartGerm, algebraMap_chartGerm, map_one]
          exact planeChartEquiv_symm_mul_eq_one hl hm)
      have := congrArg (fun s => w.1 ((projectivePlane k).toScheme.residue C.1 s)) hprod
      simp only [map_mul, map_one] at this
      exact this
    have hkey : ∀ l'' : Fin 2, w.1 (ρ (X l'')) ≤ w.1 (ρ (X m)) := fun l'' => by
      rcases eq_or_ne l'' m with rfl | hne
      · exact le_rfl
      · have ha : i.succAbove l'' ≠ j := fun ha =>
          hne (Fin.succAbove_right_injective (ha.trans hm.symm))
        obtain ⟨l', hl'⟩ := Fin.exists_succAbove_eq ha
        have hgerm' : chartGerm i y hs (X l'') = chartGerm j y' h' (X l') * chartGerm i y hs (X m) :=
          algebraMap_stalk_injective C.1 (by
            rw [map_mul, algebraMap_chartGerm, algebraMap_chartGerm, algebraMap_chartGerm]
            exact planeChartEquiv_symm_eq_mul hm hl')
        have := congrArg (fun s => w.1 ((projectivePlane k).toScheme.residue C.1 s)) hgerm'
        simp only [map_mul] at this
        change w.1 (ρ (X l'')) = w.1 (r (X l')) * w.1 (ρ (X m)) at this
        rw [this]
        exact mul_le_of_le_one_left' (hle _)
    have hone : 1 ≤ w.1 (ρ (X m)) := by
      calc (1 : WithZero (Multiplicative ℤ)) = w.1 (ρ (X m)) * w.1 (r (X l)) := h1.symm
        _ ≤ w.1 (ρ (X m)) := mul_le_of_le_one_right' (hle _)
    have hmax : max 1 (max (w.1 (ρ (X 0))) (w.1 (ρ (X 1)))) = w.1 (ρ (X m)) := by
      refine le_antisymm (max_le hone (max_le (hkey 0) (hkey 1))) (le_max_of_le_right ?_)
      fin_cases m
      · exact le_max_left _ _
      · exact le_max_right _ _
    rw [hmax, eq_inv_of_mul_eq_one_left h1, WithZero.log_inv]

end Order

/-! ## The degree of a curve -/

section Degree

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- Let `C` be the prime divisor `Q` of the chart `i`, let `i` be the first chart of `C`, and let `p` generate the prime ideal of `Q`. Then the degree of `C` is the total degree of `p`. -/
theorem planeCurveDegree_eq_totalDegree {C : Curve (projectivePlane k)} {i : Fin 3}
    {Q : PrimeDivisor (affinePlane k)} {p : PlaneRing k}
    (hp : Ideal.span {p} = (toPlanePrime Q.1).asIdeal) (hQ : chartHom i Q.1 = C.1)
    (hfirst : firstChart C.1 = i) : planeCurveDegree C = p.totalDegree := by
  let κ := (projectivePlane k).toScheme.residueField C.1
  letI : Algebra k κ := ((projectivePlane k).toResidueField C.1).toAlgebra
  obtain ⟨hess, htr⟩ := essFiniteType_and_trdeg_residueField C
  haveI := hess
  let hs : C.1 ⤳ chartHom i Q.1 := specializes_of_eq hQ.symm
  let ρ : PlaneRing k →ₐ[k] κ :=
    { ((projectivePlane k).toScheme.residue C.1).hom.comp (chartGerm i Q.1 hs) with
      commutes' := fun c => residue_chartGerm_C i Q.1 hs c }
  have hker : RingHom.ker ρ = Ideal.span {p} := by
    ext f
    rw [RingHom.mem_ker, hp]
    exact residue_chartGerm_eq_zero_iff i Q.1 hQ f
  have hgen : ∀ z : κ, ∃ a b, ρ b ≠ 0 ∧ z * ρ b = ρ a := fun z =>
    exists_residue_chartGerm i Q.1 hQ z
  have hdeg : ∀ w : Place C, w.degree = 1 := fun w =>
    Place.degree_eq_one w fun a ha =>
      Valuation.exists_sub_algebraMap_lt_one_of_trdeg_le_one htr w.1 w.2.1 w.2.2 ha
  rw [← Valuation.finsum_log_max_eq_totalDegree htr ρ (ne_zero_of_span_eq hp) hker hgen,
    planeCurveDegree]
  refine finsum_congr fun w => ?_
  rw [hdeg w, Nat.cast_one, mul_one, placeOrder_eq_log_max hQ hfirst w]
  rfl

/-- The degree `planeCurveDegree C` of a curve `C` of `ℙ²`, defined from the places of `C`, is the degree `primeDegree C` of the equation of `C`. -/
theorem planeCurveDegree_eq_primeDegree (P : PrimeDivisor (projectivePlane k))
    (h : height P.1 = 1) : planeCurveDegree ⟨P.1, h⟩ = primeDegree P := by
  rcases eq_planeLine_zero_or_exists P with rfl | ⟨Q, rfl⟩
  · have hL : planeLine k 0 = planeChartDivisor 1 (coordDivisor k 0) :=
      eq_planeChartDivisor_coord_of_notMem (k := k) (j := 1) (l := 0) rfl (planeLine_notMem 0)
    have hmem : (planeLine k 0).1 ∈ Set.range (planeChart k 1) :=
      ⟨(coordDivisor k 0).1, (congrArg Subtype.val hL).symm⟩
    have hfirst : firstChart (planeLine k 0).1 = 1 := by
      unfold firstChart
      rw [if_neg (planeLine_notMem 0), if_pos hmem]
    rw [primeDegree_planeLine_zero, planeCurveDegree_eq_totalDegree (C := ⟨_, h⟩) (i := 1)
      (Q := coordDivisor k 0) (p := X 0) rfl (congrArg Subtype.val hL).symm hfirst, totalDegree_X]
  · have hfirst : firstChart (planeChartDivisor 0 Q).1 = 0 := by
      unfold firstChart
      rw [if_pos ⟨Q.1, rfl⟩]
    rw [primeDegree_planeChartDivisor (span_planeGen Q)]
    exact planeCurveDegree_eq_totalDegree (C := ⟨_, h⟩) (span_planeGen Q) rfl hfirst

end Degree

end MinimalModel
