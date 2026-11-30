/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectiveLineDegree
import MinimalModel.Fidelity.ProjectivePlanePlaces
import MinimalModel.ForMathlib.StalkFunctionField
import MinimalModel.ForMathlib.ValuationSimpleExtension

/-!
# Intersection numbers on the projective plane

This file gives the intersection numbers of divisors and curves on the projective plane `ℙ²`.

* The degree of a curve: let `C` be a curve of `ℙ²` and let `i` be the first chart that contains `C`. At each place `w` of `C`, take the order of the function `Xᵢ / Xⱼ`, where `j` is the first chart that contains the centre of `w`. The degree `deg C` is the sum of these orders, each times the degree of `w` (`MinimalModel.planeCurveDegree`). It is the intersection number of `C` with the line `Xᵢ = 0`.
* Intersection numbers: let `k` have characteristic zero, and let `D` be a divisor of `ℙ²`. Then `deg D · deg C` is the intersection number `D · C` (`MinimalModel.isIntersectionNumber_projectivePlane`). The proof moves `D` to `deg D` times the line `Xᵢ = 0`.
* The intersection data: let `k` have characteristic zero. Then `D · C = deg D · deg C` gives an `IntersectionData` of `ℙ²` (`MinimalModel.planeIntersectionData`). The space `N₁(ℙ²)` is spanned by the class `D ↦ deg D` (`MinimalModel.N₁_projectivePlane`), so it has dimension one (`MinimalModel.finrank_N₁_projectivePlane`).
* A line: the line `X₁ = 0` is a curve of `ℙ²` (`MinimalModel.lineCurve`), and its degree is one (`MinimalModel.planeCurveDegree_lineCurve`). The function `X₀ / X₂` on the line is a coordinate `u`, and exactly one place `w` with a centre in the chart `2` has `w u < 1`.

The condition on the characteristic: the structures `PairModel` and `IntersectionData` do not fix the characteristic of `k`. The condition enters through the finite support of the orders in `IsIntersectionNumber`. Here this finite support comes from `MinimalModel.Place.finite_lt_one_projectivePlane` and `MinimalModel.Place.finite_one_lt_projectivePlane`, which need characteristic zero. The degree of the line does not need it.

The general facts are in `MinimalModel/ForMathlib/ValuationSimpleExtension.lean` (the valuations of a field `k(u)`) and `MinimalModel/ForMathlib/StalkFunctionField.lean` (stalks and the function field).
-/

universe u

open AlgebraicGeometry CategoryTheory Order MvPolynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## Germs of the polynomials of a chart -/

section Germs

/-- The chart `j` as a morphism to the scheme of `projectivePlane k`. -/
abbrev chartHom (j : Fin 3) : (affinePlane k).toScheme ⟶ (projectivePlane k).toScheme :=
  planeChart k j

/-- The germ at `x` of a polynomial `f` of the chart `j`, for a point `x` that specializes to the point `y` of the chart `j`. -/
def chartGerm (j : Fin 3) (y : (affinePlane k).toScheme) {x : (projectivePlane k).toScheme}
    (h : x ⤳ chartHom j y) : PlaneRing k →+* (projectivePlane k).toScheme.presheaf.stalk x :=
  ((projectivePlane k).toScheme.presheaf.stalkSpecializes h).hom.comp
    ((stalkRingEquivOfIsOpenImmersion (chartHom j) y).symm.toRingHom.comp
      (algebraMap (PlaneRing k) ((affinePlane k).toScheme.presheaf.stalk y)))

/-- The map from a stalk of `ℙ²` to the function field is injective. -/
theorem algebraMap_stalk_injective (x : (projectivePlane k).toScheme) :
    Function.Injective
      (algebraMap ((projectivePlane k).toScheme.presheaf.stalk x) (FF (projectivePlane k))) :=
  IsFractionRing.injective _ _

/-- The germ of a polynomial `f` of the chart `j` is the rational function `f` of the chart `j`. -/
theorem algebraMap_chartGerm (j : Fin 3) (y : (affinePlane k).toScheme)
    {x : (projectivePlane k).toScheme} (h : x ⤳ chartHom j y) (f : PlaneRing k) :
    algebraMap _ (FF (projectivePlane k)) (chartGerm j y h f) =
      (planeChartEquiv k j).symm (algebraMap (PlaneRing k) (FF (affinePlane k)) f) := by
  rw [RingEquiv.eq_symm_apply]
  refine (congrArg (planeChartEquiv k j) (algebraMap_stalkSpecializes h _)).trans
    ((functionFieldEquivOfIsOpenImmersion_algebraMap (chartHom j) y _).trans ?_)
  change algebraMap _ _ ((stalkRingEquivOfIsOpenImmersion (chartHom j) y)
    ((stalkRingEquivOfIsOpenImmersion (chartHom j) y).symm (algebraMap (PlaneRing k) _ f))) = _
  rw [RingEquiv.apply_symm_apply, ← IsScalarTower.algebraMap_apply]

/-- The germ of a polynomial that is not in the prime ideal of `y` is a unit. -/
theorem isUnit_chartGerm (j : Fin 3) (y : (affinePlane k).toScheme)
    {x : (projectivePlane k).toScheme} (h : x ⤳ chartHom j y) {f : PlaneRing k}
    (hf : f ∉ (toPlanePrime y).asIdeal) : IsUnit (chartGerm j y h f) :=
  ((IsLocalization.map_units ((affinePlane k).toScheme.presheaf.stalk y)
    (⟨f, hf⟩ : (toPlanePrime y).asIdeal.primeCompl)).map
      (stalkRingEquivOfIsOpenImmersion (chartHom j) y).symm).map
    ((projectivePlane k).toScheme.presheaf.stalkSpecializes h).hom

/-- The germ of a constant `c` is the germ of the global section `c`. -/
theorem chartGerm_C (j : Fin 3) (y : (affinePlane k).toScheme)
    {x : (projectivePlane k).toScheme} (h : x ⤳ chartHom j y) (c : k) :
    chartGerm j y h (C c) =
      (projectivePlane k).toScheme.presheaf.germ ⊤ x trivial ((projectivePlane k).toΓ c) := by
  have : Nonempty (⊤ : (projectivePlane k).toScheme.Opens) := ⟨⟨x, trivial⟩⟩
  refine algebraMap_stalk_injective x ((algebraMap_chartGerm j y h (C c)).trans (Eq.trans ?_
    (Scheme.algebraMap_germ_eq_germToFunctionField (X := (projectivePlane k).toScheme) (U := ⊤)
      (x := x) trivial _).symm))
  change _ = algebraMap k (FF (projectivePlane k)) c
  rw [RingEquiv.symm_apply_eq, planeChartEquiv_algebraMap,
    IsScalarTower.algebraMap_apply k (PlaneRing k) (FF (affinePlane k))]
  rfl

/-- The residue of the germ of a constant `c` is `c`. -/
theorem residue_chartGerm_C (j : Fin 3) (y : (affinePlane k).toScheme)
    {x : (projectivePlane k).toScheme} (h : x ⤳ chartHom j y) (c : k) :
    (projectivePlane k).toScheme.residue x (chartGerm j y h (C c)) =
      (projectivePlane k).toResidueField x c := by
  rw [chartGerm_C]
  rfl

/-- At the point `y` itself, the germ is the image of `f` under the isomorphism of stalks. -/
theorem chartGerm_self (j : Fin 3) (y : (affinePlane k).toScheme)
    (h : chartHom j y ⤳ chartHom j y) (f : PlaneRing k) :
    chartGerm j y h f = (stalkRingEquivOfIsOpenImmersion (chartHom j) y).symm
      (algebraMap (PlaneRing k) ((affinePlane k).toScheme.presheaf.stalk y) f) := by
  exact stalkSpecializes_self_apply h _

/-- Let `x` be the point `y` of the chart `j`. The residue of the germ of `f` at `x` is zero exactly when `f` is in the prime ideal of `y`. -/
theorem residue_chartGerm_eq_zero_iff (j : Fin 3) (y : (affinePlane k).toScheme)
    {x : (projectivePlane k).toScheme} (hx : chartHom j y = x) (f : PlaneRing k) :
    (projectivePlane k).toScheme.residue x (chartGerm j y (specializes_of_eq hx.symm) f) = 0 ↔
      f ∈ (toPlanePrime y).asIdeal := by
  refine ⟨fun h0 => ?_, fun hf => ?_⟩
  · by_contra hf
    exact ((isUnit_chartGerm j y _ hf).map ((projectivePlane k).toScheme.residue x).hom).ne_zero h0
  · subst hx
    rw [chartGerm_self]
    have hm : algebraMap (PlaneRing k) ((affinePlane k).toScheme.presheaf.stalk y) f ∈
        IsLocalRing.maximalIdeal _ :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (toPlanePrime y).asIdeal f).mpr hf
    refine (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr
      fun hu => (IsLocalRing.mem_maximalIdeal _).mp hm ?_)
    have := hu.map (stalkRingEquivOfIsOpenImmersion (chartHom j) y)
    rwa [RingEquiv.apply_symm_apply] at this

/-- Let `x` be the point `y` of the chart `j`. Each element of the residue field at `x` is a quotient of the residues of the germs of two polynomials. -/
theorem exists_residue_chartGerm (j : Fin 3) (y : (affinePlane k).toScheme)
    {x : (projectivePlane k).toScheme} (hx : chartHom j y = x)
    (z : (projectivePlane k).toScheme.residueField x) :
    ∃ a b : PlaneRing k,
      (projectivePlane k).toScheme.residue x (chartGerm j y (specializes_of_eq hx.symm) b) ≠ 0 ∧
      z * (projectivePlane k).toScheme.residue x (chartGerm j y (specializes_of_eq hx.symm) b) =
        (projectivePlane k).toScheme.residue x (chartGerm j y (specializes_of_eq hx.symm) a) := by
  subst hx
  let e := stalkRingEquivOfIsOpenImmersion (chartHom j) y
  obtain ⟨s, rfl⟩ := (projectivePlane k).toScheme.residue_surjective (chartHom j y) z
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (toPlanePrime y).asIdeal.primeCompl (e s)
  refine ⟨a, b, ?_, ?_⟩
  · rw [ne_eq, residue_chartGerm_eq_zero_iff j y rfl]
    exact b.2
  · rw [chartGerm_self, chartGerm_self, ← map_mul]
    congr 1
    apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    exact hab

/-- The germ of `f` does not depend on the point `y` of the chart. -/
theorem chartGerm_eq (j : Fin 3) {y y' : (affinePlane k).toScheme} {x : (projectivePlane k).toScheme}
    (h : x ⤳ chartHom j y) (h' : x ⤳ chartHom j y') (f : PlaneRing k) :
    chartGerm j y h f = chartGerm j y' h' f :=
  algebraMap_stalk_injective x (by rw [algebraMap_chartGerm, algebraMap_chartGerm])

/-- Let `p` be a centre of the place `w`, and let `p` be the point `y` of the chart `j`. Then `w` is at most one on the residue of the germ of each polynomial `f` of the chart `j`. -/
theorem Place.le_one_chartGerm {C : Curve (projectivePlane k)} (w : Place C)
    {p : (projectivePlane k).toScheme} {h : C.1 ⤳ p} (hc : IsPlaceCentre w p h) {j : Fin 3}
    {y : (affinePlane k).toScheme} (hy : chartHom j y = p) (h' : C.1 ⤳ chartHom j y)
    (f : PlaneRing k) :
    w.1 ((projectivePlane k).toScheme.residue C.1 (chartGerm j y h' f)) ≤ 1 := by
  subst hy
  exact hc.1 ((stalkRingEquivOfIsOpenImmersion (chartHom j) y).symm (algebraMap _ _ f))

end Germs

/-! ## The chart functions `Xᵢ / Xⱼ` -/

section ChartFun

/-- The first chart that contains the point `x`. -/
def firstChart (x : (projectivePlane k).toScheme) : Fin 3 :=
  open Classical in
  if x ∈ Set.range (planeChart k 0) then 0 else if x ∈ Set.range (planeChart k 1) then 1 else 2

/-- The point `x` is in its first chart. -/
theorem mem_range_firstChart (x : (projectivePlane k).toScheme) :
    x ∈ Set.range (planeChart k (firstChart x)) := by
  unfold firstChart
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · obtain ⟨i, hi⟩ := exists_mem_range_planeChart k x
    fin_cases i
    · exact absurd hi h0
    · exact absurd hi h1
    · exact hi

variable (k) in
/-- The polynomial of the chart `j` that gives the rational function `Xᵢ / Xⱼ`. It is `Tₗ` when `j.succAbove l = i`, and `1` when `i = j`. -/
def chartFun (i j : Fin 3) : PlaneRing k :=
  open Classical in
  if h : ∃ l, j.succAbove l = i then X h.choose else 1

/-- The polynomial for `Xᵢ / Xⱼ` is `Tₗ` when `j.succAbove l = i`. -/
theorem chartFun_of_succAbove {i j : Fin 3} {l : Fin 2} (h : j.succAbove l = i) :
    chartFun k i j = X l := by
  have h' : ∃ l, j.succAbove l = i := ⟨l, h⟩
  rw [chartFun, dite_eq_left_of_eq_true (eq_true h')]
  exact congrArg X (Fin.succAbove_right_injective (h'.choose_spec.trans h.symm))

/-- The polynomial for `Xᵢ / Xᵢ` is `1`. -/
theorem chartFun_self (i : Fin 3) : chartFun k i i = 1 := by
  have h : ¬∃ l, i.succAbove l = i := fun ⟨l, hl⟩ => Fin.succAbove_ne i l hl
  rw [chartFun, dite_eq_right_of_eq_false (eq_false h)]

/-- The divisor of `Xᵢ / Xⱼ` on the chart `j` is the line `Xᵢ = 0`. -/
theorem ordAt_chartFun (i j : Fin 3) (Q : PrimeDivisor (affinePlane k)) :
    ordAt (algebraMap (PlaneRing k) (FF (affinePlane k)) (chartFun k i j)) Q =
      Finsupp.single (planeLine k i) 1 (planeChartDivisor j Q) := by
  unfold chartFun
  split_ifs with h
  · have hL : planeLine k i = planeChartDivisor j (coordDivisor k h.choose) :=
      eq_planeChartDivisor_coord_of_notMem h.choose_spec (planeLine_notMem i)
    rw [hL, Finsupp.single_apply_left (planeChartDivisor_injective j),
      (isDivOn_algebraMap_plane (Q := coordDivisor k h.choose) (p := X h.choose) rfl).2 Q trivial]
  · have hij : i = j := by
      by_contra hij
      exact h (Fin.exists_succAbove_eq hij)
    subst hij
    rw [map_one, ordAt_one, Finsupp.single_eq_of_ne]
    intro hQ
    exact planeLine_notMem i ⟨Q.1, congrArg Subtype.val hQ⟩

/-- The polynomial `chartFun k i j` is not in the prime ideal of a point `y` of the chart `j` that is also in the chart `i`. -/
theorem chartFun_notMem {i j : Fin 3} {y : (affinePlane k).toScheme}
    (hy : planeChart k j y ∈ Set.range (planeChart k i)) :
    chartFun k i j ∉ (toPlanePrime y).asIdeal := by
  unfold chartFun
  split_ifs with h
  · rw [← planeChart_mem_range_iff, h.choose_spec]
    exact hy
  · exact (toPlanePrime y).isPrime.one_notMem

end ChartFun

/-! ## The degree of a curve -/

section Degree

/-- The germ of `Xᵢ / Xⱼ` at `x`, where `i` is the first chart of `x`. It is a unit when `x` is in the chart `j`, and it is `1` otherwise. -/
def curveGerm (x : (projectivePlane k).toScheme) (j : Fin 3) :
    (projectivePlane k).toScheme.presheaf.stalk x :=
  open Classical in
  if h : x ∈ Set.range (planeChart k j) then
    chartGerm j h.choose (specializes_of_eq h.choose_spec.symm) (chartFun k (firstChart x) j)
  else 1

/-- The germ `curveGerm x j` is a unit. -/
theorem isUnit_curveGerm (x : (projectivePlane k).toScheme) (j : Fin 3) :
    IsUnit (curveGerm x j) := by
  unfold curveGerm
  split_ifs with h
  · refine isUnit_chartGerm _ _ _ (chartFun_notMem ?_)
    rw [h.choose_spec]
    exact mem_range_firstChart x
  · exact isUnit_one

/-- The germ `curveGerm x j` is the rational function `Xᵢ / Xⱼ`. -/
theorem algebraMap_curveGerm {x : (projectivePlane k).toScheme} {j : Fin 3}
    (h : x ∈ Set.range (planeChart k j)) :
    algebraMap _ (FF (projectivePlane k)) (curveGerm x j) =
      (planeChartEquiv k j).symm (algebraMap (PlaneRing k) (FF (affinePlane k))
        (chartFun k (firstChart x) j)) := by
  rw [curveGerm, dite_eq_left_of_eq_true (eq_true h), algebraMap_chartGerm]

/-- The residue of `curveGerm x j` is not zero. -/
theorem residue_curveGerm_ne_zero (x : (projectivePlane k).toScheme) (j : Fin 3) :
    (projectivePlane k).toScheme.residue x (curveGerm x j) ≠ 0 :=
  ((isUnit_curveGerm x j).map ((projectivePlane k).toScheme.residue x).hom).ne_zero

variable {C : Curve (projectivePlane k)}

/-- A centre of the place `w`. -/
def Place.centre (w : Place C) : (projectivePlane k).toScheme :=
  w.exists_isPlaceCentre_projectivePlane.choose

/-- The point `Place.centre w` is a centre of `w`. -/
theorem Place.isPlaceCentre_centre (w : Place C) :
    ∃ h : C.1 ⤳ w.centre, IsPlaceCentre w w.centre h :=
  w.exists_isPlaceCentre_projectivePlane.choose_spec

/-- The order of `Xᵢ / Xⱼ` at the place `w`, where `i` is the first chart of `C` and `j` is the first chart of the centre of `w`. -/
def placeOrder (w : Place C) : ℤ :=
  -WithZero.log (w.1 ((projectivePlane k).toScheme.residue C.1 (curveGerm C.1 (firstChart w.centre))))

/-- The definition of `placeOrder`. -/
theorem placeOrder_eq (w : Place C) : placeOrder w =
    -WithZero.log (w.1 ((projectivePlane k).toScheme.residue C.1 (curveGerm C.1 (firstChart w.centre)))) :=
  rfl

/-- The degree of a curve `C` of `ℙ²`. It is the sum over the places `w` of `C` of the order of `Xᵢ / Xⱼ` at `w`, times the degree of `w`. Here `i` is the first chart of `C` and `j` is the first chart of the centre of `w`. This is the intersection number of `C` with the line `Xᵢ = 0`. -/
def planeCurveDegree (C : Curve (projectivePlane k)) : ℤ :=
  ∑ᶠ w : Place C, placeOrder w * (w.degree : ℤ)

/-- Let `k` have characteristic zero. Then `placeOrder w` is zero for all but finitely many places `w`. -/
theorem finite_support_placeOrder [CharZero k] (C : Curve (projectivePlane k)) :
    (Function.support (placeOrder (C := C))).Finite := by
  let z : Fin 3 → (projectivePlane k).toScheme.residueField C.1 := fun j =>
    (projectivePlane k).toScheme.residue C.1 (curveGerm C.1 j)
  refine (Set.finite_iUnion fun j => (Place.finite_lt_one_projectivePlane
    (residue_curveGerm_ne_zero C.1 j)).union (Place.finite_one_lt_projectivePlane
      (residue_curveGerm_ne_zero C.1 j))).subset fun w hw => ?_
  rw [Set.mem_iUnion]
  refine ⟨firstChart w.centre, ?_⟩
  have hne : w.1 (z (firstChart w.centre)) ≠ 1 := fun h1 => hw (by
    change -WithZero.log (w.1 (z (firstChart w.centre))) = 0
    rw [h1, WithZero.log_one, neg_zero])
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- Let `k` have characteristic zero, and let `D` be a divisor of `ℙ²` of degree `n`. Then `D · C = n · deg C`. The proof moves `D` to `n` times the line `Xᵢ = 0`, where `i` is the first chart of `C`. Near the centre of a place `w` in the chart `j`, the local equation of this divisor is `(Xᵢ / Xⱼ) ^ n`. -/
theorem isIntersectionNumber_projectivePlane [CharZero k] (D : Divisor ℤ (projectivePlane k))
    (C : Curve (projectivePlane k)) :
    IsIntersectionNumber D C (planeDegree k D * planeCurveDegree C) := by
  set n := planeDegree k D
  set i := firstChart C.1
  obtain ⟨φ, hφ⟩ := isPrincipal_sub_planeDegree D
  obtain ⟨ψ, hψ⟩ := exists_isDivOn_planeLine_sub (k := k) i
  have hg := (hφ.zpow (-1)).mul (hψ.zpow n)
  have hsupp : (Function.support fun w : Place C => n * placeOrder w).Finite :=
    (finite_support_placeOrder C).subset fun w hw h0 => hw (by
      change n * placeOrder w = 0
      rw [h0, mul_zero])
  refine ⟨_, hg.1, fun w => n * placeOrder w, hsupp, ?_, fun w => ?_⟩
  · rw [planeCurveDegree, mul_finsum]
    exact finsum_congr fun w => by ring
  obtain ⟨h, hc⟩ := w.isPlaceCentre_centre
  set j := firstChart w.centre
  have hpU : w.centre ∈ Set.range (planeChart k j) := mem_range_firstChart _
  have hCU : C.1 ∈ Set.range (planeChart k j) :=
    h.mem_open (planeChart k j).opensRange.isOpen hpU
  have hu := isUnit_curveGerm C.1 j
  refine ⟨w.centre, h, hc, (planeChart k j).opensRange, hpU, ↑(hu.unit ^ n), (hu.unit ^ n).isUnit,
    fun Q hQ => ?_, ?_⟩
  · obtain ⟨Q', rfl⟩ := exists_eq_planeChartDivisor j hQ
    have hne : algebraMap _ (FF (projectivePlane k)) (curveGerm C.1 j) ≠ 0 :=
      (hu.map (algebraMap _ (FF (projectivePlane k)))).ne_zero
    rw [map_units_val_zpow, IsUnit.unit_spec, ordAt_zpow hne, algebraMap_curveGerm hCU,
      ordAt_planeChartDivisor j Q' ((planeChartEquiv k j).symm _), RingEquiv.apply_symm_apply,
      ordAt_chartFun, ← hg.2 _ trivial]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
    ring
  · change w.1 ((projectivePlane k).toScheme.residue C.1 ↑(hu.unit ^ n)) = _
    have hw0 : w.1 ((projectivePlane k).toScheme.residue C.1 (curveGerm C.1 j)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (residue_curveGerm_ne_zero C.1 j)
    rw [map_units_val_zpow, IsUnit.unit_spec, map_zpow₀]
    change _ = WithZero.exp (-(n * -WithZero.log
      (w.1 ((projectivePlane k).toScheme.residue C.1 (curveGerm C.1 j)))))
    rw [mul_neg, neg_neg, ← smul_eq_mul, WithZero.exp_zsmul, WithZero.exp_log hw0]

end Degree

/-! ## The intersection data -/

section Data

variable (k) in
/-- The degree of an `ℝ`-divisor of `ℙ²`. -/
def planeDegreeReal : Divisor ℝ (projectivePlane k) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun P => (primeDegree P : ℝ)

/-- The degree of an integral divisor as an `ℝ`-divisor is its degree. -/
theorem planeDegreeReal_toReal (D : Divisor ℤ (projectivePlane k)) :
    planeDegreeReal k D.toReal = ((planeDegree k D : ℤ) : ℝ) := by
  unfold planeDegreeReal planeDegree Divisor.toReal
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (h := fun P (a : ℝ) => a • (primeDegree P : ℝ))
      (fun _ => zero_smul _ _), Finsupp.sum, Finsupp.sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [smul_eq_mul]; push_cast; rfl

variable (k) in
/-- The class `D ↦ deg D` in the space of curve classes of `ℙ²`. -/
def degreeClass : CurveSpace (projectivePlane k) := fun D => planeDegreeReal k D.1

variable (k) in
/-- Let `k` have characteristic zero. The intersection data of `ℙ²`: `D · C = deg D · deg C`. -/
def planeIntersectionData [CharZero k] : IntersectionData (projectivePlane k) where
  dot D C := planeDegreeReal k D * planeCurveDegree C
  dot_cartier D _ C := ⟨_, isIntersectionNumber_projectivePlane D C, by
    rw [planeDegreeReal_toReal, Int.cast_mul]⟩
  dot_add D D' _ _ C := by rw [map_add, add_mul]
  dot_smul r D _ C := by rw [map_smul, smul_eq_mul, mul_assoc]
  finiteDim := by
    refine Submodule.finiteDimensional_of_le (Submodule.span_le.mpr ?_ : _ ≤ ℝ ∙ degreeClass k)
    rintro _ ⟨C, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨planeCurveDegree C, funext fun D => mul_comm _ _⟩

/-- The intersection number `D · C` on `ℙ²` is `deg D · deg C`. -/
theorem planeIntersectionData_dot [CharZero k] (D : Divisor ℝ (projectivePlane k))
    (C : Curve (projectivePlane k)) :
    (planeIntersectionData k).dot D C = planeDegreeReal k D * planeCurveDegree C :=
  rfl

/-- The class of a curve `C` of `ℙ²` is `deg C` times the class `D ↦ deg D`. -/
theorem curveClass_projectivePlane [CharZero k] (C : Curve (projectivePlane k)) :
    (planeIntersectionData k).curveClass C = (planeCurveDegree C : ℝ) • degreeClass k :=
  funext fun _ => mul_comm _ _

end Data

/-! ## The degree of a line -/

section Line

/-- The generic point of the line `X₁ = 0` has height one. -/
theorem height_planeLine_one : height (planeLine k 1).1 = 1 := by
  let L : (projectivePlane k).toScheme := (planeLine k 1).1
  have hgen : planeChart k 1 (genericPoint (affinePlane k).toScheme) =
      genericPoint (projectivePlane k).toScheme :=
    genericPoint_eq_of_isOpenImmersion (chartHom 1)
  have hlt : L < genericPoint (projectivePlane k).toScheme := by
    refine lt_of_le_not_ge (genericPoint_specializes L) fun h => planeLine_notMem (k := k) 1 ?_
    exact ⟨_, hgen.trans (Specializes.antisymm (x := L) h (genericPoint_specializes L)).eq.symm⟩
  have h2 : height L < 2 := by
    rw [← height_genericPoint_projectivePlane (k := k)]
    refine height_strictMono hlt (lt_of_le_of_lt (height_mono hlt.le) ?_)
    rw [height_genericPoint_projectivePlane]
    exact ENat.natCast_lt_top 2
  let y₀ : (affinePlane k).toScheme :=
    (⟨RingHom.ker (constantCoeff (R := k) (σ := Fin 2)), RingHom.ker_isPrime _⟩ : PrimeSpectrum (PlaneRing k))
  have hle : (toPlanePrime (coordDivisor k 0).1).asIdeal ≤ (toPlanePrime y₀).asIdeal := by
    change Ideal.span {X 0} ≤ RingHom.ker constantCoeff
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, constantCoeff_X]
  have hsp : L ⤳ planeChart k 0 y₀ := ((PrimeSpectrum.le_iff_specializes
    (toPlanePrime (coordDivisor k 0).1) (toPlanePrime y₀)).mp hle).map (planeChart k 0).continuous
  have hne : planeChart k 0 y₀ ≠ L := fun h => by
    have hy := (planeChart k 0).isOpenEmbedding.injective h
    have h1 : (X 1 : PlaneRing k) ∈ (toPlanePrime y₀).asIdeal := by
      change X 1 ∈ RingHom.ker constantCoeff
      rw [RingHom.mem_ker, constantCoeff_X]
    rw [hy] at h1
    change X 1 ∈ Ideal.span {X 0} at h1
    rw [Ideal.mem_span_singleton, X_dvd_X] at h1
    exact absurd h1 (by decide)
  have hlt0 : planeChart k 0 y₀ < L :=
    lt_of_le_not_ge hsp fun h => hne (Specializes.antisymm h hsp).eq
  have h0 : 0 < height L := height_pos.mpr (not_isMin_iff.mpr ⟨_, hlt0⟩)
  change height L = 1
  generalize height L = n at h0 h2
  induction n using ENat.recTopCoe with
  | top => exact absurd h2 (by decide)
  | coe n =>
    norm_cast at h0 h2 ⊢
    omega

variable (k) in
/-- The line `X₁ = 0` as a curve of `ℙ²`. -/
def lineCurve : Curve (projectivePlane k) := ⟨(planeLine k 1).1, height_planeLine_one⟩

/-- The degree of the line `X₁ = 0` is one. The function `X₀ / X₂` on the line is a coordinate `u`, so the residue field at the line is `k(u)`. The places of `k(u)` with a centre in the chart `2` are the places with `w u ≤ 1`. Exactly one of them has `w u < 1`, and its degree is one. -/
theorem planeCurveDegree_lineCurve : planeCurveDegree (lineCurve k) = 1 := by
  let L : (projectivePlane k).toScheme := (lineCurve k).1
  let κ := (projectivePlane k).toScheme.residueField L
  let : Algebra k κ := ((projectivePlane k).toResidueField L).toAlgebra
  let y₂ : (affinePlane k).toScheme := (coordDivisor k 1).1
  have hL2 : chartHom 2 y₂ = L :=
    congrArg Subtype.val (eq_planeChartDivisor_coord_of_notMem (k := k) (j := 2) (l := 1) rfl
      (planeLine_notMem 1)).symm
  have hL0 : L ∈ Set.range (planeChart k 0) := ⟨(coordDivisor k 0).1, rfl⟩
  have hfirst : firstChart L = 0 := by
    unfold firstChart
    simp [hL0]
  let hs : L ⤳ chartHom 2 y₂ := specializes_of_eq hL2.symm
  let ρ : PlaneRing k →+* κ := ((projectivePlane k).toScheme.residue L).hom.comp (chartGerm 2 y₂ hs)
  let u : κ := ρ (X 0)
  let π : PlaneRing k →ₐ[k] Polynomial k := MvPolynomial.aeval ![Polynomial.X, 0]
  have hρ : ∀ f, ρ f = Polynomial.aeval u (π f) := fun f => by
    have h := MvPolynomial.ringHom_ext (f := ρ)
      (g := (Polynomial.aeval u).toRingHom.comp π.toRingHom) (fun c => ?_) (fun i => ?_)
    · exact congrArg (fun g : PlaneRing k →+* κ => g f) h
    · change (projectivePlane k).toScheme.residue L (chartGerm 2 y₂ hs (C c)) =
        Polynomial.aeval u (π (C c))
      rw [residue_chartGerm_C, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.aeval_C]
      rfl
    · fin_cases i
      · change u = Polynomial.aeval u (π (X 0))
        simp [π]
      · change (projectivePlane k).toScheme.residue L (chartGerm 2 y₂ hs (X 1)) =
          Polynomial.aeval u (π (X 1))
        have h1 : π (X 1) = 0 := by simp [π]
        rw [h1, map_zero]
        exact (residue_chartGerm_eq_zero_iff 2 y₂ hL2 (X 1)).mpr (Ideal.subset_span rfl)
  have htrans : ∀ q : Polynomial k, Polynomial.aeval u q = 0 → q = 0 := fun q hq => by
    have hπq : π (Polynomial.aeval (X 0 : PlaneRing k) q) = q := by
      rw [← Polynomial.aeval_algHom_apply]
      simp [π]
    rw [← hπq, ← hρ] at hq
    have hm := (residue_chartGerm_eq_zero_iff 2 y₂ hL2 _).mp hq
    change _ ∈ Ideal.span {X 1} at hm
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hm
    rw [← hπq, hr, map_mul]
    simp [π]
  have hgen : ∀ z : κ, ∃ p q : Polynomial k,
      Polynomial.aeval u q ≠ 0 ∧ z * Polynomial.aeval u q = Polynomial.aeval u p := fun z => by
    obtain ⟨a, b, hb, hab⟩ := exists_residue_chartGerm 2 y₂ hL2 z
    refine ⟨π a, π b, ?_, ?_⟩
    · rw [← hρ]
      exact hb
    · rw [← hρ, ← hρ]
      exact hab
  have hu0 : u ≠ 0 := fun h => Polynomial.X_ne_zero (htrans Polynomial.X (by
    rw [Polynomial.aeval_X]
    exact h))
  obtain ⟨v, hv1, hv2⟩ := Valuation.exists_eq_exp_neg_one htrans hgen
  have hexp : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  let w₀ : Place (lineCurve k) := ⟨v, hv1, u, hv2⟩
  -- the germs of `Xᵢ / Xⱼ` at the line
  have hgerm0 : curveGerm L 0 = 1 := algebraMap_stalk_injective L (by
    rw [algebraMap_curveGerm hL0, hfirst, chartFun_self, map_one, map_one, map_one])
  have hgerm2 : (projectivePlane k).toScheme.residue L (curveGerm L 2) = u := by
    change _ = (projectivePlane k).toScheme.residue L (chartGerm 2 y₂ hs (X 0))
    congr 1
    refine algebraMap_stalk_injective L ?_
    rw [algebraMap_curveGerm ⟨y₂, hL2⟩, algebraMap_chartGerm, hfirst,
      chartFun_of_succAbove (i := 0) (j := 2) (l := 0) rfl]
  have hne1 : ∀ w : Place (lineCurve k), firstChart w.centre ≠ 1 := fun w h1 => by
    obtain ⟨h, -⟩ := w.isPlaceCentre_centre
    have hp : w.centre ∈ Set.range (planeChart k 1) := h1 ▸ mem_range_firstChart w.centre
    exact planeLine_notMem 1 (h.mem_open (planeChart k 1).opensRange.isOpen hp)
  have hle2 : ∀ w : Place (lineCurve k), firstChart w.centre = 2 → w.1 u ≤ 1 := fun w h2 => by
    obtain ⟨h, hc⟩ := w.isPlaceCentre_centre
    have hp : w.centre ∈ Set.range (planeChart k 2) := h2 ▸ mem_range_firstChart w.centre
    obtain ⟨y', hy'⟩ := hp
    change w.1 ((projectivePlane k).toScheme.residue L (chartGerm 2 y₂ hs (X 0))) ≤ 1
    rw [chartGerm_eq 2 hs (h.trans (specializes_of_eq hy'.symm))]
    exact Place.le_one_chartGerm w hc hy' _ _
  have hord0 : ∀ w : Place (lineCurve k), firstChart w.centre = 0 → placeOrder w = 0 :=
    fun w h0 => by
      rw [placeOrder_eq, h0]
      change -WithZero.log (w.1 ((projectivePlane k).toScheme.residue L (curveGerm L 0))) = 0
      rw [hgerm0, map_one, map_one, WithZero.log_one, neg_zero]
  have hord2 : ∀ w : Place (lineCurve k), firstChart w.centre = 2 →
      placeOrder w = -WithZero.log (w.1 u) := fun w h2 => by
    rw [placeOrder_eq, h2]
    change -WithZero.log (w.1 ((projectivePlane k).toScheme.residue L (curveGerm L 2))) = _
    rw [hgerm2]
  have hfin : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  -- the centre of `w₀` is not in the chart `0`
  have hw₀ : firstChart w₀.centre = 2 := by
    rcases hfin (firstChart w₀.centre) with hj | hj | hj
    · exfalso
      obtain ⟨h, hc⟩ := w₀.isPlaceCentre_centre
      have hp : w₀.centre ∈ Set.range (planeChart k 0) := hj ▸ mem_range_firstChart w₀.centre
      obtain ⟨y', hy'⟩ := hp
      let h' : L ⤳ chartHom 0 y' := h.trans (specializes_of_eq hy'.symm)
      have hprod : chartGerm 0 y' h' (X 1) * chartGerm 2 y₂ hs (X 0) = 1 :=
        algebraMap_stalk_injective L (by
          rw [map_mul, algebraMap_chartGerm, algebraMap_chartGerm, map_one]
          apply (planeChartEquiv k 2).injective
          rw [map_mul, RingEquiv.apply_symm_apply, map_one]
          exact planeChartEquiv_transition.1)
      have h1 := congrArg (fun s => v ((projectivePlane k).toScheme.residue L s)) hprod
      simp only [map_mul, map_one] at h1
      have hle := Place.le_one_chartGerm w₀ hc hy' h' (X 1)
      change v _ * v u = 1 at h1
      rw [hv2] at h1
      have := mul_le_of_le_one_left' (a := WithZero.exp (-1 : ℤ)) hle
      rw [h1] at this
      exact absurd this (not_le.mpr hexp)
    · exact absurd hj (hne1 w₀)
    · exact hj
  rw [planeCurveDegree, finsum_eq_single _ w₀ fun w hw => ?_]
  · have hdeg : w₀.degree = 1 := Place.degree_eq_one w₀ fun a ha =>
      Valuation.exists_sub_algebraMap_lt_one v hgen hv1 (hv2 ▸ hexp) hu0 ⟨u, hv2⟩ ha
    rw [hord2 w₀ hw₀, hdeg]
    change -WithZero.log (v u) * ((1 : ℕ) : ℤ) = 1
    rw [hv2, WithZero.log_exp]
    norm_num
  · rcases hfin (firstChart w.centre) with hj | hj | hj
    · rw [hord0 w hj, zero_mul]
    · exact absurd hj (hne1 w)
    · have hlt : ¬ w.1 u < 1 := fun hlt => hw (Subtype.ext
        (Valuation.eq_of_lt_one w.1 hgen v w.2.1 hv1 hlt (hv2 ▸ hexp) hu0 w.2.2 ⟨u, hv2⟩))
      rw [hord2 w hj, le_antisymm (hle2 w hj) (not_lt.mp hlt), WithZero.log_one, neg_zero,
        zero_mul]

/-- Let `k` have characteristic zero. The intersection number of a line `Xᵢ = 0` and the line `X₁ = 0` is one. -/
theorem dot_planeLine_lineCurve [CharZero k] (i : Fin 3) :
    (planeIntersectionData k).dot
      (Divisor.toReal (Finsupp.single (planeLine k i) (1 : ℤ))) (lineCurve k) = 1 := by
  rw [planeIntersectionData_dot, planeDegreeReal_toReal, planeDegree_planeLine,
    planeCurveDegree_lineCurve]
  norm_num

/-- Let `k` have characteristic zero. The space `N₁(ℙ²)` is the line spanned by the class `D ↦ deg D`. -/
theorem N₁_projectivePlane [CharZero k] : (planeIntersectionData k).N₁ = ℝ ∙ degreeClass k := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨C, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨planeCurveDegree C, (curveClass_projectivePlane C).symm⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    have h : (planeIntersectionData k).curveClass (lineCurve k) = degreeClass k := by
      rw [curveClass_projectivePlane, planeCurveDegree_lineCurve, Int.cast_one, one_smul]
    exact h ▸ Submodule.subset_span ⟨lineCurve k, rfl⟩

/-- Let `k` have characteristic zero. The space `N₁(ℙ²)` has dimension one. -/
theorem finrank_N₁_projectivePlane [CharZero k] :
    Module.finrank ℝ (planeIntersectionData k).N₁ = 1 := by
  rw [N₁_projectivePlane]
  refine finrank_span_singleton fun h => ?_
  have h1 := congrFun h ⟨Divisor.toReal (Finsupp.single (planeLine k 0) (1 : ℤ)),
    Submodule.subset_span ⟨_, isCartier_projectivePlane _, rfl⟩⟩
  change planeDegreeReal k _ = 0 at h1
  rw [planeDegreeReal_toReal, planeDegree_planeLine, Int.cast_one] at h1
  exact one_ne_zero h1

end Line

end MinimalModel
