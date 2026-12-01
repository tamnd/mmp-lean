/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectiveSpacePlaces
import MinimalModel.ForMathlib.StalkFunctionField

/-!
# Intersection numbers on the projective space

This file gives the intersection numbers of divisors and curves on the projective space `ℙⁿ⁺¹` over a field `k`. It is the fourth part of the check F2 of S22 (`TerminationLc4Rational`) on `ℙ⁴`. The method is the method of `MinimalModel/Fidelity/ProjectivePlaneIntersection.lean` for `ℙ²`.

* Germs: a polynomial `f` of the chart `j` has a germ at each point `x` that specializes to a point of the chart `j` (`MinimalModel.spaceChartGerm`). Its image in the function field is the rational function `f` of the chart `j` (`MinimalModel.algebraMap_spaceChartGerm`).
* The chart functions: the polynomial of the chart `j` for the rational function `Xᵢ / Xⱼ` (`MinimalModel.spaceChartFun`). Its divisor on the chart `j` is the hyperplane `Xᵢ = 0` (`MinimalModel.ordAt_spaceChartFun`).
* The degree of a curve: let `C` be a curve of `ℙⁿ` and let `i` be the first chart that contains `C`. At each place `w` of `C`, take the order of the function `Xᵢ / Xⱼ`, where `j` is the first chart that contains the centre of `w`. The degree `deg C` is the sum of these orders, each times the degree of `w` (`MinimalModel.spaceCurveDegree`). It is the intersection number of `C` with the hyperplane `Xᵢ = 0`, and it is not negative (`MinimalModel.spaceCurveDegree_nonneg`).
* Intersection numbers: let `k` have characteristic zero, and let `D` be a divisor of `ℙⁿ⁺¹`. Then `deg D · deg C` is the intersection number `D · C` (`MinimalModel.isIntersectionNumber_projectiveSpace`). The proof moves `D` to `deg D` times the hyperplane `Xᵢ = 0`.
* The intersection data: let `k` have characteristic zero. Then `D · C = deg D · deg C` gives an `IntersectionData` of `ℙⁿ⁺¹` (`MinimalModel.spaceIntersectionData`). The class of each curve `C` is `deg C` times the class `D ↦ deg D` (`MinimalModel.curveClass_projectiveSpace`).

The condition on the characteristic: the structures `PairModel` and `IntersectionData` do not fix the characteristic of `k`. The condition enters through the finite support of the orders in `IsIntersectionNumber`. Here this finite support comes from `MinimalModel.Place.finite_lt_one_projectiveSpace` and `MinimalModel.Place.finite_one_lt_projectiveSpace`, which need characteristic zero.
-/

universe u

open AlgebraicGeometry CategoryTheory Order MvPolynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {n : ℕ}

/-! ## Germs of the polynomials of a chart -/

section Germs

/-- The chart `j` as a morphism to the scheme of `projectiveSpace k n`. -/
abbrev spaceChartHom (j : Fin (n + 1)) :
    (affineSpace k n).toScheme ⟶ (projectiveSpace k n).toScheme :=
  spaceChart k n j

/-- The germ at `x` of a polynomial `f` of the chart `j`, for a point `x` that specializes to the point `y` of the chart `j`. -/
def spaceChartGerm (j : Fin (n + 1)) (y : (affineSpace k n).toScheme)
    {x : (projectiveSpace k n).toScheme} (h : x ⤳ spaceChartHom j y) :
    SpaceRing k n →+* (projectiveSpace k n).toScheme.presheaf.stalk x :=
  ((projectiveSpace k n).toScheme.presheaf.stalkSpecializes h).hom.comp
    ((stalkRingEquivOfIsOpenImmersion (spaceChartHom j) y).symm.toRingHom.comp
      (algebraMap (SpaceRing k n) ((affineSpace k n).toScheme.presheaf.stalk y)))

/-- The map from a stalk of `ℙⁿ` to the function field is injective. -/
theorem algebraMap_stalk_injective_projectiveSpace (x : (projectiveSpace k n).toScheme) :
    Function.Injective
      (algebraMap ((projectiveSpace k n).toScheme.presheaf.stalk x) (FF (projectiveSpace k n))) :=
  IsFractionRing.injective _ _

/-- The germ of a polynomial `f` of the chart `j` is the rational function `f` of the chart `j`. -/
theorem algebraMap_spaceChartGerm (j : Fin (n + 1)) (y : (affineSpace k n).toScheme)
    {x : (projectiveSpace k n).toScheme} (h : x ⤳ spaceChartHom j y) (f : SpaceRing k n) :
    algebraMap _ (FF (projectiveSpace k n)) (spaceChartGerm j y h f) =
      (spaceChartEquiv k n j).symm (algebraMap (SpaceRing k n) (FF (affineSpace k n)) f) := by
  rw [RingEquiv.eq_symm_apply]
  refine (congrArg (spaceChartEquiv k n j) (algebraMap_stalkSpecializes h _)).trans
    ((functionFieldEquivOfIsOpenImmersion_algebraMap (spaceChartHom j) y _).trans ?_)
  change algebraMap _ _ ((stalkRingEquivOfIsOpenImmersion (spaceChartHom j) y)
    ((stalkRingEquivOfIsOpenImmersion (spaceChartHom j) y).symm (algebraMap (SpaceRing k n) _ f))) = _
  rw [RingEquiv.apply_symm_apply, ← IsScalarTower.algebraMap_apply]

/-- The germ of a polynomial that is not in the prime ideal of `y` is a unit. -/
theorem isUnit_spaceChartGerm (j : Fin (n + 1)) (y : (affineSpace k n).toScheme)
    {x : (projectiveSpace k n).toScheme} (h : x ⤳ spaceChartHom j y) {f : SpaceRing k n}
    (hf : f ∉ (AffSpace.toPrime y).asIdeal) : IsUnit (spaceChartGerm j y h f) :=
  ((IsLocalization.map_units ((affineSpace k n).toScheme.presheaf.stalk y)
    (⟨f, hf⟩ : (AffSpace.toPrime y).asIdeal.primeCompl)).map
      (stalkRingEquivOfIsOpenImmersion (spaceChartHom j) y).symm).map
    ((projectiveSpace k n).toScheme.presheaf.stalkSpecializes h).hom

/-- The germ of `f` does not depend on the point `y` of the chart. -/
theorem spaceChartGerm_eq (j : Fin (n + 1)) {y y' : (affineSpace k n).toScheme}
    {x : (projectiveSpace k n).toScheme} (h : x ⤳ spaceChartHom j y) (h' : x ⤳ spaceChartHom j y')
    (f : SpaceRing k n) : spaceChartGerm j y h f = spaceChartGerm j y' h' f :=
  algebraMap_stalk_injective_projectiveSpace x
    (by rw [algebraMap_spaceChartGerm, algebraMap_spaceChartGerm])

/-- Let `p` be a centre of the place `w`, and let `p` be the point `y` of the chart `j`. Then `w` is at most one on the residue of the germ of each polynomial `f` of the chart `j`. -/
theorem Place.le_one_spaceChartGerm {C : Curve (projectiveSpace k n)} (w : Place C)
    {p : (projectiveSpace k n).toScheme} {h : C.1 ⤳ p} (hc : IsPlaceCentre w p h) {j : Fin (n + 1)}
    {y : (affineSpace k n).toScheme} (hy : spaceChartHom j y = p) (h' : C.1 ⤳ spaceChartHom j y)
    (f : SpaceRing k n) :
    w.1 ((projectiveSpace k n).toScheme.residue C.1 (spaceChartGerm j y h' f)) ≤ 1 := by
  subst hy
  exact hc.1 ((stalkRingEquivOfIsOpenImmersion (spaceChartHom j) y).symm (algebraMap _ _ f))

end Germs

/-! ## The chart functions `Xᵢ / Xⱼ` -/

section ChartFun

open Classical in
/-- The first chart that contains the point `x`: the least index `i` such that `x` is in the chart `i`. -/
def spaceFirstChart (x : (projectiveSpace k n).toScheme) : Fin (n + 1) :=
  (Finset.univ.filter fun i => x ∈ Set.range (spaceChart k n i)).min'
    (let ⟨i, hi⟩ := exists_mem_range_spaceChart k n x
     ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)

/-- The point `x` is in its first chart. -/
theorem mem_range_spaceFirstChart (x : (projectiveSpace k n).toScheme) :
    x ∈ Set.range (spaceChart k n (spaceFirstChart x)) := by
  classical
  unfold spaceFirstChart
  exact (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun i => x ∈ Set.range (spaceChart k n i)) _)).2

/-- The first chart of a point of the chart `0` is `0`. -/
theorem spaceFirstChart_eq_zero {x : (projectiveSpace k n).toScheme}
    (hx : x ∈ Set.range (spaceChart k n 0)) : spaceFirstChart x = 0 := by
  classical
  unfold spaceFirstChart
  refine le_antisymm ?_ (Fin.zero_le _)
  exact Finset.min'_le (Finset.univ.filter fun i => x ∈ Set.range (spaceChart k n i)) 0
    (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hx⟩)

variable (k n) in
/-- The polynomial of the chart `j` that gives the rational function `Xᵢ / Xⱼ`. It is `Tₗ` when `j.succAbove l = i`, and `1` when `i = j`. -/
def spaceChartFun (i j : Fin (n + 1)) : SpaceRing k n :=
  open Classical in
  if h : ∃ l, j.succAbove l = i then X h.choose else 1

/-- The polynomial for `Xᵢ / Xⱼ` is `Tₗ` when `j.succAbove l = i`. -/
theorem spaceChartFun_of_succAbove {i j : Fin (n + 1)} {l : Fin n} (h : j.succAbove l = i) :
    spaceChartFun k n i j = X l := by
  have h' : ∃ l, j.succAbove l = i := ⟨l, h⟩
  rw [spaceChartFun, dite_eq_left_of_eq_true (eq_true h')]
  exact congrArg X (Fin.succAbove_right_injective (h'.choose_spec.trans h.symm))

/-- The polynomial for `Xᵢ / Xᵢ` is `1`. -/
theorem spaceChartFun_self (i : Fin (n + 1)) : spaceChartFun k n i i = 1 := by
  have h : ¬∃ l, i.succAbove l = i := fun ⟨l, hl⟩ => Fin.succAbove_ne i l hl
  rw [spaceChartFun, dite_eq_right_of_eq_false (eq_false h)]

/-- The divisor of `Xᵢ / Xⱼ` on the chart `j` is the hyperplane `Xᵢ = 0`. -/
theorem ordAt_spaceChartFun (i j : Fin (n + 1 + 1)) (Q : PrimeDivisor (affineSpace k (n + 1))) :
    ordAt (algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1)))
      (spaceChartFun k (n + 1) i j)) Q =
      Finsupp.single (hyperplane k n i) 1 (spaceChartDivisor j Q) := by
  unfold spaceChartFun
  split_ifs with h
  · have hL : hyperplane k n i = spaceChartDivisor j (AffSpace.coordDivisor k (n + 1) h.choose) :=
      eq_spaceChartDivisor_coord_of_notMem h.choose_spec (hyperplane_notMem i)
    rw [hL, Finsupp.single_apply_left (spaceChartDivisor_injective j),
      (AffSpace.isDivOn_algebraMap (Q := AffSpace.coordDivisor k (n + 1) h.choose)
        (p := X h.choose) rfl).2 Q trivial]
  · have hij : i = j := by
      by_contra hij
      exact h (Fin.exists_succAbove_eq hij)
    subst hij
    rw [map_one, ordAt_one, Finsupp.single_eq_of_ne]
    intro hQ
    exact hyperplane_notMem i ⟨Q.1, congrArg Subtype.val hQ⟩

/-- The polynomial `spaceChartFun k n i j` is not in the prime ideal of a point `y` of the chart `j` that is also in the chart `i`. -/
theorem spaceChartFun_notMem {i j : Fin (n + 1)} {y : (affineSpace k n).toScheme}
    (hy : spaceChart k n j y ∈ Set.range (spaceChart k n i)) :
    spaceChartFun k n i j ∉ (AffSpace.toPrime y).asIdeal := by
  unfold spaceChartFun
  split_ifs with h
  · rw [← spaceChart_mem_range_iff, h.choose_spec]
    exact hy
  · exact (AffSpace.toPrime y).isPrime.one_notMem

end ChartFun

/-! ## The degree of a curve -/

section Degree

/-- The germ of `Xᵢ / Xⱼ` at `x`, where `i` is the first chart of `x`. It is a unit when `x` is in the chart `j`, and it is `1` otherwise. -/
def spaceCurveGerm (x : (projectiveSpace k n).toScheme) (j : Fin (n + 1)) :
    (projectiveSpace k n).toScheme.presheaf.stalk x :=
  open Classical in
  if h : x ∈ Set.range (spaceChart k n j) then
    spaceChartGerm j h.choose (specializes_of_eq h.choose_spec.symm)
      (spaceChartFun k n (spaceFirstChart x) j)
  else 1

/-- The germ `spaceCurveGerm x j` is a unit. -/
theorem isUnit_spaceCurveGerm (x : (projectiveSpace k n).toScheme) (j : Fin (n + 1)) :
    IsUnit (spaceCurveGerm x j) := by
  unfold spaceCurveGerm
  split_ifs with h
  · refine isUnit_spaceChartGerm _ _ _ (spaceChartFun_notMem ?_)
    rw [h.choose_spec]
    exact mem_range_spaceFirstChart x
  · exact isUnit_one

/-- The germ `spaceCurveGerm x j` is the rational function `Xᵢ / Xⱼ`. -/
theorem algebraMap_spaceCurveGerm {x : (projectiveSpace k n).toScheme} {j : Fin (n + 1)}
    (h : x ∈ Set.range (spaceChart k n j)) :
    algebraMap _ (FF (projectiveSpace k n)) (spaceCurveGerm x j) =
      (spaceChartEquiv k n j).symm (algebraMap (SpaceRing k n) (FF (affineSpace k n))
        (spaceChartFun k n (spaceFirstChart x) j)) := by
  rw [spaceCurveGerm, dite_eq_left_of_eq_true (eq_true h), algebraMap_spaceChartGerm]

/-- The residue of `spaceCurveGerm x j` is not zero. -/
theorem residue_spaceCurveGerm_ne_zero (x : (projectiveSpace k n).toScheme) (j : Fin (n + 1)) :
    (projectiveSpace k n).toScheme.residue x (spaceCurveGerm x j) ≠ 0 :=
  ((isUnit_spaceCurveGerm x j).map ((projectiveSpace k n).toScheme.residue x).hom).ne_zero

variable {C : Curve (projectiveSpace k n)}

/-- A centre of the place `w`. -/
def Place.spaceCentre (w : Place C) : (projectiveSpace k n).toScheme :=
  w.exists_isPlaceCentre_projectiveSpace.choose

/-- The point `Place.spaceCentre w` is a centre of `w`. -/
theorem Place.isPlaceCentre_spaceCentre (w : Place C) :
    ∃ h : C.1 ⤳ w.spaceCentre, IsPlaceCentre w w.spaceCentre h :=
  w.exists_isPlaceCentre_projectiveSpace.choose_spec

/-- The order of `Xᵢ / Xⱼ` at the place `w`, where `i` is the first chart of `C` and `j` is the first chart of the centre of `w`. -/
def spacePlaceOrder (w : Place C) : ℤ :=
  -WithZero.log (w.1 ((projectiveSpace k n).toScheme.residue C.1
    (spaceCurveGerm C.1 (spaceFirstChart w.spaceCentre))))

/-- The definition of `spacePlaceOrder`. -/
theorem spacePlaceOrder_eq (w : Place C) : spacePlaceOrder w =
    -WithZero.log (w.1 ((projectiveSpace k n).toScheme.residue C.1
      (spaceCurveGerm C.1 (spaceFirstChart w.spaceCentre)))) :=
  rfl

/-- The order of `Xᵢ / Xⱼ` at a place is not negative. Here `i` is the first chart of the curve, and `j` is the first chart of the centre of the place. -/
theorem spacePlaceOrder_nonneg (w : Place C) : 0 ≤ spacePlaceOrder w := by
  obtain ⟨h, hc⟩ := w.isPlaceCentre_spaceCentre
  obtain ⟨y, hy⟩ := mem_range_spaceFirstChart w.spaceCentre
  have hC : C.1 ∈ Set.range (spaceChart k n (spaceFirstChart w.spaceCentre)) :=
    h.mem_open (spaceChart k n _).opensRange.isOpen ⟨y, hy⟩
  have hle : w.1 ((projectiveSpace k n).toScheme.residue C.1
      (spaceCurveGerm C.1 (spaceFirstChart w.spaceCentre))) ≤ 1 := by
    rw [spaceCurveGerm, dite_eq_left_of_eq_true (eq_true hC),
      spaceChartGerm_eq _ _ (h.trans (specializes_of_eq hy.symm))]
    exact Place.le_one_spaceChartGerm w hc hy _ _
  have hne : w.1 ((projectiveSpace k n).toScheme.residue C.1
      (spaceCurveGerm C.1 (spaceFirstChart w.spaceCentre))) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (residue_spaceCurveGerm_ne_zero _ _)
  have hlog := (WithZero.log_le_log hne one_ne_zero).mpr hle
  rw [WithZero.log_one] at hlog
  rw [spacePlaceOrder_eq]
  omega

/-- The degree of a curve `C` of `ℙⁿ`. It is the sum over the places `w` of `C` of the order of `Xᵢ / Xⱼ` at `w`, times the degree of `w`. Here `i` is the first chart of `C` and `j` is the first chart of the centre of `w`. This is the intersection number of `C` with the hyperplane `Xᵢ = 0`. -/
def spaceCurveDegree (C : Curve (projectiveSpace k n)) : ℤ :=
  ∑ᶠ w : Place C, spacePlaceOrder w * (w.degree : ℤ)

/-- The degree of a curve of `ℙⁿ` is not negative. -/
theorem spaceCurveDegree_nonneg (C : Curve (projectiveSpace k n)) : 0 ≤ spaceCurveDegree C :=
  finsum_nonneg fun w => mul_nonneg (spacePlaceOrder_nonneg w) (Nat.cast_nonneg _)

/-- Let `k` have characteristic zero. Then `spacePlaceOrder w` is zero for all but finitely many places `w`. -/
theorem finite_support_spacePlaceOrder [CharZero k] (C : Curve (projectiveSpace k n)) :
    (Function.support (spacePlaceOrder (C := C))).Finite := by
  let z : Fin (n + 1) → (projectiveSpace k n).toScheme.residueField C.1 := fun j =>
    (projectiveSpace k n).toScheme.residue C.1 (spaceCurveGerm C.1 j)
  refine (Set.finite_iUnion fun j => (Place.finite_lt_one_projectiveSpace
    (residue_spaceCurveGerm_ne_zero C.1 j)).union (Place.finite_one_lt_projectiveSpace
      (residue_spaceCurveGerm_ne_zero C.1 j))).subset fun w hw => ?_
  rw [Set.mem_iUnion]
  refine ⟨spaceFirstChart w.spaceCentre, ?_⟩
  have hne : w.1 (z (spaceFirstChart w.spaceCentre)) ≠ 1 := fun h1 => hw (by
    change -WithZero.log (w.1 (z (spaceFirstChart w.spaceCentre))) = 0
    rw [h1, WithZero.log_one, neg_zero])
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- Let `k` have characteristic zero, and let `D` be a divisor of `ℙⁿ⁺¹` of degree `m`. Then `D · C = m · deg C`. The proof moves `D` to `m` times the hyperplane `Xᵢ = 0`, where `i` is the first chart of `C`. Near the centre of a place `w` in the chart `j`, the local equation of this divisor is `(Xᵢ / Xⱼ) ^ m`. -/
theorem isIntersectionNumber_projectiveSpace [CharZero k] (D : Divisor ℤ (projectiveSpace k (n + 1)))
    (C : Curve (projectiveSpace k (n + 1))) :
    IsIntersectionNumber D C (spaceDegree k n D * spaceCurveDegree C) := by
  set m := spaceDegree k n D
  set i := spaceFirstChart C.1
  obtain ⟨φ, hφ⟩ := isPrincipal_sub_spaceDegree D
  obtain ⟨ψ, hψ⟩ := exists_isDivOn_hyperplane_sub (k := k) (n := n) i
  have hg := (hφ.zpow (-1)).mul (hψ.zpow m)
  have hsupp : (Function.support fun w : Place C => m * spacePlaceOrder w).Finite :=
    (finite_support_spacePlaceOrder C).subset fun w hw h0 => hw (by
      change m * spacePlaceOrder w = 0
      rw [h0, mul_zero])
  refine ⟨_, hg.1, fun w => m * spacePlaceOrder w, hsupp, ?_, fun w => ?_⟩
  · rw [spaceCurveDegree, mul_finsum]
    exact finsum_congr fun w => by ring
  obtain ⟨h, hc⟩ := w.isPlaceCentre_spaceCentre
  set j := spaceFirstChart w.spaceCentre
  have hpU : w.spaceCentre ∈ Set.range (spaceChart k (n + 1) j) := mem_range_spaceFirstChart _
  have hCU : C.1 ∈ Set.range (spaceChart k (n + 1) j) :=
    h.mem_open (spaceChart k (n + 1) j).opensRange.isOpen hpU
  have hu := isUnit_spaceCurveGerm C.1 j
  refine ⟨w.spaceCentre, h, hc, (spaceChart k (n + 1) j).opensRange, hpU, ↑(hu.unit ^ m),
    (hu.unit ^ m).isUnit, fun Q hQ => ?_, ?_⟩
  · obtain ⟨Q', rfl⟩ := exists_eq_spaceChartDivisor j hQ
    have hne : algebraMap _ (FF (projectiveSpace k (n + 1))) (spaceCurveGerm C.1 j) ≠ 0 :=
      (hu.map (algebraMap _ (FF (projectiveSpace k (n + 1))))).ne_zero
    rw [map_units_val_zpow, IsUnit.unit_spec, ordAt_zpow hne, algebraMap_spaceCurveGerm hCU,
      ordAt_spaceChartDivisor j Q' ((spaceChartEquiv k (n + 1) j).symm _),
      RingEquiv.apply_symm_apply, ordAt_spaceChartFun, ← hg.2 _ trivial]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
    ring
  · change w.1 ((projectiveSpace k (n + 1)).toScheme.residue C.1 ↑(hu.unit ^ m)) = _
    have hw0 : w.1 ((projectiveSpace k (n + 1)).toScheme.residue C.1 (spaceCurveGerm C.1 j)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (residue_spaceCurveGerm_ne_zero C.1 j)
    rw [map_units_val_zpow, IsUnit.unit_spec, map_zpow₀]
    change _ = WithZero.exp (-(m * -WithZero.log
      (w.1 ((projectiveSpace k (n + 1)).toScheme.residue C.1 (spaceCurveGerm C.1 j)))))
    rw [mul_neg, neg_neg, ← smul_eq_mul, WithZero.exp_zsmul, WithZero.exp_log hw0]

end Degree

/-! ## The intersection data -/

section Data

variable (k n) in
/-- The degree of an `ℝ`-divisor of `ℙⁿ⁺¹`. -/
def spaceDegreeReal : Divisor ℝ (projectiveSpace k (n + 1)) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun P => (primeSpaceDegree P : ℝ)

/-- The degree of an integral divisor as an `ℝ`-divisor is its degree. -/
theorem spaceDegreeReal_toReal (D : Divisor ℤ (projectiveSpace k (n + 1))) :
    spaceDegreeReal k n D.toReal = ((spaceDegree k n D : ℤ) : ℝ) := by
  unfold spaceDegreeReal spaceDegree Divisor.toReal
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (h := fun P (a : ℝ) => a • (primeSpaceDegree P : ℝ))
      (fun _ => zero_smul _ _), Finsupp.sum, Finsupp.sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [smul_eq_mul]; push_cast; rfl

variable (k n) in
/-- The class `D ↦ deg D` in the space of curve classes of `ℙⁿ⁺¹`. -/
def spaceDegreeClass : CurveSpace (projectiveSpace k (n + 1)) := fun D => spaceDegreeReal k n D.1

variable (k n) in
/-- Let `k` have characteristic zero. The intersection data of `ℙⁿ⁺¹`: `D · C = deg D · deg C`. -/
def spaceIntersectionData [CharZero k] : IntersectionData (projectiveSpace k (n + 1)) where
  dot D C := spaceDegreeReal k n D * spaceCurveDegree C
  dot_cartier D _ C := ⟨_, isIntersectionNumber_projectiveSpace D C, by
    rw [spaceDegreeReal_toReal, Int.cast_mul]⟩
  dot_add D D' _ _ C := by rw [map_add, add_mul]
  dot_smul r D _ C := by rw [map_smul, smul_eq_mul, mul_assoc]
  finiteDim := by
    refine Submodule.finiteDimensional_of_le
      (Submodule.span_le.mpr ?_ : _ ≤ ℝ ∙ spaceDegreeClass k n)
    rintro _ ⟨C, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨spaceCurveDegree C, funext fun D => mul_comm _ _⟩

/-- The intersection number `D · C` on `ℙⁿ⁺¹` is `deg D · deg C`. -/
theorem spaceIntersectionData_dot [CharZero k] (D : Divisor ℝ (projectiveSpace k (n + 1)))
    (C : Curve (projectiveSpace k (n + 1))) :
    (spaceIntersectionData k n).dot D C = spaceDegreeReal k n D * spaceCurveDegree C :=
  rfl

/-- The class of a curve `C` of `ℙⁿ⁺¹` is `deg C` times the class `D ↦ deg D`. -/
theorem curveClass_projectiveSpace [CharZero k] (C : Curve (projectiveSpace k (n + 1))) :
    (spaceIntersectionData k n).curveClass C = (spaceCurveDegree C : ℝ) • spaceDegreeClass k n :=
  funext fun _ => mul_comm _ _

/-- Let `k` have characteristic zero. The space `N₁(ℙⁿ⁺¹)` is in the line spanned by the class `D ↦ deg D`. -/
theorem N₁_projectiveSpace_le [CharZero k] :
    (spaceIntersectionData k n).N₁ ≤ ℝ ∙ spaceDegreeClass k n := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨C, rfl⟩
  exact Submodule.mem_span_singleton.mpr ⟨spaceCurveDegree C, (curveClass_projectiveSpace C).symm⟩

end Data

end MinimalModel
