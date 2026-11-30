/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.AffinePlaneDivisors

/-!
# Divisors on the projective plane

This file studies the divisors of the projective plane `ℙ²` over a field `k`.

* Each prime divisor of `ℙ²` is the line `Xᵢ = 0` or comes from a prime divisor of a chart (`MinimalModel.eq_planeLine_of_notMem`).
* Each divisor of `ℙ²` is Cartier (`MinimalModel.isCartier_projectivePlane`).
* The degree of a divisor of `ℙ²` (`MinimalModel.planeDegree`). A principal divisor has degree zero (`MinimalModel.planeDegree_eq_zero_of_isPrincipal`), and each divisor `D` is linearly equivalent to `deg D · L`, where `L` is the line `X₀ = 0` (`MinimalModel.isPrincipal_sub_planeDegree`).
* The line `L` is ample relative to `ℙ² → Spec k`, so `ℙ²` is projective (`MinimalModel.isProjective_projectivePlane`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order HomogeneousLocalization MvPolynomial MvPolynomial.ProjSpace

noncomputable section

namespace MinimalModel

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ## The charts of the projective plane -/

section Charts

variable (k : Type u) [Field k]

/-- The chart `i` is an open immersion into the scheme of `projectivePlane k`. -/
instance isOpenImmersion_planeChart' (i : Fin 3) :
    @IsOpenImmersion (affinePlane k).toScheme (projectivePlane k).toScheme (planeChart k i) :=
  inferInstanceAs (IsOpenImmersion (planeChart k i))

/-- The isomorphism of the function field of `ℙ²` with the function field of the chart `i`. -/
def planeChartEquiv (i : Fin 3) : FF (projectivePlane k) ≃+* FF (affinePlane k) :=
  functionFieldEquivOfIsOpenImmersion (planeChart k i)

variable {k}

/-- The isomorphism `planeChartEquiv k i` is `k`-linear. -/
theorem planeChartEquiv_algebraMap (i : Fin 3) (c : k) :
    planeChartEquiv k i (algebraMap k (FF (projectivePlane k)) c) =
      algebraMap k (FF (affinePlane k)) c :=
  functionFieldEquivOfIsOpenImmersion_algebraMap_of_comp (X := projectivePlane k) (planeChart k i)
    (planeChart_comp_P2Str k i) c

/-- The prime divisor of `ℙ²` given by a prime divisor `Q` of the chart `i`. -/
def planeChartDivisor (i : Fin 3) (Q : PrimeDivisor (affinePlane k)) :
    PrimeDivisor (projectivePlane k) :=
  ⟨planeChart k i Q.1, (coheight_isOpenImmersion (planeChart k i) Q.1).trans Q.2⟩

/-- The chart `i` is injective on prime divisors. -/
theorem planeChartDivisor_injective (i : Fin 3) :
    Function.Injective (planeChartDivisor (k := k) i) := fun a b h => by
  have h' := congrArg Subtype.val h
  exact Subtype.ext ((planeChart k i).isOpenEmbedding.injective h')

/-- The order of a rational function along `planeChartDivisor i Q` is its order along `Q` on the chart `i`. -/
theorem ordAt_planeChartDivisor (i : Fin 3) (Q : PrimeDivisor (affinePlane k))
    (φ : FF (projectivePlane k)) :
    ordAt φ (planeChartDivisor i Q) = ordAt (planeChartEquiv k i φ) Q :=
  ordAt_isOpenImmersion (X := projectivePlane k) (planeChart k i) rfl φ

/-- A prime divisor of `ℙ²` in the range of the chart `i` comes from a prime divisor of the chart. -/
theorem exists_eq_planeChartDivisor (i : Fin 3) {P : PrimeDivisor (projectivePlane k)}
    (h : P.1 ∈ Set.range (planeChart k i)) :
    ∃ Q : PrimeDivisor (affinePlane k), P = planeChartDivisor i Q := by
  obtain ⟨y, hy⟩ := h
  have hQ : coheight y = 1 := by
    rw [← coheight_isOpenImmersion (planeChart k i) y]
    exact (congrArg coheight hy).trans P.2
  exact ⟨⟨y, hQ⟩, Subtype.ext hy.symm⟩

/-- The preimage of the open set `X_{s l} ≠ 0` under the chart `i` is the open set `Tₗ ≠ 0`, where `s = Fin.succAbove i`. -/
theorem planeChart_preimage_basicOpen (i : Fin 3) (l : Fin 2) :
    planeChart k i ⁻¹ᵁ Proj.basicOpen (grading k 2) (X (i.succAbove l)) =
      PrimeSpectrum.basicOpen (X l : PlaneRing k) := by
  change planeChartSpec k i ⁻¹ᵁ Proj.basicOpen (grading k 2) (X (i.succAbove l)) = _
  rw [planeChartSpec, Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen (grading k 2)
    (X_mem_grading k 2 i) one_pos (X_mem_grading k 2 (i.succAbove l)) one_pos,
    SpecMap_preimage_basicOpen]
  congr 1
  change (awayEquiv (k := k) i).symm _ = _
  rw [RingEquiv.symm_apply_eq, awayEquiv_X]
  apply val_injective
  simp [awayCoord]

/-- A point of the chart `i` lies in the range of the chart `s l` exactly when `Tₗ` is not in its prime ideal, where `s = Fin.succAbove i`. -/
theorem planeChart_mem_range_iff (i : Fin 3) (l : Fin 2) (y : (affinePlane k).toScheme) :
    planeChart k i y ∈ Set.range (planeChart k (i.succAbove l)) ↔
      (X l : PlaneRing k) ∉ (toPlanePrime y).asIdeal := by
  change planeChart k i y ∈ ((planeChart k (i.succAbove l)).opensRange : Set (P2 k)) ↔ _
  rw [opensRange_planeChart k (i.succAbove l)]
  change y ∈ planeChart k i ⁻¹ᵁ Proj.basicOpen (grading k 2) (X (i.succAbove l)) ↔ _
  rw [planeChart_preimage_basicOpen]
  rfl

end Charts

/-! ## The lines `Xᵢ = 0` -/

section Lines

variable {k : Type u} [Field k]

/-- Let `P` be a prime divisor in the chart `j` and not in the chart `s l`, where `s = Fin.succAbove j`. Then `P` is the line `Tₗ = 0` of the chart `j`. -/
theorem eq_planeChartDivisor_coord {j : Fin 3} {l : Fin 2} {P : PrimeDivisor (projectivePlane k)}
    (hj : P.1 ∈ Set.range (planeChart k j)) (hP : P.1 ∉ Set.range (planeChart k (j.succAbove l))) :
    P = planeChartDivisor j (coordDivisor k l) := by
  obtain ⟨Q, rfl⟩ := exists_eq_planeChartDivisor j hj
  change planeChart k j Q.1 ∉ _ at hP
  rw [planeChart_mem_range_iff, not_not] at hP
  have hle : (toPlanePrime (coordDivisor k l).1).asIdeal ≤ (toPlanePrime Q.1).asIdeal := by
    change Ideal.span {X l} ≤ _
    rw [Ideal.span_singleton_le_iff_mem]
    exact hP
  rw [PrimeDivisor.eq_of_specializes ((PrimeSpectrum.le_iff_specializes
    (toPlanePrime (coordDivisor k l).1) (toPlanePrime Q.1)).mp hle)]

/-- The line `Tₗ = 0` of the chart `j` is not in the chart `s l`, where `s = Fin.succAbove j`. -/
theorem planeChartDivisor_coord_notMem (j : Fin 3) (l : Fin 2) :
    (planeChartDivisor j (coordDivisor k l)).1 ∉ Set.range (planeChart k (j.succAbove l)) := by
  change planeChart k j (coordDivisor k l).1 ∉ _
  rw [planeChart_mem_range_iff, not_not]
  exact Ideal.subset_span rfl

/-- Let `i = s l`, where `s = Fin.succAbove j`. A prime divisor that is not in the chart `i` is the line `Tₗ = 0` of the chart `j`. This is the line `Xᵢ = 0`. -/
theorem eq_planeChartDivisor_coord_of_notMem {i j : Fin 3} {l : Fin 2} (h : j.succAbove l = i)
    {P : PrimeDivisor (projectivePlane k)} (hP : P.1 ∉ Set.range (planeChart k i)) :
    P = planeChartDivisor j (coordDivisor k l) := by
  subst h
  refine eq_planeChartDivisor_coord ?_ hP
  obtain ⟨j', hj'⟩ := exists_mem_range_planeChart k P.1
  by_cases hjj : j' = j
  · exact hjj ▸ hj'
  have hi : j.succAbove l ≠ j' := fun h => hP (h ▸ hj')
  obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨m', hm'⟩ := Fin.exists_succAbove_eq (Ne.symm hjj)
  have hmm : m' ≠ m := by
    rintro rfl
    exact Fin.succAbove_ne j l (hm.symm.trans hm')
  rw [eq_planeChartDivisor_coord hj' (hm ▸ hP), ← hm']
  change planeChart k j' _ ∈ _
  rw [planeChart_mem_range_iff]
  change X m' ∉ Ideal.span {X m}
  rw [Ideal.mem_span_singleton, X_dvd_X]
  exact Ne.symm hmm

/-- A chart and a coordinate of it for each line `Xᵢ = 0`. The line `Xᵢ = 0` is the line `Tₗ = 0` of the chart `j`, where `(j, l) = lineIndex i`. -/
def lineIndex : Fin 3 → Fin 3 × Fin 2 := ![(2, 0), (0, 0), (0, 1)]

/-- The index `(lineIndex i).1.succAbove (lineIndex i).2` is `i`. -/
theorem succAbove_lineIndex (i : Fin 3) : (lineIndex i).1.succAbove (lineIndex i).2 = i := by
  fin_cases i <;> rfl

variable (k) in
/-- The line `Xᵢ = 0` of `ℙ²` as a prime divisor. -/
def planeLine (i : Fin 3) : PrimeDivisor (projectivePlane k) :=
  planeChartDivisor (lineIndex i).1 (coordDivisor k (lineIndex i).2)

/-- The line `Xᵢ = 0` is not in the chart `i`. -/
theorem planeLine_notMem (i : Fin 3) : (planeLine k i).1 ∉ Set.range (planeChart k i) := by
  have h := planeChartDivisor_coord_notMem (k := k) (lineIndex i).1 (lineIndex i).2
  rwa [succAbove_lineIndex] at h

/-- A prime divisor of `ℙ²` that is not in the chart `i` is the line `Xᵢ = 0`. -/
theorem eq_planeLine_of_notMem {i : Fin 3} {P : PrimeDivisor (projectivePlane k)}
    (hP : P.1 ∉ Set.range (planeChart k i)) : P = planeLine k i :=
  eq_planeChartDivisor_coord_of_notMem (succAbove_lineIndex i) hP

/-- A prime divisor of `ℙ²` is the line `X₀ = 0` or comes from a prime divisor of the chart `0`. -/
theorem eq_planeLine_zero_or_exists (P : PrimeDivisor (projectivePlane k)) :
    P = planeLine k 0 ∨ ∃ Q : PrimeDivisor (affinePlane k), P = planeChartDivisor 0 Q := by
  by_cases hP : P.1 ∈ Set.range (planeChart k 0)
  · exact Or.inr (exists_eq_planeChartDivisor 0 hP)
  · exact Or.inl (eq_planeLine_of_notMem hP)

/-- The line `X₀ = 0` does not come from the chart `0`. -/
theorem planeLine_zero_ne (Q : PrimeDivisor (affinePlane k)) : planeLine k 0 ≠ planeChartDivisor 0 Q :=
  fun h => planeLine_notMem 0 ⟨Q.1, (congrArg Subtype.val h).symm⟩

/-- Let `y` be a point of `ℙ²` that is not in the chart `i`. Then `y` is a specialization of the generic point of the line `Xᵢ = 0`. -/
theorem planeLine_specializes {i : Fin 3} {y : (projectivePlane k).toScheme}
    (hy : y ∉ Set.range (planeChart k i)) : (planeLine k i).1 ⤳ y := by
  obtain ⟨j, z, rfl⟩ := exists_mem_range_planeChart k y
  have hij : i ≠ j := fun h => hy (h ▸ ⟨z, rfl⟩)
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
  change planeChart k j z ∉ Set.range (planeChart k (j.succAbove l)) at hy
  rw [planeChart_mem_range_iff, not_not] at hy
  have hle : (toPlanePrime (coordDivisor k l).1).asIdeal ≤ (toPlanePrime z).asIdeal := by
    change Ideal.span {X l} ≤ _
    rw [Ideal.span_singleton_le_iff_mem]
    exact hy
  have hsp := ((PrimeSpectrum.le_iff_specializes (toPlanePrime (coordDivisor k l).1)
    (toPlanePrime z)).mp hle).map (planeChart k j).continuous
  rw [← eq_planeLine_of_notMem (planeChartDivisor_coord_notMem j l)]
  exact hsp

/-- A point of `ℙ²` is not in the chart `i` exactly when it is a specialization of the generic point of the line `Xᵢ = 0`. -/
theorem planeLine_specializes_iff (i : Fin 3) (y : (projectivePlane k).toScheme) :
    (planeLine k i).1 ⤳ y ↔ y ∉ Set.range (planeChart k i) := by
  refine ⟨fun h hy => planeLine_notMem i (h.mem_open ?_ hy), planeLine_specializes⟩
  exact (planeChart k i).opensRange.isOpen

end Lines

/-! ## The transition from the chart `0` to the chart `2` -/

section Transition

variable (k : Type u) [Field k]

/-- The ring `A_(X₀ X₂)` of the open set `X₀ X₂ ≠ 0` of `ℙ²`. -/
abbrev Away02 : Type u := Away (grading k 2) (X 0 * X 2 : MvPolynomial (Fin 3) k)

/-- The ring `A_(X₀ X₂)` is a domain, because it is a subring of the localization `A[1 / (X₀ X₂)]`. -/
instance : IsDomain (Away02 k) := by
  have hne : (X 0 * X 2 : MvPolynomial (Fin 3) k) ≠ 0 := mul_ne_zero (X_ne_zero 0) (X_ne_zero 2)
  have : IsDomain (Localization.Away (X 0 * X 2 : MvPolynomial (Fin 3) k)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  exact Function.Injective.isDomain (algebraMap (Away02 k) (Localization.Away _))
    fun a b h => val_injective _ h

/-- The open immersion of `Spec A_(X₀ X₂)` onto the open set `X₀ X₂ ≠ 0` of `ℙ²`. -/
def ι02 : Spec (CommRingCat.of (Away02 k)) ⟶ P2 k :=
  Proj.awayι (grading k 2) (X 0 * X 2)
    (SetLike.mul_mem_graded (X_mem_grading k 2 0) (X_mem_grading k 2 2)) (Nat.lt_add_right 1 one_pos)

/-- The map `ι02` is an open immersion. -/
instance : IsOpenImmersion (ι02 k) := by
  unfold ι02
  infer_instance

variable {k}

/-- The rational function on `ℙ²` given by a polynomial `f` on the chart `0`. -/
def planeFun (f : PlaneRing k) : FF (projectivePlane k) :=
  (planeChartEquiv k 0).symm (algebraMap (PlaneRing k) (FF (affinePlane k)) f)

/-- The map `planeFun` is multiplicative. -/
theorem planeFun_mul (f g : PlaneRing k) : planeFun (f * g) = planeFun f * planeFun g := by
  rw [planeFun, planeFun, planeFun, map_mul, map_mul]

/-- The rational function `planeFun f` of a nonzero polynomial `f` is not zero. -/
theorem planeFun_ne_zero {f : PlaneRing k} (hf : f ≠ 0) : planeFun f ≠ 0 := fun h =>
  algebraMap_plane_ne_zero hf ((planeChartEquiv k 0).symm.injective (h.trans (map_zero _).symm))

/-- The rational function `planeFun (C c)` is the constant `c`. -/
theorem planeFun_C (c : k) : planeFun (C c) = algebraMap k (FF (projectivePlane k)) c := by
  rw [planeFun, RingEquiv.symm_apply_eq, planeChartEquiv_algebraMap,
    IsScalarTower.algebraMap_apply k (PlaneRing k) (FF (affinePlane k))]
  rfl

/-- Let `g : A_(Xᵢ) → A_(X₀ X₂)` be the restriction map. Then the function field of `ℙ²` and the function field of the chart `i` map to the function field of `Spec A_(X₀ X₂)` in the same way, and a polynomial `a` goes to the class of `g a`. -/
theorem exists_planeChartEquiv_transition (i : Fin 3) (g : Away (grading k 2) (X i) →+* Away02 k)
    (hg : Spec.map (CommRingCat.ofHom g) ≫
      Proj.awayι (grading k 2) (X i) (X_mem_grading k 2 i) one_pos = ι02 k) :
    ∃ e : FF (affinePlane k) ≃+* (Spec (CommRingCat.of (Away02 k))).functionField,
      (∀ φ : FF (projectivePlane k),
        functionFieldEquivOfIsOpenImmersion (ι02 k) φ = e (planeChartEquiv k i φ)) ∧
      ∀ a : PlaneRing k, e (algebraMap (PlaneRing k) (FF (affinePlane k)) a) =
        (Spec (CommRingCat.of (Away02 k))).presheaf.germ ⊤ (genericPoint _) trivial
          ((Scheme.ΓSpecIso (CommRingCat.of (Away02 k))).inv.hom (g (awayEquiv i a))) := by
  let φJ : CommRingCat.of (PlaneRing k) ⟶ CommRingCat.of (Away02 k) :=
    CommRingCat.ofHom (g.comp (awayEquiv i).toRingHom)
  let J : Spec (CommRingCat.of (Away02 k)) ⟶ (affinePlane k).toScheme := Spec.map φJ
  have hJ : J ≫ planeChart k i = ι02 k := by
    rw [← hg]
    change Spec.map φJ ≫ Spec.map (planeChartRingIso k i).hom ≫ _ = _
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    change g ((awayEquiv i) ((awayEquiv i).symm a)) = g a
    rw [RingEquiv.apply_symm_apply]
  have : IsOpenImmersion (J ≫ planeChart k i) := by
    rw [hJ]
    infer_instance
  have : IsOpenImmersion J := IsOpenImmersion.of_comp J (planeChart k i)
  refine ⟨functionFieldEquivOfIsOpenImmersion J, fun φ => ?_, fun a => ?_⟩
  · exact (functionFieldEquivOfIsOpenImmersion_congr _ hJ.symm φ).trans
      (functionFieldEquivOfIsOpenImmersion_comp (planeChart k i) J φ)
  · refine (functionFieldEquivOfIsOpenImmersion_germ_top J
      ((Scheme.ΓSpecIso (CommRingCat.of (PlaneRing k))).inv.hom a)).trans ?_
    congr 1
    exact (congrArg (fun f => f.hom a) (Scheme.ΓSpecIso_inv_naturality φJ)).symm

/-- Let `Tⱼ` be the coordinates of the chart `0` and `Sⱼ` the coordinates of the chart `2`. Then `T₁ = 1 / S₀` and `T₀ = S₁ / S₀`. -/
theorem planeChartEquiv_transition :
    planeChartEquiv k 2 (planeFun (X 1)) * algebraMap (PlaneRing k) (FF (affinePlane k)) (X 0) = 1 ∧
      planeChartEquiv k 2 (planeFun (X 0)) * algebraMap (PlaneRing k) (FF (affinePlane k)) (X 0) =
        algebraMap (PlaneRing k) (FF (affinePlane k)) (X 1) := by
  obtain ⟨e0, h0, hc0⟩ := exists_planeChartEquiv_transition (k := k) 0
    (awayMap (grading k 2) (X_mem_grading k 2 2) rfl)
    (Proj.SpecMap_awayMap_awayι (grading k 2) (f_deg := X_mem_grading k 2 0) (hm := one_pos)
      (g_deg := X_mem_grading k 2 2) (hx := rfl))
  obtain ⟨e2, h2, hc2⟩ := exists_planeChartEquiv_transition (k := k) 2
    (awayMap (grading k 2) (X_mem_grading k 2 0) (mul_comm (X 0) (X 2)))
    (Proj.SpecMap_awayMap_awayι (grading k 2) (f_deg := X_mem_grading k 2 2) (hm := one_pos)
      (g_deg := X_mem_grading k 2 0) (hx := mul_comm (X 0) (X 2)))
  have ht : ∀ f, e2 (planeChartEquiv k 2 (planeFun f)) =
      e0 (algebraMap (PlaneRing k) (FF (affinePlane k)) f) := fun f => by
    rw [← h2, h0, planeFun, RingEquiv.apply_symm_apply]
  have s01 : (0 : Fin 3).succAbove 1 = 2 := rfl
  have s00 : (0 : Fin 3).succAbove 0 = 1 := rfl
  have s20 : (2 : Fin 3).succAbove 0 = 0 := rfl
  have s21 : (2 : Fin 3).succAbove 1 = 1 := rfl
  have hA : awayMap (grading k 2) (X_mem_grading k 2 2)
      (rfl : (X 0 * X 2 : MvPolynomial (Fin 3) k) = X 0 * X 2) (awayCoord 0 1) *
      awayMap (grading k 2) (X_mem_grading k 2 0) (mul_comm (X 0) (X 2)) (awayCoord 2 0) = 1 := by
    apply val_injective
    simp only [val_mul, val_one, awayCoord, awayMap_mk, Away.val_mk, Localization.mk_mul, s01, s20]
    rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [Submonoid.coe_mul, OneMemClass.coe_one]; ring⟩
  have hB : awayMap (grading k 2) (X_mem_grading k 2 2)
      (rfl : (X 0 * X 2 : MvPolynomial (Fin 3) k) = X 0 * X 2) (awayCoord 0 0) *
      awayMap (grading k 2) (X_mem_grading k 2 0) (mul_comm (X 0) (X 2)) (awayCoord 2 0) =
      awayMap (grading k 2) (X_mem_grading k 2 0) (mul_comm (X 0) (X 2)) (awayCoord 2 1) := by
    apply val_injective
    simp only [val_mul, awayCoord, awayMap_mk, Away.val_mk, Localization.mk_mul, s00, s20, s21]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [Submonoid.coe_mul, OneMemClass.coe_one]; ring⟩
  constructor
  · apply e2.injective
    rw [map_mul, ht, map_one, hc0, hc2, awayEquiv_X, awayEquiv_X, ← map_mul, ← map_mul, hA,
      map_one, map_one]
  · apply e2.injective
    rw [map_mul, ht, hc0, hc2, hc2, awayEquiv_X, awayEquiv_X, awayEquiv_X, ← map_mul, ← map_mul, hB]

/-- In the coordinates of the chart `2`, a polynomial `f` on the chart `0` is `f (S₁ / S₀, 1 / S₀)`. -/
theorem planeChartEquiv_two_planeFun (f : PlaneRing k) :
    planeChartEquiv k 2 (planeFun f) =
      aeval ![algebraMap (PlaneRing k) (FF (affinePlane k)) (X 1) *
          (algebraMap (PlaneRing k) (FF (affinePlane k)) (X 0))⁻¹,
        (algebraMap (PlaneRing k) (FF (affinePlane k)) (X 0))⁻¹] f := by
  have hu : algebraMap (PlaneRing k) (FF (affinePlane k)) (X 0) ≠ 0 :=
    algebraMap_plane_ne_zero (X_ne_zero 0)
  obtain ⟨h1, h0⟩ := planeChartEquiv_transition (k := k)
  let τ : PlaneRing k →+* FF (affinePlane k) :=
    ((planeChartEquiv k 0).symm.trans (planeChartEquiv k 2)).toRingHom.comp
      (algebraMap (PlaneRing k) (FF (affinePlane k)))
  have hτ : ∀ f, τ f = planeChartEquiv k 2 (planeFun f) := fun _ => rfl
  have h : τ = (aeval ![algebraMap (PlaneRing k) (FF (affinePlane k)) (X 1) *
      (algebraMap (PlaneRing k) (FF (affinePlane k)) (X 0))⁻¹,
        (algebraMap (PlaneRing k) (FF (affinePlane k)) (X 0))⁻¹]).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · rw [hτ, planeFun_C, planeChartEquiv_algebraMap]
      simp
    · rw [hτ]
      fin_cases i
      · simp only [Fin.zero_eta, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
          Matrix.cons_val_zero]
        exact (eq_mul_inv_iff_mul_eq₀ hu).mpr h0
      · simp only [Fin.mk_one, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact eq_inv_of_mul_eq_one_left h1
  rw [← hτ, h]
  rfl

end Transition

/-! ## Divisors on the projective plane -/

section Divisors

variable {k : Type u} [Field k]

/-- The order of `planeFun f` along a prime divisor `Q` of the chart `0` is the order of `f` along `Q`. -/
theorem ordAt_planeFun_planeChartDivisor (f : PlaneRing k) (Q : PrimeDivisor (affinePlane k)) :
    ordAt (planeFun f) (planeChartDivisor 0 Q) =
      ordAt (algebraMap (PlaneRing k) (FF (affinePlane k)) f) Q := by
  rw [ordAt_planeChartDivisor, planeFun, RingEquiv.apply_symm_apply]

/-- A nonzero polynomial `f` of total degree `d` on the chart `0` has order `-d` along the line `X₀ = 0`. -/
theorem ordAt_planeFun_planeLine_zero {f : PlaneRing k} (hf : f ≠ 0) :
    ordAt (planeFun f) (planeLine k 0) = -(f.totalDegree : ℤ) := by
  change ordAt _ (planeChartDivisor 2 (coordDivisor k 0)) = _
  rw [ordAt_planeChartDivisor, planeChartEquiv_two_planeFun, ordAt_aeval_inv_coordDivisor hf]

/-- Let `p` generate the prime ideal of a prime divisor `Q` of the chart `0`. Then the divisor of `planeFun p` is `Q - d L`, where `d` is the total degree of `p` and `L` is the line `X₀ = 0`. -/
theorem isDivOn_planeFun {Q : PrimeDivisor (affinePlane k)} {p : PlaneRing k}
    (h : Ideal.span {p} = (toPlanePrime Q.1).asIdeal) :
    IsDivOn (Finsupp.single (planeChartDivisor 0 Q) 1 -
      (p.totalDegree : ℤ) • Finsupp.single (planeLine k 0) 1) (planeFun p) Set.univ := by
  classical
  have hp := ne_zero_of_span_eq h
  refine ⟨planeFun_ne_zero hp, fun P _ => ?_⟩
  rcases eq_planeLine_zero_or_exists P with rfl | ⟨Q', rfl⟩
  · rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne' (planeLine_zero_ne Q).symm, ordAt_planeFun_planeLine_zero hp]
    simp
  · rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne' (planeLine_zero_ne Q'),
      ordAt_planeFun_planeChartDivisor, ← (isDivOn_algebraMap_plane h).2 Q' trivial,
      Finsupp.single_apply, Finsupp.single_apply, (planeChartDivisor_injective 0).eq_iff]
    simp

/-- Each prime divisor of `ℙ²` is the divisor of a rational function on the chart `i`. -/
theorem exists_isDivOn_single_planeChart (i : Fin 3) (P : PrimeDivisor (projectivePlane k)) :
    ∃ φ, IsDivOn (Finsupp.single P 1) φ (Set.range (planeChart k i)) := by
  classical
  by_cases hP : P.1 ∈ Set.range (planeChart k i)
  · obtain ⟨Q, rfl⟩ := exists_eq_planeChartDivisor i hP
    have hD := isDivOn_algebraMap_plane (span_planeGen Q)
    refine ⟨(planeChartEquiv k i).symm (algebraMap (PlaneRing k) (FF (affinePlane k)) (planeGen Q)),
      fun h => hD.1 ((planeChartEquiv k i).symm.injective (h.trans (map_zero _).symm)),
      fun P' hP' => ?_⟩
    obtain ⟨Q', rfl⟩ := exists_eq_planeChartDivisor i hP'
    rw [ordAt_planeChartDivisor, RingEquiv.apply_symm_apply, ← hD.2 Q' trivial,
      Finsupp.single_apply, Finsupp.single_apply, (planeChartDivisor_injective i).eq_iff]
  · refine ⟨1, one_ne_zero, fun P' hP' => ?_⟩
    rw [ordAt_one, Finsupp.single_eq_of_ne']
    rintro rfl
    exact hP hP'

/-- Each divisor of `ℙ²` is Cartier. -/
theorem isCartier_projectivePlane (D : Divisor ℤ (projectivePlane k)) : IsCartier D := fun x => by
  obtain ⟨i, hi⟩ := exists_mem_range_planeChart k x
  obtain ⟨φ, hφ⟩ := exists_isDivOn_of_single (exists_isDivOn_single_planeChart i) D
  exact ⟨(planeChart k i).opensRange, hi, φ, hφ⟩

/-- The zero divisor is the divisor of `1`. -/
private theorem isDivOn_zero_one_univ {X : NormalVariety k} :
    IsDivOn (0 : Divisor ℤ X) 1 Set.univ :=
  ⟨one_ne_zero, fun P _ => by rw [Finsupp.zero_apply, ordAt_one]⟩

/-! ## The degree of a divisor -/

open Classical in
/-- The degree of a prime divisor of `ℙ²`. It is the total degree of a generator of the prime ideal on the chart `0`, and `1` for the line `X₀ = 0`. -/
def primeDegree (P : PrimeDivisor (projectivePlane k)) : ℕ :=
  if h : ∃ Q, P = planeChartDivisor 0 Q then (planeGen h.choose).totalDegree else 1

variable (k) in
/-- The degree of a divisor of `ℙ²`. -/
def planeDegree : Divisor ℤ (projectivePlane k) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun P => (primeDegree P : ℤ)

/-- The degree of `n P` is `n` times the degree of the prime divisor `P`. -/
theorem planeDegree_single (P : PrimeDivisor (projectivePlane k)) (n : ℤ) :
    planeDegree k (Finsupp.single P n) = n * primeDegree P := by
  rw [planeDegree, Finsupp.linearCombination_single, smul_eq_mul]

/-- Let `p` generate the prime ideal of a prime divisor `Q` of the chart `0`. Then the degree of `Q` is the total degree of `p`. -/
theorem primeDegree_planeChartDivisor {Q : PrimeDivisor (affinePlane k)} {p : PlaneRing k}
    (h : Ideal.span {p} = (toPlanePrime Q.1).asIdeal) :
    primeDegree (planeChartDivisor 0 Q) = p.totalDegree := by
  have h' : ∃ Q', planeChartDivisor (k := k) 0 Q = planeChartDivisor 0 Q' := ⟨Q, rfl⟩
  rw [primeDegree, dite_eq_left_of_eq_true (eq_true h'), ← planeChartDivisor_injective 0 h'.choose_spec]
  exact totalDegree_planeGen h

/-- The degree of the line `X₀ = 0` is one. -/
theorem primeDegree_planeLine_zero : primeDegree (planeLine k 0) = 1 := by
  have h : ¬∃ Q, planeLine k 0 = planeChartDivisor 0 Q := fun ⟨Q, hQ⟩ => planeLine_zero_ne Q hQ
  rw [primeDegree, dite_eq_right_of_eq_false (eq_false h)]

/-- The degree of each line `Xᵢ = 0` is one. -/
theorem planeDegree_planeLine (i : Fin 3) : planeDegree k (Finsupp.single (planeLine k i) 1) = 1 := by
  rw [planeDegree_single, one_mul]
  fin_cases i
  · exact congrArg Nat.cast primeDegree_planeLine_zero
  · change ((primeDegree (planeChartDivisor 0 (coordDivisor k 0)) : ℕ) : ℤ) = 1
    rw [primeDegree_planeChartDivisor (p := X 0) rfl, totalDegree_X, Nat.cast_one]
  · change ((primeDegree (planeChartDivisor 0 (coordDivisor k 1)) : ℕ) : ℤ) = 1
    rw [primeDegree_planeChartDivisor (p := X 1) rfl, totalDegree_X, Nat.cast_one]

/-- The divisor of `planeFun f` for a nonzero polynomial `f` has degree zero. The proof factors `f` into prime polynomials. -/
theorem exists_isDivOn_planeFun {f : PlaneRing k} (hf : f ≠ 0) :
    ∃ D, IsDivOn D (planeFun f) Set.univ ∧ planeDegree k D = 0 := by
  revert hf
  refine UniqueFactorizationMonoid.induction_on_prime f (fun h => absurd rfl h) ?_ ?_
  · intro x hx hx0
    obtain ⟨c, -, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hx
    refine ⟨0, ⟨planeFun_ne_zero hx0, fun P _ => ?_⟩, map_zero _⟩
    rw [planeFun_C, ordAt_algebraMap, Finsupp.zero_apply]
  · intro a p ha hp ih _
    obtain ⟨D, hD, hD0⟩ := ih ha
    refine ⟨_ + D, planeFun_mul p a ▸ (isDivOn_planeFun (Q := primeDivisorOf hp) rfl).mul hD, ?_⟩
    rw [map_add, hD0, add_zero, map_sub, map_zsmul, planeDegree_single, planeDegree_single,
      primeDegree_planeChartDivisor (Q := primeDivisorOf hp) rfl, primeDegree_planeLine_zero]
    simp

/-- The divisor of a rational function on `ℙ²` has degree zero. -/
theorem planeDegree_eq_zero_of_isDivOn {D : Divisor ℤ (projectivePlane k)}
    {φ : FF (projectivePlane k)} (h : IsDivOn D φ Set.univ) : planeDegree k D = 0 := by
  obtain ⟨a, b, hb, hab⟩ :=
    IsFractionRing.div_surjective (A := PlaneRing k) (planeChartEquiv k 0 φ)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hab
    exact h.1 ((planeChartEquiv k 0).injective (hab.symm.trans (map_zero _).symm))
  obtain ⟨Da, hDa, hDa0⟩ := exists_isDivOn_planeFun ha0
  obtain ⟨Db, hDb, hDb0⟩ := exists_isDivOn_planeFun hb0
  have hφ : φ * planeFun b = planeFun a := by
    apply (planeChartEquiv k 0).injective
    rw [map_mul, planeFun, planeFun, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, ← hab,
      div_mul_cancel₀ _ (algebraMap_plane_ne_zero hb0)]
  have h1 := h.mul hDb
  rw [hφ] at h1
  have h2 : D + Db = Da := Finsupp.ext fun P => (h1.2 P trivial).trans (hDa.2 P trivial).symm
  have h3 := congrArg (planeDegree k) h2
  rwa [map_add, hDa0, hDb0, add_zero] at h3

/-- A principal divisor of `ℙ²` has degree zero. -/
theorem planeDegree_eq_zero_of_isPrincipal {D : Divisor ℤ (projectivePlane k)} (h : IsPrincipal D) :
    planeDegree k D = 0 :=
  let ⟨_, hφ⟩ := h
  planeDegree_eq_zero_of_isDivOn hφ

/-- A prime divisor `P` of `ℙ²` is linearly equivalent to `deg P · L`, where `L` is the line `X₀ = 0`. -/
theorem isPrincipal_single_sub (P : PrimeDivisor (projectivePlane k)) :
    IsPrincipal (Finsupp.single P 1 - (primeDegree P : ℤ) • Finsupp.single (planeLine k 0) 1) := by
  rcases eq_planeLine_zero_or_exists P with rfl | ⟨Q, rfl⟩
  · rw [primeDegree_planeLine_zero, Nat.cast_one, one_smul, sub_self]
    exact ⟨1, isDivOn_zero_one_univ⟩
  · rw [primeDegree_planeChartDivisor (span_planeGen Q)]
    exact ⟨_, isDivOn_planeFun (span_planeGen Q)⟩

/-- Each divisor `D` of `ℙ²` is linearly equivalent to `deg D · L`, where `L` is the line `X₀ = 0`. -/
theorem isPrincipal_sub_planeDegree (D : Divisor ℤ (projectivePlane k)) :
    IsPrincipal (D - planeDegree k D • Finsupp.single (planeLine k 0) 1) := by
  induction D using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, zero_smul, sub_zero]
    exact ⟨1, isDivOn_zero_one_univ⟩
  | add D D' hD hD' =>
    obtain ⟨φ, hφ⟩ := hD
    obtain ⟨ψ, hψ⟩ := hD'
    refine ⟨φ * ψ, ?_⟩
    convert hφ.mul hψ using 1
    rw [map_add, add_smul]
    abel
  | single P n =>
    obtain ⟨φ, hφ⟩ := isPrincipal_single_sub P
    refine ⟨φ ^ n, ?_⟩
    convert hφ.zpow n using 1
    rw [planeDegree_single, smul_sub, smul_smul, Finsupp.smul_single_one, Finsupp.smul_single_one]

/-- Two divisors of `ℙ²` are linearly equivalent exactly when they have the same degree. -/
theorem isPrincipal_sub_iff (D D' : Divisor ℤ (projectivePlane k)) :
    IsPrincipal (D - D') ↔ planeDegree k D = planeDegree k D' := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := planeDegree_eq_zero_of_isPrincipal h
    rwa [map_sub, sub_eq_zero] at h1
  · obtain ⟨φ, hφ⟩ := isPrincipal_sub_planeDegree D
    obtain ⟨ψ, hψ⟩ := isPrincipal_sub_planeDegree D'
    refine ⟨φ * ψ⁻¹, ?_⟩
    convert hφ.mul (hψ.zpow (-1)) using 1
    · rw [h, neg_smul, one_smul]
      abel
    · rw [zpow_neg_one]

end Divisors

/-! ## Ampleness of a line -/

section Ample

variable {k : Type u} [Field k]

/-- A point `y` of `W` is in the nonvanishing locus of a prime divisor `P` on `W` exactly when `y` is not a specialization of the point of `P`. -/
theorem mem_nonvanishing_single_iff_not_specializes {X : NormalVariety k} {W : Set X.toScheme}
    (P : PrimeDivisor X) (y : X.toScheme) :
    y ∈ nonvanishing (Finsupp.single P 1) W ↔ y ∈ W ∧ ¬P.1 ⤳ y := by
  classical
  refine ⟨fun h => ⟨h.1, fun hP => ?_⟩, fun h => ⟨h.1, fun P' hP' => ?_⟩⟩
  · have h1 := h.2 P hP
    rw [Finsupp.single_eq_same] at h1
    exact one_ne_zero h1
  · rw [Finsupp.single_eq_of_ne']
    rintro rfl
    exact h.2 hP'

/-- The line `Xᵢ = 0` minus the line `X₀ = 0` is a principal divisor. -/
theorem exists_isDivOn_planeLine_sub (i : Fin 3) :
    ∃ φ, IsDivOn (Finsupp.single (planeLine k i) 1 - Finsupp.single (planeLine k 0) 1) φ Set.univ := by
  have key : ∀ l : Fin 2, ∃ φ, IsDivOn (Finsupp.single (planeChartDivisor 0 (coordDivisor k l)) 1 -
      Finsupp.single (planeLine k 0) 1) φ Set.univ := fun l => by
    have h := isDivOn_planeFun (k := k) (Q := coordDivisor k l) (p := X l) rfl
    rw [totalDegree_X, Nat.cast_one, one_smul] at h
    exact ⟨_, h⟩
  fin_cases i
  · exact ⟨1, (sub_self (Finsupp.single (planeLine k 0) (1 : ℤ))).symm ▸ isDivOn_zero_one_univ⟩
  · exact key 0
  · exact key 1

/-- The line `L` given by `X₀ = 0` is ample relative to the structure morphism `ℙ² → Spec k`. Near a point of the chart `i` a section of `L` with the divisor `Xᵢ = 0` works, and its nonvanishing locus is the chart `i`. -/
theorem isRelAmple_planeLine : IsRelAmple (Finsupp.single (planeLine k 0) 1) (projectivePlane k).str := by
  classical
  have : IsAffine (affinePlane k).toScheme :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (PlaneRing k))))
  refine ⟨isCartier_projectivePlane _, fun V _ => ⟨isCartier_projectivePlane _, fun x hx => ?_⟩⟩
  have hW : ∀ y, y ∈ (projectivePlane k).str ⁻¹ᵁ V := fun y => by
    change (projectivePlane k).str y ∈ V
    rw [Subsingleton.elim ((projectivePlane k).str y) ((projectivePlane k).str x)]
    exact hx
  obtain ⟨i, hi⟩ := exists_mem_range_planeChart k x
  obtain ⟨φ, hφ⟩ := exists_isDivOn_planeLine_sub (k := k) i
  have hN : nonvanishing (Finsupp.single (planeLine k i) 1) ((projectivePlane k).str ⁻¹ᵁ V) =
      Set.range (planeChart k i) := by
    ext y
    rw [mem_nonvanishing_single_iff_not_specializes, planeLine_specializes_iff, not_not]
    exact and_iff_right (hW y)
  refine ⟨1, one_pos, φ, Finsupp.single (planeLine k i) 1, ?_, fun P _ => ?_, ?_,
    (planeChart k i).opensRange, isAffineOpen_opensRange _, ?_⟩
  · rw [Nat.cast_one, one_smul]
    exact hφ.mono (Set.subset_univ _)
  · rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  · rw [hN]
    exact hi
  · rw [hN]
    rfl

/-- The projective plane is projective. -/
theorem isProjective_projectivePlane : IsProjective (projectivePlane k) :=
  ⟨isProper_projectivePlane k, Finsupp.single (planeLine k 0) 1, isRelAmple_planeLine⟩

end Ample

end MinimalModel
