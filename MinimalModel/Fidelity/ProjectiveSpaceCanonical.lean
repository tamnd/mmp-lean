/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectiveSpaceIntersection
import MinimalModel.Fidelity.SmoothLc
import MinimalModel.ForMathlib.AlternatingMapShear
import MinimalModel.ForMathlib.DerivationFractionField

/-!
# The canonical divisor of the projective space

This file gives the canonical divisor of the projective space `ℙⁿ⁺¹` over a field `k`, and a model of the structure `PairModel` on `ℙⁿ⁺¹`. It is the fifth part of the check F2 of S22 (`TerminationLc4Rational`) on `ℙ⁴`. The method is the method of `MinimalModel/Fidelity/ProjectivePlaneCanonical.lean` for `ℙ²`.

* The partial derivatives `∂ / ∂Tₗ` of `k[T₀, ..., Tₙ₋₁]` extend to derivations of the function field of `𝔸ⁿ` (`MinimalModel.spaceDeriv`). On the chart `j` of `ℙⁿ`, they give derivations of `k(ℙⁿ)` that keep the stalk at each point of the chart (`MinimalModel.spaceChartDeriv_mem`).
* The Jacobian determinant of these derivations gives a linear map from the top forms to `k(ℙⁿ)` that sends `g dT₀ ∧ ... ∧ dTₙ₋₁` to `g` (`MinimalModel.spaceFormCoeff`). So on the chart `j`, the form `g dT₀ ∧ ... ∧ dTₙ₋₁` is regular at a point exactly when `g` is regular there (`MinimalModel.smul_spaceChartForm_mem_formLattice_iff`).
* The Hartogs property holds at each point of `ℙⁿ` (`MinimalModel.isHartogsAt_projectiveSpace`), because it holds on the affine space.
* Let `Tₗ = Xₗ₊₁ / X₀` be the coordinates of the chart `0` of `ℙⁿ⁺¹`, and fix an index `p`. Replace `Tₚ` with `1 / Tₚ` and each other `Tₗ` with `Tₗ / Tₚ`. The top form of the new functions is `-Tₚ^(-(n + 2))` times the top form of the `Tₗ` (`MinimalModel.spaceWedge_spaceQuotCoord`). For `p = 0`, the new functions are the coordinates of the chart `1` (`MinimalModel.spaceCoord_one_eq`).
* The canonical divisor: the divisor of `dT₀ ∧ ... ∧ dTₙ` is `-(n + 2) H`, where `H` is the hyperplane `X₀ = 0` (`MinimalModel.projectiveSpaceCanonical`). At each point, this form is a unit times a top form of functions that are regular at the point (`MinimalModel.projectiveSpaceCanonical_isGeneratedAt`).
* The pair `(ℙⁿ⁺¹, 0)` with this canonical divisor, the intersection numbers of `ℙⁿ⁺¹` and the projectivity of `ℙⁿ⁺¹` give a `PairModel` (`MinimalModel.projectiveSpacePairModel`). The pair is canonical, klt and lc (`MinimalModel.projectiveSpacePair_isLc`), and `K · C = -(n + 2) deg C` for each curve `C` (`MinimalModel.dot_projectiveSpaceCanonical`).

The general fact about alternating maps is in `MinimalModel/ForMathlib/AlternatingMapShear.lean`.
-/

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {n : ℕ}

/-! ## The derivations of the affine space -/

section Derivations

instance : Algebra.FormallyEtale (SpaceRing k n) (FF (affineSpace k n)) :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (SpaceRing k n))

variable (k n) in
/-- The derivation `∂ / ∂Tₗ` of the function field of the affine space. -/
def spaceDeriv (l : Fin n) : Derivation k (FF (affineSpace k n)) (FF (affineSpace k n)) :=
  (pderiv l : Derivation k (SpaceRing k n) (SpaceRing k n)).extendOfFormallyEtale

/-- On a polynomial, the derivation `spaceDeriv k n l` is the partial derivative. -/
theorem spaceDeriv_algebraMap (l : Fin n) (a : SpaceRing k n) :
    spaceDeriv k n l (algebraMap (SpaceRing k n) (FF (affineSpace k n)) a) =
      algebraMap (SpaceRing k n) (FF (affineSpace k n)) (pderiv l a) :=
  Derivation.extendOfFormallyEtale_algebraMap _ a

/-- The derivation `∂ / ∂Tₗ` keeps the stalk at each point of the affine space. -/
theorem spaceDeriv_mem (l : Fin n) (y : (affineSpace k n).toScheme) {a : FF (affineSpace k n)}
    (ha : a ∈ stalkSubring y) : spaceDeriv k n l a ∈ stalkSubring y :=
  Derivation.map_mem_range_of_isLocalization (S := (affineSpace k n).toScheme.presheaf.stalk y)
    (AffSpace.toPrime y).asIdeal.primeCompl _ (fun b => ⟨_, (spaceDeriv_algebraMap l b).symm⟩) ha

variable (k n) in
/-- The derivation `∂ / ∂Tₗ` of the chart `j`, carried to the function field of `ℙⁿ` by `spaceChartEquiv k n j`. -/
def spaceChartDeriv (j : Fin (n + 1)) (l : Fin n) :
    Derivation k (FF (projectiveSpace k n)) (FF (projectiveSpace k n)) :=
  Derivation.mk'
    { toFun := fun a => (spaceChartEquiv k n j).symm (spaceDeriv k n l (spaceChartEquiv k n j a))
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun c a => by
        have hc : (spaceChartEquiv k n j).symm (algebraMap k (FF (affineSpace k n)) c) =
            algebraMap k (FF (projectiveSpace k n)) c := by
          rw [RingEquiv.symm_apply_eq, spaceChartEquiv_algebraMap]
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, spaceChartEquiv_algebraMap,
          ← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def, map_mul, hc,
          ← Algebra.smul_def] }
    fun a b => by
      change (spaceChartEquiv k n j).symm (spaceDeriv k n l (spaceChartEquiv k n j (a * b))) =
        a * (spaceChartEquiv k n j).symm (spaceDeriv k n l (spaceChartEquiv k n j b)) +
        b * (spaceChartEquiv k n j).symm (spaceDeriv k n l (spaceChartEquiv k n j a))
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]

theorem spaceChartDeriv_apply (j : Fin (n + 1)) (l : Fin n) (a : FF (projectiveSpace k n)) :
    spaceChartDeriv k n j l a =
      (spaceChartEquiv k n j).symm (spaceDeriv k n l (spaceChartEquiv k n j a)) :=
  rfl

/-- An element of `k(ℙⁿ)` is regular at the point `y` of the chart `j` exactly when its image on the chart `j` is regular at `y`. -/
theorem mem_stalkSubring_spaceChart_iff (j : Fin (n + 1)) (y : (affineSpace k n).toScheme)
    (φ : FF (projectiveSpace k n)) :
    φ ∈ stalkSubring (spaceChart k n j y) ↔ spaceChartEquiv k n j φ ∈ stalkSubring y := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨stalkRingEquivOfIsOpenImmersion (spaceChartHom j) y s,
      (functionFieldEquivOfIsOpenImmersion_algebraMap (spaceChartHom j) y s).symm⟩
  · rintro ⟨t, ht⟩
    refine ⟨(stalkRingEquivOfIsOpenImmersion (spaceChartHom j) y).symm t, ?_⟩
    apply (spaceChartEquiv k n j).injective
    refine (functionFieldEquivOfIsOpenImmersion_algebraMap (spaceChartHom j) y _).trans ?_
    rw [RingEquiv.apply_symm_apply]
    exact ht

/-- The derivations of the chart `j` keep the stalk at each point of the chart. -/
theorem spaceChartDeriv_mem (j : Fin (n + 1)) (l : Fin n) (y : (affineSpace k n).toScheme)
    {a : FF (projectiveSpace k n)} (ha : a ∈ stalkSubring (spaceChart k n j y)) :
    spaceChartDeriv k n j l a ∈ stalkSubring (spaceChart k n j y) := by
  rw [mem_stalkSubring_spaceChart_iff, spaceChartDeriv_apply, RingEquiv.apply_symm_apply]
  exact spaceDeriv_mem l y ((mem_stalkSubring_spaceChart_iff j y a).mp ha)

variable (k n) in
/-- The coordinate `Tₗ` of the chart `j`, as an element of `k(ℙⁿ)`. -/
def spaceCoord (j : Fin (n + 1)) (l : Fin n) : FF (projectiveSpace k n) :=
  (spaceChartEquiv k n j).symm (algebraMap (SpaceRing k n) (FF (affineSpace k n)) (X l))

theorem spaceChartDeriv_spaceCoord (j : Fin (n + 1)) (l m : Fin n) :
    spaceChartDeriv k n j l (spaceCoord k n j m) = if m = l then 1 else 0 := by
  rw [spaceChartDeriv_apply, spaceCoord, RingEquiv.apply_symm_apply, spaceDeriv_algebraMap]
  split_ifs with h
  · rw [h, pderiv_X_self, map_one, map_one]
  · rw [pderiv_X_of_ne h, map_zero, map_zero]

/-- The coordinates of the chart `j` are regular at each point of the chart. -/
theorem spaceCoord_mem (j : Fin (n + 1)) (l : Fin n) (y : (affineSpace k n).toScheme) :
    spaceCoord k n j l ∈ stalkSubring (spaceChart k n j y) := by
  rw [mem_stalkSubring_spaceChart_iff, spaceCoord, RingEquiv.apply_symm_apply]
  exact AffSpace.algebraMap_mem_stalkSubring y (X l)

end Derivations

/-! ## The Hartogs property -/

/-- The projective space has the Hartogs property at each point: a rational function with no pole along the prime divisors through `x` is regular at `x`. -/
theorem isHartogsAt_projectiveSpace (x : (projectiveSpace k n).toScheme) : IsHartogsAt x := by
  obtain ⟨j, y, rfl⟩ := exists_mem_range_spaceChart k n x
  intro f hf h
  rw [mem_stalkSubring_spaceChart_iff]
  refine AffSpace.isHartogsAt n y _ ((map_ne_zero _).mpr hf) fun Q hQ => ?_
  rw [← ordAt_spaceChartDivisor]
  exact h _ (hQ.map (spaceChart k n j).continuous)

/-! ## The top forms -/

section Forms

/-- The indices of the top forms of `ℙⁿ` are the elements of `Fin n`. -/
def spaceIndex : Fin (projectiveSpace k n).dim ≃ Fin n := finCongr (projectiveSpace_dim k n)

variable (k n) in
/-- The top forms `ω₀ ∧ ... ∧ ωₙ₋₁` of `ℙⁿ`, as an alternating map of `n` one-forms. -/
def spaceWedgeMap :
    KaehlerDifferential k (FF (projectiveSpace k n)) [⋀^Fin n]→ₗ[FF (projectiveSpace k n)]
      TopForm (projectiveSpace k n) :=
  (exteriorPower.ιMulti (FF (projectiveSpace k n)) (projectiveSpace k n).dim).domDomCongr spaceIndex

variable (k n) in
/-- The top form `da₀ ∧ ... ∧ daₙ₋₁` of `ℙⁿ`. -/
def spaceWedge (a : Fin n → FF (projectiveSpace k n)) : TopForm (projectiveSpace k n) :=
  spaceWedgeMap k n fun l => KaehlerDifferential.D k (FF (projectiveSpace k n)) (a l)

theorem spaceWedge_eq (a : Fin n → FF (projectiveSpace k n)) :
    spaceWedge k n a = exteriorPower.ιMulti (FF (projectiveSpace k n)) (projectiveSpace k n).dim
      (fun i => KaehlerDifferential.D k (FF (projectiveSpace k n)) (a (spaceIndex i))) :=
  rfl

variable (k n) in
/-- The linear map from the top forms of `ℙⁿ` to `k(ℙⁿ)` given by the Jacobian determinant of the derivations of the chart `j`. It sends `g dT₀ ∧ ... ∧ dTₙ₋₁` to `g`, where the `Tₗ` are the coordinates of the chart `j`. -/
def spaceFormCoeff (j : Fin (n + 1)) :
    TopForm (projectiveSpace k n) →ₗ[FF (projectiveSpace k n)] FF (projectiveSpace k n) :=
  exteriorPower.alternatingMapLinearEquiv
    ((Matrix.detRowAlternating.compLinearMap
      (LinearMap.pi fun l => (spaceChartDeriv k n j l).liftKaehlerDifferential)).domDomCongr
        spaceIndex.symm)

theorem spaceFormCoeff_ιMulti (j : Fin (n + 1))
    (a : Fin (projectiveSpace k n).dim → FF (projectiveSpace k n)) :
    spaceFormCoeff k n j (exteriorPower.ιMulti (FF (projectiveSpace k n)) (projectiveSpace k n).dim
      (fun i => KaehlerDifferential.D k (FF (projectiveSpace k n)) (a i))) =
      Matrix.det (Matrix.of fun r l => spaceChartDeriv k n j l (a (spaceIndex.symm r))) := by
  rw [spaceFormCoeff, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change Matrix.det (Matrix.of fun r l => (spaceChartDeriv k n j l).liftKaehlerDifferential
    (KaehlerDifferential.D k _ (a (spaceIndex.symm r)))) = _
  simp only [Derivation.liftKaehlerDifferential_comp_D]

theorem spaceFormCoeff_spaceWedge (j : Fin (n + 1)) (a : Fin n → FF (projectiveSpace k n)) :
    spaceFormCoeff k n j (spaceWedge k n a) =
      Matrix.det (Matrix.of fun r l => spaceChartDeriv k n j l (a r)) := by
  rw [spaceWedge_eq, spaceFormCoeff_ιMulti]
  simp only [Equiv.apply_symm_apply]

variable (k n) in
/-- The form `dT₀ ∧ ... ∧ dTₙ₋₁` of the chart `j`. -/
def spaceChartForm (j : Fin (n + 1)) : TopForm (projectiveSpace k n) :=
  spaceWedge k n (spaceCoord k n j)

theorem spaceFormCoeff_smul_spaceChartForm (j : Fin (n + 1)) (g : FF (projectiveSpace k n)) :
    spaceFormCoeff k n j (g • spaceChartForm k n j) = g := by
  rw [map_smul, spaceChartForm, spaceFormCoeff_spaceWedge]
  have h1 : (Matrix.of fun r l => spaceChartDeriv k n j l (spaceCoord k n j r)) = 1 := by
    ext r l
    rw [Matrix.of_apply, spaceChartDeriv_spaceCoord, Matrix.one_apply]
  rw [h1, Matrix.det_one, smul_eq_mul, mul_one]

theorem spaceChartForm_ne_zero (j : Fin (n + 1)) : spaceChartForm k n j ≠ 0 := fun h => by
  have := spaceFormCoeff_smul_spaceChartForm (k := k) j 1
  rw [one_smul, h, map_zero] at this
  exact zero_ne_one this

/-- The regular top forms at a point of the chart `j` go to regular functions under `spaceFormCoeff k n j`. -/
theorem spaceFormCoeff_mem (j : Fin (n + 1)) (y : (affineSpace k n).toScheme)
    {ω : TopForm (projectiveSpace k n)} (hω : ω ∈ formLattice (stalkSubring (spaceChart k n j y))) :
    spaceFormCoeff k n j ω ∈ stalkSubring (spaceChart k n j y) := by
  have hle : formLattice (stalkSubring (spaceChart k n j y)) ≤
      (stalkSubring (spaceChart k n j y)).toAddSubgroup.comap
        (spaceFormCoeff k n j).toAddMonoidHom := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro ω ⟨c, hc, a, ha, rfl⟩
    change spaceFormCoeff k n j (c • _) ∈ stalkSubring (spaceChart k n j y)
    rw [map_smul, spaceFormCoeff_ιMulti, smul_eq_mul, Matrix.det_apply]
    refine Subring.mul_mem _ hc (Subring.sum_mem _ fun σ _ => ?_)
    rw [Units.smul_def]
    exact zsmul_mem (Subring.prod_mem _ fun i _ => spaceChartDeriv_mem j i y (ha _)) _
  exact hle hω

/-- On the chart `j`, the form `g dT₀ ∧ ... ∧ dTₙ₋₁` is regular at a point of the chart exactly when `g` is regular there. -/
theorem smul_spaceChartForm_mem_formLattice_iff (j : Fin (n + 1)) (y : (affineSpace k n).toScheme)
    (g : FF (projectiveSpace k n)) :
    g • spaceChartForm k n j ∈ formLattice (stalkSubring (spaceChart k n j y)) ↔
      g ∈ stalkSubring (spaceChart k n j y) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := spaceFormCoeff_mem j y h
    rwa [spaceFormCoeff_smul_spaceChartForm] at this
  · exact AddSubgroup.subset_closure ⟨g, h, fun i => spaceCoord k n j (spaceIndex i),
      fun i => spaceCoord_mem j _ y, rfl⟩

end Forms

/-! ## A change of coordinates -/

section Change

/-- The order of `Tₗ = Xₗ₊₁ / X₀` along a prime divisor `P` of `ℙⁿ⁺¹` is the coefficient of `P` in `Hₗ₊₁ - H₀`, where `Hᵢ` is the hyperplane `Xᵢ = 0`. -/
theorem ordAt_spaceFun_X (l : Fin (n + 1)) (P : PrimeDivisor (projectiveSpace k (n + 1))) :
    ordAt (spaceFun (X l : SpaceRing k (n + 1))) P =
      Finsupp.single (hyperplane k n l.succ) 1 P - Finsupp.single (hyperplane k n 0) 1 P := by
  have h := (isDivOn_spaceFun (Q := AffSpace.coordDivisor k (n + 1) l) (p := X l) rfl).2 P trivial
  rw [← h, totalDegree_X, hyperplane_of_ne_zero (Fin.succ_ne_zero l), Fin.pred_succ]
  simp

theorem spaceFun_X_ne_zero (l : Fin (n + 1)) : spaceFun (X l : SpaceRing k (n + 1)) ≠ 0 :=
  spaceFun_ne_zero (X_ne_zero l)

variable (k n) in
/-- Fix an index `p`. These are the functions `1 / Tₚ` at `p` and `Tₗ / Tₚ` at each other `l`, where the `Tₗ = Xₗ₊₁ / X₀` are the coordinates of the chart `0` of `ℙⁿ⁺¹`. Up to their order, they are the coordinates of the chart `p + 1`. -/
def spaceQuotCoord (p : Fin (n + 1)) (l : Fin (n + 1)) : FF (projectiveSpace k (n + 1)) :=
  if l = p then (spaceFun (X p))⁻¹ else spaceFun (X l) * (spaceFun (X p))⁻¹

/-- The coordinates of the chart `0` of `ℙⁿ⁺¹` are the functions `Tₗ = Xₗ₊₁ / X₀`. -/
theorem spaceCoord_zero (l : Fin (n + 1)) :
    spaceCoord k (n + 1) 0 l = spaceFun (X l) :=
  rfl

/-- The top form of the functions `spaceQuotCoord k n p` is `-Tₚ^(-(n + 2))` times the form `dT₀ ∧ ... ∧ dTₙ` of the chart `0`. -/
theorem spaceWedge_spaceQuotCoord (p : Fin (n + 1)) :
    spaceWedge k (n + 1) (spaceQuotCoord k n p) =
      (-((spaceFun (X p : SpaceRing k (n + 1))) ^ (n + 2))⁻¹) • spaceChartForm k (n + 1) 0 := by
  set t : FF (projectiveSpace k (n + 1)) := spaceFun (X p) with ht_def
  have ht : t ≠ 0 := spaceFun_X_ne_zero p
  let D := KaehlerDifferential.D k (FF (projectiveSpace k (n + 1)))
  let b : Fin (n + 1) → FF (projectiveSpace k (n + 1)) := fun l => if l = p then -t⁻¹ ^ 2 else t⁻¹
  let c : Fin (n + 1) → FF (projectiveSpace k (n + 1)) := fun l => if l = p then 0 else spaceFun (X l)
  have hD : (fun l => D (spaceQuotCoord k n p l)) =
      fun l => b l • D (spaceCoord k (n + 1) 0 l) + c l • (b p • D (spaceCoord k (n + 1) 0 p)) := by
    funext l
    by_cases hl : l = p
    · simp only [spaceQuotCoord, b, c, hl, ite_true, zero_smul, add_zero, spaceCoord_zero, ← ht_def]
      exact Derivation.leibniz_inv _ _
    · simp only [spaceQuotCoord, b, c, hl, ite_true, ite_false, spaceCoord_zero, ← ht_def]
      rw [Derivation.leibniz, Derivation.leibniz_inv]
      module
  have hprod : ∏ l, b l = -((t ^ (n + 2))⁻¹) := by
    rw [Fintype.prod_eq_mul_prod_compl p]
    have hc : ∀ l ∈ ({p}ᶜ : Finset (Fin (n + 1))), b l = t⁻¹ := fun l hl => by
      simp only [b, Finset.notMem_singleton.mp (Finset.mem_compl.mp hl), ite_false]
    rw [Finset.prod_congr rfl hc, Finset.prod_const, Finset.card_compl, Finset.card_singleton,
      Fintype.card_fin, Nat.add_sub_cancel]
    simp only [b, ite_true]
    ring
  change spaceWedgeMap k (n + 1) (fun l => D (spaceQuotCoord k n p l)) = _
  rw [hD, AlternatingMap.map_smul_add_smul_self _ _ p b c (by simp only [c, ite_true]), hprod]
  rfl

end Change

/-! ## The gluing of the forms -/

section Gluing

/-- The coordinates of the chart `1` of `ℙⁿ⁺¹` are `1 / T₀` and `Tₗ / T₀` for `l ≠ 0`, where the `Tₗ` are the coordinates of the chart `0`. -/
theorem spaceCoord_one_eq : spaceCoord k (n + 1) 1 = spaceQuotCoord k n 0 := by
  have hT : ∀ l, spaceFun (X l) * spaceCoord k (n + 1) 1 0 =
      (spaceChartEquiv k (n + 1) 1).symm
        (algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1))) (AffSpace.oneCoord k n l)) :=
      fun l => by
    have h := congrArg (spaceChartEquiv k (n + 1) 1).symm (spaceChartEquiv_transition (k := k) l)
    rwa [map_mul, RingEquiv.symm_apply_apply] at h
  have h0 : spaceCoord k (n + 1) 1 0 = (spaceFun (X 0))⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [hT, AffSpace.oneCoord, Function.update_self, map_one, map_one]
  funext l
  by_cases hl : l = 0
  · subst hl
    rw [h0]
    simp only [spaceQuotCoord, ite_true]
  · have h := hT l
    rw [AffSpace.oneCoord, Function.update_of_ne hl, h0] at h
    simp only [spaceQuotCoord, hl, ite_false]
    rw [h]
    rfl

/-- With the coordinates `T₀, ..., Tₙ` of the chart `0` and `S₀, ..., Sₙ` of the chart `1`, `dS₀ ∧ ... ∧ dSₙ = -T₀^(-(n + 2)) dT₀ ∧ ... ∧ dTₙ`. -/
theorem spaceChartForm_one_eq :
    spaceChartForm k (n + 1) 1 =
      (-((spaceFun (X 0 : SpaceRing k (n + 1))) ^ (n + 2))⁻¹) • spaceChartForm k (n + 1) 0 := by
  rw [spaceChartForm, spaceCoord_one_eq, spaceWedge_spaceQuotCoord]

/-- The order of `T₀ = X₁ / X₀` along the hyperplane `X₀ = 0` is `-1`. -/
theorem ordAt_spaceFun_X_zero_hyperplane :
    ordAt (spaceFun (X 0 : SpaceRing k (n + 1))) (hyperplane k n 0) = -1 := by
  rw [ordAt_spaceFun_hyperplane_zero (X_ne_zero 0), totalDegree_X, Nat.cast_one]

/-- The form `g dT₀ ∧ ... ∧ dTₙ` is regular along the hyperplane `X₀ = 0` exactly when `g` vanishes to order at least `n + 2` there. -/
theorem smul_spaceChartForm_zero_mem_formLattice_hyperplane_iff {g : FF (projectiveSpace k (n + 1))}
    (hg : g ≠ 0) :
    g • spaceChartForm k (n + 1) 0 ∈ formLattice (stalkSubring (hyperplane k n 0).1) ↔
      (n : ℤ) + 2 ≤ ordAt g (hyperplane k n 0) := by
  set t : FF (projectiveSpace k (n + 1)) := spaceFun (X 0)
  have ht : t ≠ 0 := spaceFun_X_ne_zero 0
  have htn : t ^ (n + 2) ≠ 0 := pow_ne_zero _ ht
  have hω : spaceChartForm k (n + 1) 0 = (-(t ^ (n + 2))) • spaceChartForm k (n + 1) 1 := by
    rw [spaceChartForm_one_eq, smul_smul, neg_mul_neg, mul_inv_cancel₀ htn, one_smul]
  have hH : hyperplane k n 0 = spaceChartDivisor 1 (AffSpace.coordDivisor k (n + 1) 0) := by
    rw [hyperplane, hyperplaneIndex, dite_eq_left rfl]
  rw [hω, smul_smul, mul_neg, hH]
  refine (smul_spaceChartForm_mem_formLattice_iff 1 _ _).trans ?_
  rw [neg_mem_iff]
  refine (mem_stalkSubring_iff (spaceChartDivisor 1 _) (mul_ne_zero hg htn)).trans ?_
  rw [← hH, ordAt_mul hg htn, ← zpow_natCast, ordAt_zpow ht, ordAt_spaceFun_X_zero_hyperplane]
  push_cast
  constructor <;> intro h <;> linarith

end Gluing

/-! ## The canonical divisor -/

section Canonical

variable (k n) in
/-- The canonical divisor `-(n + 2) H` of `ℙⁿ⁺¹`, as the divisor of the form `dT₀ ∧ ... ∧ dTₙ` of the chart `0`. Here `H` is the hyperplane `X₀ = 0`. -/
def projectiveSpaceCanonical : CanonicalDivisor (projectiveSpace k (n + 1)) :=
  ⟨Finsupp.single (hyperplane k n 0) (-((n : ℤ) + 2)), spaceChartForm k (n + 1) 0,
    ⟨spaceChartForm_ne_zero 0, fun P g hg => by
      rcases eq_hyperplane_zero_or_exists P with rfl | ⟨Q, rfl⟩
      · rw [smul_spaceChartForm_zero_mem_formLattice_hyperplane_iff hg, Finsupp.single_eq_same,
          neg_neg]
      · refine (smul_spaceChartForm_mem_formLattice_iff 0 Q.1 g).trans ?_
        refine (mem_stalkSubring_iff (spaceChartDivisor 0 Q) hg).trans ?_
        rw [Finsupp.single_eq_of_ne' (hyperplane_zero_ne Q), neg_zero]⟩⟩

/-- The canonical divisor of `ℙⁿ⁺¹` is `-(n + 2) H`, where `H` is the hyperplane `X₀ = 0`. -/
theorem projectiveSpaceCanonical_K :
    (projectiveSpaceCanonical k n).K = Finsupp.single (hyperplane k n 0) (-((n : ℤ) + 2)) :=
  rfl

/-- The canonical divisor of `ℙⁿ⁺¹` is the divisor of `dT₀ ∧ ... ∧ dTₙ`, where `Tₗ = Xₗ₊₁ / X₀`. -/
theorem projectiveSpaceCanonical_ω :
    (projectiveSpaceCanonical k n).ω = spaceWedge k (n + 1) fun l => spaceFun (X l) :=
  rfl

/-- A prime divisor through a point of the chart `j` is not the hyperplane `Xⱼ = 0`. -/
theorem ne_hyperplane_of_specializes {j : Fin (n + 1 + 1)} {x : (projectiveSpace k (n + 1)).toScheme}
    (hx : x ∈ Set.range (spaceChart k (n + 1) j)) {Q : PrimeDivisor (projectiveSpace k (n + 1))}
    (hQ : Q.1 ⤳ x) : hyperplane k n j ≠ Q := fun h =>
  (hyperplane_specializes_iff j x).mp (h ▸ hQ) hx

/-- The order of `spaceQuotCoord k n p l` along a prime divisor through a point of the chart `p + 1` is not negative. -/
theorem ordAt_spaceQuotCoord_nonneg {p : Fin (n + 1)} {x : (projectiveSpace k (n + 1)).toScheme}
    (hx : x ∈ Set.range (spaceChart k (n + 1) p.succ)) (l : Fin (n + 1))
    {Q : PrimeDivisor (projectiveSpace k (n + 1))} (hQ : Q.1 ⤳ x) :
    0 ≤ ordAt (spaceQuotCoord k n p l) Q := by
  classical
  have hp := Finsupp.single_eq_of_ne' (b := (1 : ℤ)) (ne_hyperplane_of_specializes hx hQ)
  have hpos : ∀ i : Fin (n + 1 + 1), 0 ≤ Finsupp.single (hyperplane k n i) (1 : ℤ) Q := fun i => by
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  have ht := spaceFun_X_ne_zero (k := k) p
  unfold spaceQuotCoord
  split_ifs with hl
  · rw [← zpow_neg_one, ordAt_zpow ht, ordAt_spaceFun_X, hp]
    linarith [hpos 0]
  · rw [ordAt_mul (spaceFun_X_ne_zero l) (inv_ne_zero ht), ← zpow_neg_one, ordAt_zpow ht,
      ordAt_spaceFun_X, ordAt_spaceFun_X, hp]
    linarith [hpos l.succ]

/-- At each point `x` of `ℙⁿ⁺¹`, the form of the canonical divisor is `u • da₀ ∧ ... ∧ daₙ` with the `aₗ` regular at `x`, and the canonical divisor is the divisor of `u` near `x`. On the chart `0`, take `u = 1` and the coordinates `Tₗ`. On the chart `p + 1`, take `u = -Tₚ^(n + 2)` and the functions `spaceQuotCoord k n p`. -/
theorem projectiveSpaceCanonical_isGeneratedAt (x : (projectiveSpace k (n + 1)).toScheme) :
    (projectiveSpaceCanonical k n).IsGeneratedAt x := by
  by_cases hx : x ∈ Set.range (spaceChart k (n + 1) 0)
  · refine ⟨1, one_ne_zero, fun i => spaceCoord k (n + 1) 0 (spaceIndex i), fun i => ?_,
      (one_smul _ _).symm, fun Q hQ => ?_⟩
    · obtain ⟨y, rfl⟩ := hx
      exact spaceCoord_mem 0 _ y
    · rw [ordAt_one, projectiveSpaceCanonical_K,
        Finsupp.single_eq_of_ne' (ne_hyperplane_of_specializes hx hQ)]
  · obtain ⟨j, hj⟩ := exists_mem_range_spaceChart k (n + 1) x
    have hj0 : j ≠ 0 := fun h => hx (h ▸ hj)
    set p := j.pred hj0
    have hjp : j = p.succ := (Fin.succ_pred j hj0).symm
    rw [hjp] at hj
    set t : FF (projectiveSpace k (n + 1)) := spaceFun (X p)
    have ht : t ≠ 0 := spaceFun_X_ne_zero p
    have htn : t ^ (n + 2) ≠ 0 := pow_ne_zero _ ht
    refine ⟨-(t ^ (n + 2)), neg_ne_zero.mpr htn, fun i => spaceQuotCoord k n p (spaceIndex i),
      fun i => ?_, ?_, fun Q hQ => ?_⟩
    · change spaceQuotCoord k n p (spaceIndex i) ∈ _
      by_cases ha : spaceQuotCoord k n p (spaceIndex i) = 0
      · rw [ha]
        exact Subring.zero_mem _
      · exact isHartogsAt_projectiveSpace x _ ha fun Q hQ => ordAt_spaceQuotCoord_nonneg hj _ hQ
    · change spaceChartForm k (n + 1) 0 = _ • spaceWedge k (n + 1) (spaceQuotCoord k n p)
      rw [spaceWedge_spaceQuotCoord, smul_smul, neg_mul_neg, mul_inv_cancel₀ htn, one_smul]
    · have hneg : ordAt (-(t ^ (n + 2))) Q = ordAt (t ^ (n + 2)) Q := by
        rw [← neg_one_smul k (t ^ (n + 2)), ordAt_smul (neg_ne_zero.mpr one_ne_zero) htn]
      rw [hneg, ← zpow_natCast, ordAt_zpow ht, ordAt_spaceFun_X,
        Finsupp.single_eq_of_ne' (ne_hyperplane_of_specializes hj hQ), projectiveSpaceCanonical_K]
      by_cases h0 : hyperplane k n 0 = Q
      · rw [← h0, Finsupp.single_eq_same, Finsupp.single_eq_same]
        push_cast
        ring
      · rw [Finsupp.single_eq_of_ne' h0, Finsupp.single_eq_of_ne' h0]
        ring

end Canonical

/-! ## A model of `PairModel` -/

section Model

variable (k n) in
/-- The pair `(ℙⁿ⁺¹, 0)` with the canonical divisor `-(n + 2) H`. Each divisor of `ℙⁿ⁺¹` is Cartier, so `K` is `ℝ`-Cartier. -/
def projectiveSpacePair : Pair (projectiveSpace k (n + 1)) where
  K := projectiveSpaceCanonical k n
  Δ := 0
  nonneg := le_refl 0
  rCartier := by
    rw [add_zero]
    exact Submodule.subset_span ⟨_, isCartier_projectiveSpace _, rfl⟩

variable (k n) in
/-- Let `k` have characteristic zero. The projective space `ℙⁿ⁺¹` with the pair `(ℙⁿ⁺¹, 0)` and its intersection numbers is a `PairModel`. -/
def projectiveSpacePairModel [CharZero k] : PairModel k where
  X := projectiveSpace k (n + 1)
  P := projectiveSpacePair k n
  I := spaceIntersectionData k n
  projective := isProjective_projectiveSpace

/-- The model `(ℙⁿ⁺¹, 0)` has dimension `n + 1`. -/
theorem projectiveSpacePairModel_dim [CharZero k] : (projectiveSpacePairModel k n).X.dim = n + 1 :=
  projectiveSpace_dim k (n + 1)

/-- The pair `(ℙⁿ⁺¹, 0)` is canonical. -/
theorem projectiveSpacePair_isCanonical : IsCanonical (projectiveSpacePair k n) :=
  (projectiveSpacePair k n).isCanonical_of_generatedAt rfl projectiveSpaceCanonical_isGeneratedAt
    isHartogsAt_projectiveSpace

/-- The pair `(ℙⁿ⁺¹, 0)` is klt. -/
theorem projectiveSpacePair_isKlt : IsKlt (projectiveSpacePair k n) :=
  (projectiveSpacePair k n).isKlt_of_generatedAt rfl projectiveSpaceCanonical_isGeneratedAt
    isHartogsAt_projectiveSpace

/-- The pair `(ℙⁿ⁺¹, 0)` is lc. -/
theorem projectiveSpacePair_isLc : IsLc (projectiveSpacePair k n) :=
  (projectiveSpacePair k n).isLc_of_generatedAt rfl projectiveSpaceCanonical_isGeneratedAt
    isHartogsAt_projectiveSpace

/-- For the pair `(ℙⁿ⁺¹, 0)`, `K + Δ = -(n + 2) H`, where `H` is the hyperplane `X₀ = 0`. -/
theorem projectiveSpacePair_KΔ :
    (projectiveSpacePair k n).KΔ =
      Divisor.toReal (Finsupp.single (hyperplane k n 0) (-((n : ℤ) + 2))) :=
  add_zero _

/-- The degree of the canonical divisor of `ℙⁿ⁺¹` is `-(n + 2)`. -/
theorem spaceDegreeReal_projectiveSpacePair_KΔ :
    spaceDegreeReal k n (projectiveSpacePair k n).KΔ = -((n : ℝ) + 2) := by
  rw [projectiveSpacePair_KΔ, spaceDegreeReal_toReal, spaceDegree_single,
    primeSpaceDegree_hyperplane_zero]
  push_cast
  ring

/-- Let `k` have characteristic zero. On `ℙⁿ⁺¹`, `K · C = -(n + 2) deg C` for each curve `C`. -/
theorem dot_projectiveSpaceCanonical [CharZero k] (C : Curve (projectiveSpace k (n + 1))) :
    (spaceIntersectionData k n).dot (projectiveSpacePair k n).KΔ C =
      -((n : ℝ) + 2) * spaceCurveDegree C := by
  rw [spaceIntersectionData_dot, spaceDegreeReal_projectiveSpacePair_KΔ]

end Model

end MinimalModel
