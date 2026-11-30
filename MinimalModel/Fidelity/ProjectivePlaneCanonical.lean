/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectivePlaneIntersection
import MinimalModel.ForMathlib.DerivationFractionField
import MinimalModel.Statements.LowDim

/-!
# The canonical divisor of the projective plane

This file gives the canonical divisor of the projective plane `ℙ²` over a field `k`, and a model of the structure `PairModel` on `ℙ²`.

* The partial derivatives `∂ / ∂Tₗ` of `k[T₀, T₁]` extend to derivations of the function field of `𝔸²` (`planeDeriv`). They keep the stalk at each point of `𝔸²` (`planeDeriv_mem`).
* On the chart `j`, these derivations give derivations of `k(ℙ²)` (`planeChartDeriv`). The Jacobian determinant gives a linear map from the top forms to `k(ℙ²)` that sends `g dT₀ ∧ dT₁` to `g` (`planeFormCoeff`). So on the chart `j`, the form `g dT₀ ∧ dT₁` is regular at a prime divisor exactly when `g` is regular there (`smul_planeChartForm_mem_formLattice_iff`).
* Let `T₀ = X₁ / X₀` and `T₁ = X₂ / X₀` on the chart `0`, and `S₀ = X₀ / X₂` and `S₁ = X₁ / X₂` on the chart `2`. Then `dS₀ ∧ dS₁ = S₀³ dT₀ ∧ dT₁` (`planeChartForm_two_eq`). The line `X₀ = 0` is the line `S₀ = 0`. Each prime divisor of `ℙ²` is this line or a prime divisor of the chart `0`, so these two charts are sufficient. Thus the divisor of `dT₀ ∧ dT₁` is `-3 L`, where `L` is the line `X₀ = 0` (`projectivePlaneCanonical`).
* The pair `(ℙ², 0)` with this canonical divisor, the intersection numbers of `ℙ²` and the projectivity of `ℙ²` give a `PairModel` (`projectivePlanePairModel`). It is a smooth surface (`projectivePlanePairModel_isSmoothSurface`), and `K · C = -3 deg C` for each curve `C` (`dot_projectivePlaneCanonical`).
-/

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The derivations of the affine plane -/

instance : Algebra.FormallyEtale (PlaneRing k) (FF (affinePlane k)) :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (PlaneRing k))

variable (k) in
/-- The derivation `∂ / ∂Tₗ` of the function field of the affine plane. -/
def planeDeriv (l : Fin 2) : Derivation k (FF (affinePlane k)) (FF (affinePlane k)) :=
  (pderiv l : Derivation k (PlaneRing k) (PlaneRing k)).extendOfFormallyEtale

/-- On a polynomial, the derivation `planeDeriv k l` is the partial derivative. -/
theorem planeDeriv_algebraMap (l : Fin 2) (a : PlaneRing k) :
    planeDeriv k l (algebraMap (PlaneRing k) (FF (affinePlane k)) a) =
      algebraMap (PlaneRing k) (FF (affinePlane k)) (pderiv l a) :=
  Derivation.extendOfFormallyEtale_algebraMap _ a

/-- The derivation `∂ / ∂Tₗ` keeps the stalk at each point of the affine plane. -/
theorem planeDeriv_mem (l : Fin 2) (Q : (affinePlane k).toScheme) {y : FF (affinePlane k)}
    (hy : y ∈ stalkSubring Q) : planeDeriv k l y ∈ stalkSubring Q :=
  Derivation.map_mem_range_of_isLocalization (S := (affinePlane k).toScheme.presheaf.stalk Q)
    (toPlanePrime Q).asIdeal.primeCompl _ (fun a => ⟨_, (planeDeriv_algebraMap l a).symm⟩) hy

/-! ## The derivations of the charts -/

variable (k) in
/-- The derivation `∂ / ∂Tₗ` of the chart `j`, carried to the function field of `ℙ²` by `planeChartEquiv k j`. -/
def planeChartDeriv (j : Fin 3) (l : Fin 2) :
    Derivation k (FF (projectivePlane k)) (FF (projectivePlane k)) :=
  Derivation.mk'
    { toFun := fun a => (planeChartEquiv k j).symm (planeDeriv k l (planeChartEquiv k j a))
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun c a => by
        have hc : (planeChartEquiv k j).symm (algebraMap k (FF (affinePlane k)) c) =
            algebraMap k (FF (projectivePlane k)) c := by
          rw [RingEquiv.symm_apply_eq, planeChartEquiv_algebraMap]
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, planeChartEquiv_algebraMap,
          ← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def, map_mul, hc,
          ← Algebra.smul_def] }
    fun a b => by
      change (planeChartEquiv k j).symm (planeDeriv k l (planeChartEquiv k j (a * b))) =
        a * (planeChartEquiv k j).symm (planeDeriv k l (planeChartEquiv k j b)) +
        b * (planeChartEquiv k j).symm (planeDeriv k l (planeChartEquiv k j a))
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]

theorem planeChartDeriv_apply (j : Fin 3) (l : Fin 2) (a : FF (projectivePlane k)) :
    planeChartDeriv k j l a =
      (planeChartEquiv k j).symm (planeDeriv k l (planeChartEquiv k j a)) :=
  rfl

/-- An element of `k(ℙ²)` is regular at the prime divisor `planeChartDivisor j Q` exactly when its image on the chart `j` is regular at `Q`. -/
theorem mem_stalkSubring_planeChartDivisor_iff (j : Fin 3) (Q : PrimeDivisor (affinePlane k))
    (φ : FF (projectivePlane k)) :
    φ ∈ stalkSubring (planeChartDivisor j Q).1 ↔ planeChartEquiv k j φ ∈ stalkSubring Q.1 := by
  by_cases hφ : φ = 0
  · rw [hφ, map_zero]
    exact ⟨fun _ => Subring.zero_mem _, fun _ => Subring.zero_mem _⟩
  rw [mem_stalkSubring_iff _ hφ, mem_stalkSubring_iff Q ((map_ne_zero _).mpr hφ),
    ordAt_planeChartDivisor]

/-- The derivations of the chart `j` keep the stalk at each prime divisor of the chart. -/
theorem planeChartDeriv_mem (j : Fin 3) (l : Fin 2) (Q : PrimeDivisor (affinePlane k))
    {a : FF (projectivePlane k)} (ha : a ∈ stalkSubring (planeChartDivisor j Q).1) :
    planeChartDeriv k j l a ∈ stalkSubring (planeChartDivisor j Q).1 := by
  rw [mem_stalkSubring_planeChartDivisor_iff, planeChartDeriv_apply, RingEquiv.apply_symm_apply]
  exact planeDeriv_mem l Q.1 ((mem_stalkSubring_planeChartDivisor_iff j Q a).mp ha)

variable (k) in
/-- The coordinate `Tₗ` of the chart `j`, as an element of `k(ℙ²)`. -/
def planeCoord (j : Fin 3) (l : Fin 2) : FF (projectivePlane k) :=
  (planeChartEquiv k j).symm (algebraMap (PlaneRing k) (FF (affinePlane k)) (X l))

theorem planeChartDeriv_planeCoord_self (j : Fin 3) (l : Fin 2) :
    planeChartDeriv k j l (planeCoord k j l) = 1 := by
  rw [planeChartDeriv_apply, planeCoord, RingEquiv.apply_symm_apply, planeDeriv_algebraMap,
    pderiv_X_self, map_one, map_one]

theorem planeChartDeriv_planeCoord_of_ne (j : Fin 3) {l m : Fin 2} (h : l ≠ m) :
    planeChartDeriv k j l (planeCoord k j m) = 0 := by
  rw [planeChartDeriv_apply, planeCoord, RingEquiv.apply_symm_apply, planeDeriv_algebraMap,
    pderiv_X_of_ne h.symm, map_zero, map_zero]

/-- The coordinates of the chart `j` are regular at each prime divisor of the chart. -/
theorem planeCoord_mem (j : Fin 3) (l : Fin 2) (Q : PrimeDivisor (affinePlane k)) :
    planeCoord k j l ∈ stalkSubring (planeChartDivisor j Q).1 := by
  rw [mem_stalkSubring_planeChartDivisor_iff, planeCoord, RingEquiv.apply_symm_apply]
  exact ⟨algebraMap (PlaneRing k) _ (X l), (IsScalarTower.algebraMap_apply _ _ _ _).symm⟩

/-! ## The top forms -/

/-- The indices of the top forms of `ℙ²` are the elements of `Fin 2`. -/
def planeIndex : Fin (projectivePlane k).dim ≃ Fin 2 := finCongr (projectivePlane_dim k)

variable (k) in
/-- The top form `da ∧ db` of `ℙ²`. -/
def planeWedge (a b : FF (projectivePlane k)) : TopForm (projectivePlane k) :=
  exteriorPower.ιMulti (FF (projectivePlane k)) (projectivePlane k).dim
    (fun i => KaehlerDifferential.D k (FF (projectivePlane k)) (![a, b] (planeIndex i)))

variable (k) in
/-- The top forms `ω₁ ∧ ω₂` of `ℙ²`, as an alternating map of two `1`-forms. -/
def planeWedgeMap :
    KaehlerDifferential k (FF (projectivePlane k)) [⋀^Fin 2]→ₗ[FF (projectivePlane k)]
      TopForm (projectivePlane k) :=
  (exteriorPower.ιMulti (FF (projectivePlane k)) (projectivePlane k).dim).domDomCongr planeIndex

theorem planeWedge_eq (a b : FF (projectivePlane k)) :
    planeWedge k a b = planeWedgeMap k
      ![KaehlerDifferential.D k (FF (projectivePlane k)) a,
        KaehlerDifferential.D k (FF (projectivePlane k)) b] := by
  rw [planeWedge]
  change _ = exteriorPower.ιMulti _ _ (_ ∘ planeIndex)
  congr 1
  funext i
  change KaehlerDifferential.D k _ (![a, b] (planeIndex i)) = ![_, _] (planeIndex i)
  generalize planeIndex i = m
  fin_cases m <;> rfl

variable (k) in
/-- The linear map from the top forms of `ℙ²` to `k(ℙ²)` given by the Jacobian determinant of the derivations of the chart `j`. It sends `g dT₀ ∧ dT₁` to `g`, where `T₀` and `T₁` are the coordinates of the chart `j`. -/
def planeFormCoeff (j : Fin 3) :
    TopForm (projectivePlane k) →ₗ[FF (projectivePlane k)] FF (projectivePlane k) :=
  exteriorPower.alternatingMapLinearEquiv
    ((Matrix.detRowAlternating.compLinearMap
      (LinearMap.pi fun l => (planeChartDeriv k j l).liftKaehlerDifferential)).domDomCongr
        planeIndex.symm)

theorem planeFormCoeff_ιMulti (j : Fin 3) (a : Fin (projectivePlane k).dim → FF (projectivePlane k)) :
    planeFormCoeff k j (exteriorPower.ιMulti (FF (projectivePlane k)) (projectivePlane k).dim
      (fun i => KaehlerDifferential.D k (FF (projectivePlane k)) (a i))) =
      planeChartDeriv k j 0 (a (planeIndex.symm 0)) * planeChartDeriv k j 1 (a (planeIndex.symm 1)) -
        planeChartDeriv k j 1 (a (planeIndex.symm 0)) *
          planeChartDeriv k j 0 (a (planeIndex.symm 1)) := by
  rw [planeFormCoeff, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change Matrix.det (Matrix.of fun r l => (planeChartDeriv k j l).liftKaehlerDifferential
    (KaehlerDifferential.D k _ (a (planeIndex.symm r)))) = _
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Derivation.liftKaehlerDifferential_comp_D]

variable (k) in
/-- The form `dT₀ ∧ dT₁` of the chart `j`. -/
def planeChartForm (j : Fin 3) : TopForm (projectivePlane k) :=
  planeWedge k (planeCoord k j 0) (planeCoord k j 1)

theorem planeFormCoeff_smul_planeChartForm (j : Fin 3) (g : FF (projectivePlane k)) :
    planeFormCoeff k j (g • planeChartForm k j) = g := by
  rw [map_smul, planeChartForm, planeWedge, planeFormCoeff_ιMulti, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    planeChartDeriv_planeCoord_self, planeChartDeriv_planeCoord_of_ne j (show (1 : Fin 2) ≠ 0 by decide),
    planeChartDeriv_planeCoord_of_ne j (show (0 : Fin 2) ≠ 1 by decide)]
  rw [smul_eq_mul]
  ring

theorem planeChartForm_ne_zero (j : Fin 3) : planeChartForm k j ≠ 0 := fun h => by
  have := planeFormCoeff_smul_planeChartForm (k := k) j 1
  rw [one_smul, h, map_zero] at this
  exact zero_ne_one this

/-- The regular top forms at `planeChartDivisor j Q` go to regular functions under `planeFormCoeff k j`. -/
theorem planeFormCoeff_mem (j : Fin 3) (Q : PrimeDivisor (affinePlane k))
    {ω : TopForm (projectivePlane k)} (hω : ω ∈ formLattice (stalkSubring (planeChartDivisor j Q).1)) :
    planeFormCoeff k j ω ∈ stalkSubring (planeChartDivisor j Q).1 := by
  have hle : formLattice (stalkSubring (planeChartDivisor j Q).1) ≤
      (stalkSubring (planeChartDivisor j Q).1).toAddSubgroup.comap
        (planeFormCoeff k j).toAddMonoidHom := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro ω ⟨c, hc, a, ha, rfl⟩
    change planeFormCoeff k j (c • _) ∈ stalkSubring (planeChartDivisor j Q).1
    rw [map_smul, planeFormCoeff_ιMulti, smul_eq_mul]
    have hd : ∀ l r, planeChartDeriv k j l (a (planeIndex.symm r)) ∈
        stalkSubring (planeChartDivisor j Q).1 := fun l r => planeChartDeriv_mem j l Q (ha _)
    exact Subring.mul_mem _ hc (Subring.sub_mem _ (Subring.mul_mem _ (hd 0 0) (hd 1 1))
      (Subring.mul_mem _ (hd 1 0) (hd 0 1)))
  exact hle hω

/-- On the chart `j`, the form `g dT₀ ∧ dT₁` is regular at a prime divisor exactly when `g` is regular there. -/
theorem smul_planeChartForm_mem_formLattice_iff (j : Fin 3) (Q : PrimeDivisor (affinePlane k))
    (g : FF (projectivePlane k)) :
    g • planeChartForm k j ∈ formLattice (stalkSubring (planeChartDivisor j Q).1) ↔
      g ∈ stalkSubring (planeChartDivisor j Q).1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := planeFormCoeff_mem j Q h
    rwa [planeFormCoeff_smul_planeChartForm] at this
  · refine AddSubgroup.subset_closure ⟨g, h, fun i => ![planeCoord k j 0, planeCoord k j 1] (planeIndex i),
      fun i => ?_, rfl⟩
    show ![planeCoord k j 0, planeCoord k j 1] (planeIndex i) ∈ _
    generalize planeIndex i = m
    fin_cases m
    · exact planeCoord_mem j 0 Q
    · exact planeCoord_mem j 1 Q

/-! ## The gluing of the forms -/

/-- The coordinates of the charts `0` and `2` satisfy `T₁ S₀ = 1` and `T₀ S₀ = S₁`. -/
theorem planeCoord_transition :
    planeCoord k 0 1 * planeCoord k 2 0 = 1 ∧ planeCoord k 0 0 * planeCoord k 2 0 = planeCoord k 2 1 := by
  obtain ⟨h1, h0⟩ := planeChartEquiv_transition (k := k)
  constructor
  · have h := congrArg (planeChartEquiv k 2).symm h1
    rwa [map_mul, RingEquiv.symm_apply_apply, map_one] at h
  · have h := congrArg (planeChartEquiv k 2).symm h0
    rwa [map_mul, RingEquiv.symm_apply_apply] at h

/-- With the coordinates `T₀, T₁` of the chart `0` and `S₀, S₁` of the chart `2`, `dS₀ ∧ dS₁ = S₀³ dT₀ ∧ dT₁`. -/
theorem planeChartForm_two_eq : planeChartForm k 2 = planeCoord k 2 0 ^ 3 • planeChartForm k 0 := by
  obtain ⟨h1, h0⟩ := planeCoord_transition (k := k)
  set T₀ := planeCoord k 0 0
  set T₁ := planeCoord k 0 1
  set S₀ := planeCoord k 2 0
  set S₁ := planeCoord k 2 1
  have hS : S₀ = T₁⁻¹ := eq_inv_of_mul_eq_one_right h1
  have hD0 : KaehlerDifferential.D k _ S₀ = (0 : FF (projectivePlane k)) • KaehlerDifferential.D k _ T₀ +
      (-(T₁ ^ 2)⁻¹) • KaehlerDifferential.D k _ T₁ := by
    rw [hS, Derivation.leibniz_inv, zero_smul, zero_add, inv_pow, neg_smul]
  have hD1 : KaehlerDifferential.D k _ S₁ = S₀ • KaehlerDifferential.D k _ T₀ +
      (T₀ * -(T₁ ^ 2)⁻¹) • KaehlerDifferential.D k _ T₁ := by
    rw [← h0, Derivation.leibniz, hD0]
    module
  rw [planeChartForm, planeChartForm, planeWedge_eq, planeWedge_eq, hD0, hD1,
    AlternatingMap.map_vecCons_two, hS]
  congr 1
  ring

/-- The coordinate `S₀ = X₀ / X₂` of the chart `2` has order one along the line `X₀ = 0`. -/
theorem ordAt_planeCoord_two_zero : ordAt (planeCoord k 2 0) (planeLine k 0) = 1 := by
  change ordAt _ (planeChartDivisor 2 (coordDivisor k 0)) = 1
  rw [ordAt_planeChartDivisor, planeCoord, RingEquiv.apply_symm_apply,
    ← (isDivOn_algebraMap_plane (Q := coordDivisor k 0) (p := X 0) rfl).2 (coordDivisor k 0) trivial,
    Finsupp.single_eq_same]

theorem planeCoord_two_zero_ne_zero : planeCoord k 2 0 ≠ 0 := fun h => by
  have := (planeCoord_transition (k := k)).1
  rw [h, mul_zero] at this
  exact zero_ne_one this

/-! ## The canonical divisor -/

/-- The form `g dT₀ ∧ dT₁` is regular along the line `X₀ = 0` exactly when `g` vanishes to order at least three there. -/
theorem smul_planeChartForm_zero_mem_formLattice_planeLine_iff {g : FF (projectivePlane k)}
    (hg : g ≠ 0) :
    g • planeChartForm k 0 ∈ formLattice (stalkSubring (planeLine k 0).1) ↔
      3 ≤ ordAt g (planeLine k 0) := by
  have hS := planeCoord_two_zero_ne_zero (k := k)
  have hS3 : planeCoord k 2 0 ^ (-3 : ℤ) ≠ 0 := zpow_ne_zero _ hS
  have hω : planeChartForm k 0 = planeCoord k 2 0 ^ (-3 : ℤ) • planeChartForm k 2 := by
    rw [planeChartForm_two_eq, smul_smul, zpow_neg, zpow_ofNat, inv_mul_cancel₀ (pow_ne_zero 3 hS),
      one_smul]
  rw [hω, smul_smul]
  change _ ∈ formLattice (stalkSubring (planeChartDivisor 2 (coordDivisor k 0)).1) ↔ _
  rw [smul_planeChartForm_mem_formLattice_iff, mem_stalkSubring_iff _ (mul_ne_zero hg hS3)]
  change 0 ≤ ordAt _ (planeLine k 0) ↔ _
  rw [ordAt_mul hg hS3, ordAt_zpow hS, ordAt_planeCoord_two_zero]
  omega

variable (k) in
/-- The canonical divisor `-3 L` of `ℙ²`, as the divisor of the form `dT₀ ∧ dT₁` of the chart `0`. Here `L` is the line `X₀ = 0`. -/
def projectivePlaneCanonical : CanonicalDivisor (projectivePlane k) :=
  ⟨Finsupp.single (planeLine k 0) (-3), planeChartForm k 0, ⟨planeChartForm_ne_zero 0, fun P g hg => by
    rcases eq_planeLine_zero_or_exists P with rfl | ⟨Q, rfl⟩
    · rw [smul_planeChartForm_zero_mem_formLattice_planeLine_iff hg, Finsupp.single_eq_same]
      omega
    · rw [smul_planeChartForm_mem_formLattice_iff, mem_stalkSubring_iff _ hg,
        Finsupp.single_eq_of_ne' (planeLine_zero_ne Q), neg_zero]⟩⟩

/-- The canonical divisor of `ℙ²` is `-3 L`, where `L` is the line `X₀ = 0`. -/
theorem projectivePlaneCanonical_K :
    (projectivePlaneCanonical k).K = Finsupp.single (planeLine k 0) (-3) :=
  rfl

/-- The canonical divisor of `ℙ²` is the divisor of `dT₀ ∧ dT₁`, where `T₀ = X₁ / X₀` and `T₁ = X₂ / X₀`. -/
theorem projectivePlaneCanonical_ω :
    (projectivePlaneCanonical k).ω = planeWedge k (planeFun (X 0)) (planeFun (X 1)) :=
  rfl

/-! ## A model of `PairModel` -/

variable (k) in
/-- The pair `(ℙ², 0)` with the canonical divisor `-3 L`. Each divisor of `ℙ²` is Cartier, so `K` is `ℝ`-Cartier. -/
def projectivePlanePair : Pair (projectivePlane k) where
  K := projectivePlaneCanonical k
  Δ := 0
  nonneg := le_refl 0
  rCartier := by
    rw [add_zero]
    exact Submodule.subset_span ⟨_, isCartier_projectivePlane _, rfl⟩

variable (k) in
/-- Let `k` have characteristic zero. The projective plane with the pair `(ℙ², 0)` and its intersection numbers is a `PairModel`. -/
def projectivePlanePairModel [CharZero k] : PairModel k where
  X := projectivePlane k
  P := projectivePlanePair k
  I := planeIntersectionData k
  projective := isProjective_projectivePlane

/-- The model `(ℙ², 0)` is a smooth surface. -/
theorem projectivePlanePairModel_isSmoothSurface [CharZero k] :
    (projectivePlanePairModel k).IsSmoothSurface :=
  ⟨isSmooth_projectivePlane k, projectivePlane_dim k, rfl⟩

/-- For the pair `(ℙ², 0)`, `K + Δ = -3 L`, where `L` is the line `X₀ = 0`. -/
theorem projectivePlanePair_KΔ :
    (projectivePlanePair k).KΔ = Divisor.toReal (Finsupp.single (planeLine k 0) (-3 : ℤ)) :=
  add_zero _

/-- The degree of the canonical divisor of `ℙ²` is `-3`. -/
theorem planeDegreeReal_projectivePlanePair_KΔ :
    planeDegreeReal k (projectivePlanePair k).KΔ = -3 := by
  rw [projectivePlanePair_KΔ, planeDegreeReal_toReal, planeDegree_single, primeDegree_planeLine_zero]
  norm_num

/-- Let `k` have characteristic zero. On `ℙ²`, `K · C = -3 deg C` for each curve `C`. -/
theorem dot_projectivePlaneCanonical [CharZero k] (C : Curve (projectivePlane k)) :
    (planeIntersectionData k).dot (projectivePlanePair k).KΔ C = -3 * planeCurveDegree C := by
  rw [planeIntersectionData_dot, planeDegreeReal_projectivePlanePair_KΔ]

/-- Let `k` have characteristic zero. On `ℙ²`, `K · L = -3` for the line `L` given by `X₁ = 0`. -/
theorem dot_projectivePlaneCanonical_lineCurve [CharZero k] :
    (planeIntersectionData k).dot (projectivePlanePair k).KΔ (lineCurve k) = -3 := by
  rw [dot_projectivePlaneCanonical, planeCurveDegree_lineCurve]
  norm_num

end MinimalModel
