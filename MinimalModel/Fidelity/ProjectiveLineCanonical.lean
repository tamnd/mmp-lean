/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectiveLineDivisors

/-!
# The canonical divisor of the projective line

This file gives the canonical divisor of the projective line `ℙ¹` over a field `k`, and a model of the structure `PairModel` on `ℙ¹`.

* The derivation `d/dt` of the chart `i` is a derivation of `k(ℙ¹)` (`chartDeriv`). It keeps the stalk at each prime divisor of the chart (`chartDeriv_mem`).
* On the chart `i`, the form `g dtᵢ` is regular at a prime divisor exactly when `g` is regular there (`smul_chartForm_mem_formLattice_iff`).
* With `t = X₁ / X₀`, the two charts glue by `dt = -t² d(1 / t)` (`chartForm_zero_eq`). Thus the divisor of `dt` is `-2 [∞]` (`projectiveLineCanonical`).
* The pair `(ℙ¹, 0)` with this canonical divisor, the intersection numbers of `ℙ¹` and the projectivity of `ℙ¹` give a `PairModel` (`projectiveLinePairModel`). So the structure `PairModel` has a model.
-/

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The derivation of a chart -/

variable (k) in
/-- The derivation `d/dt` of the chart `i`, carried to the function field of `ℙ¹` by `chartEquiv k i`. -/
def chartDeriv (i : Fin 2) : Derivation k (FF (projectiveLine k)) (FF (projectiveLine k)) :=
  Derivation.mk'
    { toFun := fun a => (chartEquiv k i).symm
        (derivL k (KaehlerDifferential.D k (FF (affineLine k)) (chartEquiv k i a)))
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun c a => by
        have hc : (chartEquiv k i).symm (algebraMap k (FF (affineLine k)) c) =
            algebraMap k (FF (projectiveLine k)) c := by
          rw [RingEquiv.symm_apply_eq, chartEquiv_algebraMap]
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, chartEquiv_algebraMap, ← Algebra.smul_def,
          Derivation.map_smul, LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul, hc,
          ← Algebra.smul_def] }
    fun a b => by
      change (chartEquiv k i).symm (derivL k (KaehlerDifferential.D k _ (chartEquiv k i (a * b)))) =
        a * (chartEquiv k i).symm (derivL k (KaehlerDifferential.D k _ (chartEquiv k i b))) +
        b * (chartEquiv k i).symm (derivL k (KaehlerDifferential.D k _ (chartEquiv k i a)))
      rw [map_mul, Derivation.leibniz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        map_add, map_mul, map_mul, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]

theorem chartDeriv_apply (i : Fin 2) (a : FF (projectiveLine k)) :
    chartDeriv k i a = (chartEquiv k i).symm
      (derivL k (KaehlerDifferential.D k (FF (affineLine k)) (chartEquiv k i a))) :=
  rfl

/-- An element of `k(ℙ¹)` is regular at the prime divisor `chartDivisor i Q` exactly when its image on the chart `i` is regular at `Q`. -/
theorem mem_stalkSubring_chartDivisor_iff (i : Fin 2) (Q : PrimeDivisor (affineLine k))
    (φ : FF (projectiveLine k)) :
    φ ∈ stalkSubring (chartDivisor i Q).1 ↔ chartEquiv k i φ ∈ stalkSubring Q.1 := by
  by_cases hφ : φ = 0
  · rw [hφ, map_zero]
    exact ⟨fun _ => Subring.zero_mem _, fun _ => Subring.zero_mem _⟩
  rw [mem_stalkSubring_iff _ hφ, mem_stalkSubring_iff Q ((map_ne_zero _).mpr hφ),
    ordAt_chartDivisor]

/-- The derivation of the chart `i` keeps the stalk at each prime divisor of the chart. -/
theorem chartDeriv_mem (i : Fin 2) (Q : PrimeDivisor (affineLine k)) {a : FF (projectiveLine k)}
    (ha : a ∈ stalkSubring (chartDivisor i Q).1) :
    chartDeriv k i a ∈ stalkSubring (chartDivisor i Q).1 := by
  rw [mem_stalkSubring_chartDivisor_iff, chartDeriv_apply, RingEquiv.apply_symm_apply]
  exact derivL_D_mem ((mem_stalkSubring_chartDivisor_iff i Q a).mp ha)

/-! ## The forms of the charts -/

instance : Subsingleton (Fin (projectiveLine k).dim) := by
  rw [projectiveLine_dim]
  infer_instance

/-- The index of the only coordinate of a top form on `ℙ¹`. -/
def indexP1 : Fin (projectiveLine k).dim := ⟨0, by rw [projectiveLine_dim]; exact Nat.one_pos⟩

variable (k) in
/-- The coordinate `t` of the chart `i`, as an element of `k(ℙ¹)`. -/
def chartCoord (i : Fin 2) : FF (projectiveLine k) := (chartEquiv k i).symm (coord k)

variable (k) in
/-- The linear map from the top forms of `ℙ¹` to `k(ℙ¹)` that sends `g dtᵢ` to `g`, where `tᵢ` is the coordinate of the chart `i`. -/
def chartFormCoeff (i : Fin 2) :
    TopForm (projectiveLine k) →ₗ[FF (projectiveLine k)] FF (projectiveLine k) :=
  exteriorPower.alternatingMapLinearEquiv
    (AlternatingMap.ofSubsingleton (FF (projectiveLine k)) _ _ indexP1
      (chartDeriv k i).liftKaehlerDifferential)

variable (k) in
/-- The form `dtᵢ` of the chart `i`. -/
def chartForm (i : Fin 2) : TopForm (projectiveLine k) :=
  exteriorPower.ιMulti (FF (projectiveLine k)) (projectiveLine k).dim
    (fun _ => KaehlerDifferential.D k (FF (projectiveLine k)) (chartCoord k i))

theorem chartFormCoeff_ιMulti (i : Fin 2) (a : Fin (projectiveLine k).dim → FF (projectiveLine k)) :
    chartFormCoeff k i (exteriorPower.ιMulti (FF (projectiveLine k)) (projectiveLine k).dim
      (fun j => KaehlerDifferential.D k (FF (projectiveLine k)) (a j))) =
      chartDeriv k i (a indexP1) := by
  rw [chartFormCoeff, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  exact Derivation.liftKaehlerDifferential_comp_D _ _

theorem chartDeriv_chartCoord (i : Fin 2) : chartDeriv k i (chartCoord k i) = 1 := by
  rw [chartDeriv_apply, chartCoord, RingEquiv.apply_symm_apply, derivL_D_coord, map_one]

theorem chartFormCoeff_smul_chartForm (i : Fin 2) (g : FF (projectiveLine k)) :
    chartFormCoeff k i (g • chartForm k i) = g := by
  rw [map_smul, chartForm, chartFormCoeff_ιMulti, chartDeriv_chartCoord, smul_eq_mul, mul_one]

theorem chartForm_ne_zero (i : Fin 2) : chartForm k i ≠ 0 := fun h => by
  have := chartFormCoeff_smul_chartForm (k := k) i 1
  rw [one_smul, h, map_zero] at this
  exact zero_ne_one this

theorem chartCoord_mem (i : Fin 2) (Q : PrimeDivisor (affineLine k)) :
    chartCoord k i ∈ stalkSubring (chartDivisor i Q).1 := by
  rw [mem_stalkSubring_chartDivisor_iff, chartCoord, RingEquiv.apply_symm_apply]
  exact coord_mem_stalkSubring Q.1

/-- The regular top forms at `chartDivisor i Q` go to regular functions under `chartFormCoeff k i`. -/
theorem chartFormCoeff_mem (i : Fin 2) (Q : PrimeDivisor (affineLine k)) {ω : TopForm (projectiveLine k)}
    (hω : ω ∈ formLattice (stalkSubring (chartDivisor i Q).1)) :
    chartFormCoeff k i ω ∈ stalkSubring (chartDivisor i Q).1 := by
  have hle : formLattice (stalkSubring (chartDivisor i Q).1) ≤
      (stalkSubring (chartDivisor i Q).1).toAddSubgroup.comap
        (chartFormCoeff k i).toAddMonoidHom := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro ω ⟨c, hc, a, ha, rfl⟩
    change chartFormCoeff k i (c • _) ∈ stalkSubring (chartDivisor i Q).1
    rw [map_smul, chartFormCoeff_ιMulti, smul_eq_mul]
    exact Subring.mul_mem _ hc (chartDeriv_mem i Q (ha indexP1))
  exact hle hω

/-- On the chart `i`, the form `g dtᵢ` is regular at a prime divisor exactly when `g` is regular there. -/
theorem smul_chartForm_mem_formLattice_iff (i : Fin 2) (Q : PrimeDivisor (affineLine k))
    (g : FF (projectiveLine k)) :
    g • chartForm k i ∈ formLattice (stalkSubring (chartDivisor i Q).1) ↔
      g ∈ stalkSubring (chartDivisor i Q).1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := chartFormCoeff_mem i Q h
    rwa [chartFormCoeff_smul_chartForm] at this
  · exact AddSubgroup.subset_closure
      ⟨g, h, fun _ => chartCoord k i, fun _ => chartCoord_mem i Q, rfl⟩

/-! ## The gluing of the forms -/

theorem chartCoord_zero : chartCoord k 0 = P1coord k := by
  rw [chartCoord, RingEquiv.symm_apply_eq, chartEquiv_zero, functionFieldEquiv_P1coord]

theorem P1coord_mul_chartCoord_one : P1coord k * chartCoord k 1 = 1 := by
  have h := congrArg (chartEquiv k 1).symm (chartEquiv_one_P1coord_mul_coord (k := k))
  rwa [map_mul, RingEquiv.symm_apply_apply, map_one] at h

/-- A top form of `ℙ¹` is multilinear in its only coordinate. -/
theorem ιMulti_smul (c : FF (projectiveLine k))
    (v : KaehlerDifferential k (FF (projectiveLine k))) :
    exteriorPower.ιMulti (FF (projectiveLine k)) (projectiveLine k).dim (fun _ => c • v) =
      c • exteriorPower.ιMulti (FF (projectiveLine k)) (projectiveLine k).dim (fun _ => v) := by
  classical
  have h1 : (fun _ : Fin (projectiveLine k).dim => c • v) =
      Function.update (fun _ => v) indexP1 (c • v) :=
    funext fun j => by rw [Subsingleton.elim j indexP1, Function.update_self]
  rw [h1, AlternatingMap.map_update_smul, Function.update_eq_self]

/-- With `t = X₁ / X₀` and `u = 1 / t` the coordinate of the chart `1`, `dt = -t² du`. -/
theorem chartForm_zero_eq : chartForm k 0 = (-(P1coord k ^ 2)) • chartForm k 1 := by
  have ht : P1coord k = (chartCoord k 1)⁻¹ := eq_inv_of_mul_eq_one_left P1coord_mul_chartCoord_one
  rw [chartForm, chartForm, chartCoord_zero, ← ιMulti_smul]
  congr 1
  funext _
  rw [ht, Derivation.leibniz_inv, neg_smul]

/-! ## The canonical divisor -/

/-- The form `g dt` is regular at `∞` exactly when `g` vanishes to order at least two there. -/
theorem smul_chartForm_zero_mem_formLattice_infinity_iff {g : FF (projectiveLine k)} (hg : g ≠ 0) :
    g • chartForm k 0 ∈ formLattice (stalkSubring (infinity k).1) ↔ 2 ≤ ordAt g (infinity k) := by
  have ht : P1coord k ≠ 0 := fun h => by
    have := P1coord_mul_chartCoord_one (k := k)
    rw [h, zero_mul] at this
    exact zero_ne_one this
  have hgt : g * P1coord k ^ 2 ≠ 0 := mul_ne_zero hg (pow_ne_zero 2 ht)
  rw [chartForm_zero_eq, smul_smul, infinity, smul_chartForm_mem_formLattice_iff, mul_neg,
    neg_mem_iff, ← infinity, mem_stalkSubring_iff _ hgt, ordAt_mul hg (pow_ne_zero 2 ht), sq,
    ordAt_mul ht ht, ordAt_P1coord_infinity]
  omega

variable (k) in
/-- The canonical divisor `-2 [∞]` of `ℙ¹`, as the divisor of the form `dt`, where `t = X₁ / X₀`. -/
def projectiveLineCanonical : CanonicalDivisor (projectiveLine k) :=
  ⟨Finsupp.single (infinity k) (-2), chartForm k 0, ⟨chartForm_ne_zero 0, fun P g hg => by
    rcases eq_infinity_or_mem_range_chart_zero P with rfl | ⟨Q, rfl⟩
    · rw [smul_chartForm_zero_mem_formLattice_infinity_iff hg, Finsupp.single_eq_same]
      omega
    · rw [smul_chartForm_mem_formLattice_iff, mem_stalkSubring_iff _ hg,
        Finsupp.single_eq_of_ne' (infinity_ne_chartDivisor_zero Q), neg_zero]⟩⟩

/-- The canonical divisor of `ℙ¹` is `-2 [∞]`. -/
theorem projectiveLineCanonical_K :
    (projectiveLineCanonical k).K = Finsupp.single (infinity k) (-2) :=
  rfl

/-- The canonical divisor of `ℙ¹` is the divisor of `dt`, where `t = X₁ / X₀`. -/
theorem projectiveLineCanonical_ω :
    (projectiveLineCanonical k).ω =
      exteriorPower.ιMulti (FF (projectiveLine k)) (projectiveLine k).dim
        (fun _ => KaehlerDifferential.D k (FF (projectiveLine k)) (P1coord k)) := by
  rw [← chartCoord_zero]
  rfl

/-! ## A model of `PairModel` -/

variable (k) in
/-- The pair `(ℙ¹, 0)` with the canonical divisor `-2 [∞]`. Each divisor of `ℙ¹` is Cartier, so `K` is `ℝ`-Cartier. -/
def projectiveLinePair : Pair (projectiveLine k) where
  K := projectiveLineCanonical k
  Δ := 0
  nonneg := le_refl 0
  rCartier := by
    rw [add_zero]
    exact Submodule.subset_span ⟨_, isCartier_projectiveLine _, rfl⟩

variable (k) in
/-- The projective line with the pair `(ℙ¹, 0)` and its intersection numbers is a `PairModel`. -/
def projectiveLinePairModel : PairModel k where
  X := projectiveLine k
  P := projectiveLinePair k
  I := intersectionDataProjectiveLine k
  projective := isProjective_projectiveLine

end MinimalModel
