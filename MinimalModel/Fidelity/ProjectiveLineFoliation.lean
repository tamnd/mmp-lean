/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.KaehlerBot
import MinimalModel.Fidelity.ProjectiveLinePrincipal
import MinimalModel.Fidelity.ProjectiveLineF2
import MinimalModel.Statements.OtherSettings

/-!
# Fidelity: the foliation `T_X` on the projective line

Check F2 of spec 06.3 asks for an instance of the hypotheses of each statement. The earlier instance of S60 is on the point `Spec k` with the foliation by points, where `K_ℱ + B` is pseudo-effective. This file gives an instance of all the hypotheses of S60 with the foliation `T_X` on `ℙ¹` over an algebraically closed field.

* Over an algebraically closed field `k`, the field `k` is a foliation of each normal variety `X`: the foliation `T_X` (`AlgIntFoliation.tangent`). Its module of forms is `Ω_{k(X)/k}`.
* On a variety of dimension one, the foliated log discrepancy of a divisorial valuation is `1 - B Q` for a prime divisor `Q`. So a foliated triple with the coefficients of `B` at most one is lc (`isFoliatedLc_of_dim_eq_one`).
* On `ℙ¹`, the foliation `T_X` has rank one, and its canonical divisor is the divisor `-2 [∞]` of `dt`, where `t = X₁ / X₀` (`tangentCanonicalP1`).
* The foliated triple `(ℙ¹, T_X, 0)` is lc, the pair `(ℙ¹, 0)` is klt, and `K_ℱ = -2 [∞]` has degree `-2`, so it is not pseudo-effective (`tangentFoliatedModelP1_hypotheses`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The foliated log discrepancy on a curve -/

section Curve

variable {X : NormalVariety k}

/-- The order along `v` of the form of a divisor `D` of a foliation is the coefficient of `D` at a prime divisor `Q` that is a centre of `v`. -/
theorem IsCentre.foliationFormOrd_eq {v : Valuation (FF X) VZ}
    (hπ : ∃ π, v π = WithZero.exp (-1 : ℤ)) {Q : PrimeDivisor X} (hQ : IsCentre v Q.1)
    {F : AlgIntFoliation X} {D : Divisor ℤ X} {ω : F.Form} (hD : F.IsDivOfForm D ω) {m : ℤ}
    (hm : F.FormOrd v ω m) : m = D Q := by
  obtain ⟨π, hπ'⟩ := hπ
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ'
    exact WithZero.exp_ne_zero hπ'.symm
  have key : ∀ n : ℤ, (-D Q ≤ n ↔ -n ≤ m) := by
    intro n
    have hg : π ^ n ≠ 0 := zpow_ne_zero n hπ0
    have hord : ordAt (π ^ n) Q = n := by
      have h1 := hQ.valuation_eq_exp ⟨π, hπ'⟩ hg
      rw [map_zpow₀, hπ', ← WithZero.exp_zsmul, WithZero.exp_inj, smul_eq_mul, mul_neg_one,
        neg_inj] at h1
      exact h1.symm
    have h2 := hm (π ^ n) hg
    rw [hQ.integer_eq ⟨π, hπ'⟩, hD.2 Q _ hg, hQ.valuation_eq_exp ⟨π, hπ'⟩ hg, hord,
      WithZero.exp_le_exp] at h2
    exact h2
  have h1 := (key (-m)).mpr (by omega)
  have h2 := (key (-D Q)).mp le_rfl
  omega

/-- On a variety of dimension one, each foliated log discrepancy of a divisorial valuation is `1 - B Q` for a prime divisor `Q`. The centre of the valuation is a prime divisor `Q`, and the log discrepancy is `1 + K_ℱ Q - (K_ℱ Q + B Q)`. -/
theorem FoliatedLogDiscrepancyIs.exists_eq_of_dim_eq_one (hX : X.dim = 1) {P : FoliatedPair X}
    {v : Valuation (FF X) VZ} (hv : IsDivisorial v) {A : ℝ} (hA : FoliatedLogDiscrepancyIs P v A) :
    ∃ Q : PrimeDivisor X, A = 1 - P.B Q := by
  obtain ⟨x, hx, U, hxU, N, r, h, e, m, hhe, hm, hKB, rfl⟩ := hA
  let Q : PrimeDivisor X := ⟨x, hx.coheight_eq_one_of_dim_eq_one hX hv⟩
  have hπ := hv.2.1
  have he : ∀ i, e i = ordAt (h i) Q := fun i => by
    have h0 : h i ≠ 0 := by
      intro h0
      have h3 := hhe i
      rw [h0, map_zero] at h3
      exact WithZero.exp_ne_zero h3.symm
    have h3 := (hhe i).symm.trans (hx.valuation_eq_exp (Q := Q) hπ h0)
    rw [WithZero.exp_inj, neg_inj] at h3
    exact h3
  have hmK : m = P.K.K Q := hx.foliationFormOrd_eq (Q := Q) hπ P.K.isDiv hm
  refine ⟨Q, ?_⟩
  have hs : ∑ i, r i * (e i : ℝ) = P.KFB Q := by
    rw [hKB Q hxU]
    exact Finset.sum_congr rfl fun i _ => by rw [he i]
  rw [hs, hmK]
  simp only [FoliatedPair.KFB, Finsupp.add_apply, Divisor.toReal, Finsupp.mapRange_apply]
  ring

/-- On a variety of dimension one, a foliated triple whose coefficients are at most one is lc. -/
theorem isFoliatedLc_of_dim_eq_one (hX : X.dim = 1) {P : FoliatedPair X} (hB : ∀ Q, P.B Q ≤ 1) :
    IsFoliatedLc P :=
  ⟨hB, fun v hv A hA => by
    obtain ⟨Q, rfl⟩ := hA.exists_eq_of_dim_eq_one hX hv
    exact sub_nonneg.mpr (hB Q)⟩

end Curve

/-! ## The foliation `T_X` -/

namespace AlgIntFoliation

variable [IsAlgClosed k]

/-- The foliation `T_X` of a normal variety `X` over an algebraically closed field: the field of rational first integrals is `k`. It is algebraically closed in `k(X)`, because `k` is algebraically closed. -/
def tangent (X : NormalVariety k) : AlgIntFoliation X :=
  ⟨⊥, fun _ hx => IntermediateField.mem_bot_of_isAlgebraic_bot hx⟩

/-- The rank of `T_X` is the dimension of `Ω_{k(X)/k}`. -/
theorem tangent_rank (X : NormalVariety k) :
    (tangent X).rank = Module.finrank (FF X) (KaehlerDifferential k (FF X)) :=
  KaehlerDifferential.finrank_bot k (FF X)

end AlgIntFoliation

/-! ## The rank of `T_X` on the projective line -/

section ProjectiveLine

open Polynomial

instance : Algebra.FormallyEtale k[X] (FF (projectiveLine k)) :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors k[X])

variable (k) in
/-- The isomorphism `Ω_{k(ℙ¹)/k} ≅ k(ℙ¹)` that sends `dt` to `1`, where `t = X₁ / X₀`. -/
def kaehlerEquivP1 : KaehlerDifferential k (FF (projectiveLine k)) ≃ₗ[FF (projectiveLine k)]
    FF (projectiveLine k) :=
  (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k k[X] (FF (projectiveLine k))).symm ≪≫ₗ
    (KaehlerDifferential.polynomialEquiv k).baseChange k[X] (FF (projectiveLine k)) _ _ ≪≫ₗ
    TensorProduct.AlgebraTensorModule.rid k[X] (FF (projectiveLine k)) (FF (projectiveLine k))

/-- The module `Ω_{k(ℙ¹)/k}` has dimension one. -/
theorem finrank_kaehler_projectiveLine :
    Module.finrank (FF (projectiveLine k)) (KaehlerDifferential k (FF (projectiveLine k))) = 1 :=
  (kaehlerEquivP1 k).finrank_eq.trans (Module.finrank_self _)

variable [IsAlgClosed k]

variable (k) in
/-- The foliation `T_X` of `ℙ¹`. -/
abbrev tangentP1 : AlgIntFoliation (projectiveLine k) := AlgIntFoliation.tangent (projectiveLine k)

/-- The foliation `T_X` of `ℙ¹` has rank one. -/
theorem tangentP1_rank : (tangentP1 k).rank = 1 := by
  rw [AlgIntFoliation.tangent_rank, finrank_kaehler_projectiveLine]

instance : Subsingleton (Fin (tangentP1 k).rank) := by
  rw [tangentP1_rank]
  infer_instance

/-- The index of the only coordinate of a form of `T_X` on `ℙ¹`. -/
def indexT : Fin (tangentP1 k).rank := ⟨0, by rw [tangentP1_rank]; exact Nat.one_pos⟩

/-! ## The canonical divisor of `T_X` on the projective line -/

variable (k) in
/-- The linear map from the forms of `T_X` on `ℙ¹` to `k(ℙ¹)` that sends `g dtᵢ` to `g`, where `tᵢ` is the coordinate of the chart `i`. -/
def chartFormCoeffT (i : Fin 2) : (tangentP1 k).Form →ₗ[FF (projectiveLine k)] FF (projectiveLine k) :=
  exteriorPower.alternatingMapLinearEquiv
    (AlternatingMap.ofSubsingleton (FF (projectiveLine k)) _ _ indexT
      ((chartDeriv k i).liftKaehlerDifferential ∘ₗ
        (KaehlerDifferential.botEquiv k (FF (projectiveLine k))).symm.toLinearMap))

variable (k) in
/-- The form `dtᵢ` of `T_X` on the chart `i`. -/
def chartFormT (i : Fin 2) : (tangentP1 k).Form :=
  exteriorPower.ιMulti (FF (projectiveLine k)) (tangentP1 k).rank
    (fun _ => KaehlerDifferential.D (tangentP1 k).L (FF (projectiveLine k)) (chartCoord k i))

theorem chartFormCoeffT_ιMulti (i : Fin 2) (a : Fin (tangentP1 k).rank → FF (projectiveLine k)) :
    chartFormCoeffT k i (exteriorPower.ιMulti (FF (projectiveLine k)) (tangentP1 k).rank
      (fun j => KaehlerDifferential.D (tangentP1 k).L (FF (projectiveLine k)) (a j))) =
      chartDeriv k i (a indexT) := by
  rw [chartFormCoeffT, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change (chartDeriv k i).liftKaehlerDifferential
    ((KaehlerDifferential.botEquiv k (FF (projectiveLine k))).symm
      (KaehlerDifferential.D (⊥ : IntermediateField k (FF (projectiveLine k))) _ (a indexT))) = _
  rw [KaehlerDifferential.botEquiv_symm_D]
  exact Derivation.liftKaehlerDifferential_comp_D _ _

theorem chartFormCoeffT_smul_chartFormT (i : Fin 2) (g : FF (projectiveLine k)) :
    chartFormCoeffT k i (g • chartFormT k i) = g := by
  rw [map_smul, chartFormT, chartFormCoeffT_ιMulti, chartDeriv_chartCoord, smul_eq_mul, mul_one]

theorem chartFormT_ne_zero (i : Fin 2) : chartFormT k i ≠ 0 := fun h => by
  have := chartFormCoeffT_smul_chartFormT (k := k) i 1
  rw [one_smul, h, map_zero] at this
  exact zero_ne_one this

/-- The regular forms of `T_X` at `chartDivisor i Q` go to regular functions under `chartFormCoeffT k i`. -/
theorem chartFormCoeffT_mem (i : Fin 2) (Q : PrimeDivisor (affineLine k)) {ω : (tangentP1 k).Form}
    (hω : ω ∈ (tangentP1 k).formLattice (stalkSubring (chartDivisor i Q).1)) :
    chartFormCoeffT k i ω ∈ stalkSubring (chartDivisor i Q).1 := by
  have hle : (tangentP1 k).formLattice (stalkSubring (chartDivisor i Q).1) ≤
      (stalkSubring (chartDivisor i Q).1).toAddSubgroup.comap
        (chartFormCoeffT k i).toAddMonoidHom := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro ω ⟨c, hc, a, ha, rfl⟩
    change chartFormCoeffT k i (c • _) ∈ stalkSubring (chartDivisor i Q).1
    rw [map_smul, chartFormCoeffT_ιMulti, smul_eq_mul]
    exact Subring.mul_mem _ hc (chartDeriv_mem i Q (ha indexT))
  exact hle hω

/-- On the chart `i`, the form `g dtᵢ` of `T_X` is regular at a prime divisor exactly when `g` is regular there. -/
theorem smul_chartFormT_mem_formLattice_iff (i : Fin 2) (Q : PrimeDivisor (affineLine k))
    (g : FF (projectiveLine k)) :
    g • chartFormT k i ∈ (tangentP1 k).formLattice (stalkSubring (chartDivisor i Q).1) ↔
      g ∈ stalkSubring (chartDivisor i Q).1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := chartFormCoeffT_mem i Q h
    rwa [chartFormCoeffT_smul_chartFormT] at this
  · exact AddSubgroup.subset_closure
      ⟨g, h, fun _ => chartCoord k i, fun _ => chartCoord_mem i Q, rfl⟩

/-- A form of `T_X` on `ℙ¹` is multilinear in its only coordinate. -/
theorem ιMulti_smulT (c : FF (projectiveLine k))
    (v : KaehlerDifferential (tangentP1 k).L (FF (projectiveLine k))) :
    exteriorPower.ιMulti (FF (projectiveLine k)) (tangentP1 k).rank (fun _ => c • v) =
      c • exteriorPower.ιMulti (FF (projectiveLine k)) (tangentP1 k).rank (fun _ => v) := by
  classical
  have h1 : (fun _ : Fin (tangentP1 k).rank => c • v) =
      Function.update (fun _ => v) indexT (c • v) :=
    funext fun j => by rw [Subsingleton.elim j indexT, Function.update_self]
  rw [h1, AlternatingMap.map_update_smul, Function.update_eq_self]

/-- With `t = X₁ / X₀` and `u = 1 / t`, the forms of `T_X` satisfy `dt = -t² du`. -/
theorem chartFormT_zero_eq : chartFormT k 0 = (-(P1coord k ^ 2)) • chartFormT k 1 := by
  have ht : P1coord k = (chartCoord k 1)⁻¹ := eq_inv_of_mul_eq_one_left P1coord_mul_chartCoord_one
  rw [chartFormT, chartFormT, chartCoord_zero, ← ιMulti_smulT]
  congr 1
  funext _
  rw [ht, Derivation.leibniz_inv, neg_smul]

/-- The form `g dt` of `T_X` is regular at `∞` exactly when `g` vanishes to order at least two there. -/
theorem smul_chartFormT_zero_mem_formLattice_infinity_iff {g : FF (projectiveLine k)} (hg : g ≠ 0) :
    g • chartFormT k 0 ∈ (tangentP1 k).formLattice (stalkSubring (infinity k).1) ↔
      2 ≤ ordAt g (infinity k) := by
  have ht : P1coord k ≠ 0 := left_ne_zero_of_mul_eq_one P1coord_mul_chartCoord_one
  have hgt : g * P1coord k ^ 2 ≠ 0 := mul_ne_zero hg (pow_ne_zero 2 ht)
  rw [chartFormT_zero_eq, smul_smul, infinity, smul_chartFormT_mem_formLattice_iff, mul_neg,
    neg_mem_iff, ← infinity, mem_stalkSubring_iff _ hgt, ordAt_mul hg (pow_ne_zero 2 ht), sq,
    ordAt_mul ht ht, ordAt_P1coord_infinity]
  omega

variable (k) in
/-- The canonical divisor `-2 [∞]` of the foliation `T_X` of `ℙ¹`, as the divisor of the form `dt`, where `t = X₁ / X₀`. -/
def tangentCanonicalP1 : FoliationCanonicalDivisor (tangentP1 k) :=
  ⟨Finsupp.single (infinity k) (-2), chartFormT k 0, ⟨chartFormT_ne_zero 0, fun P g hg => by
    rcases eq_infinity_or_mem_range_chart_zero P with rfl | ⟨Q, rfl⟩
    · rw [smul_chartFormT_zero_mem_formLattice_infinity_iff hg, Finsupp.single_eq_same]
      omega
    · rw [smul_chartFormT_mem_formLattice_iff, mem_stalkSubring_iff _ hg,
        Finsupp.single_eq_of_ne' (infinity_ne_chartDivisor_zero Q), neg_zero]⟩⟩

/-- The canonical divisor of `T_X` on `ℙ¹` is `-2 [∞]`, the canonical divisor of `ℙ¹`. -/
theorem tangentCanonicalP1_K : (tangentCanonicalP1 k).K = (projectiveLineCanonical k).K :=
  rfl

end ProjectiveLine

/-! ## F2 for S60 -/

section Model

variable [IsAlgClosed k]

variable (k) in
/-- The foliated triple `(ℙ¹, T_X, 0)`. Each divisor of `ℙ¹` is Cartier, so `K_ℱ` is `ℝ`-Cartier. -/
def tangentFoliatedPairP1 : FoliatedPair (projectiveLine k) where
  F := tangentP1 k
  K := tangentCanonicalP1 k
  B := 0
  nonneg := le_rfl
  rCartier := isRCartier_projectiveLine _

variable (k) in
/-- The model `(ℙ¹, T_X, 0)` with the intersection numbers of `ℙ¹`. -/
def tangentFoliatedModelP1 : FoliatedModel k where
  X := projectiveLine k
  P := tangentFoliatedPairP1 k
  I := intersectionDataProjectiveLine k
  projective := isProjective_projectiveLine

/-- The foliated triple `(ℙ¹, T_X, 0)` is lc. -/
theorem tangentFoliatedPairP1_isFoliatedLc : IsFoliatedLc (tangentFoliatedPairP1 k) :=
  isFoliatedLc_of_dim_eq_one (projectiveLine_dim k) fun _ => zero_le_one

/-- The divisor `K_ℱ + B = -2 [∞]` of `(ℙ¹, T_X, 0)` has degree `-2`. -/
theorem curveDegree_tangentFoliatedPairP1_KFB :
    curveDegree (hη := height_genericPoint_projectiveLine) (tangentFoliatedPairP1 k).KFB = -2 := by
  change curveDegree (hη := height_genericPoint_projectiveLine)
    (Divisor.toReal (Finsupp.single (infinity k) (-2 : ℤ)) + 0) = -2
  rw [add_zero, curveDegree_toReal, curveDegree_single_projectiveLine]
  norm_num

/-- The divisor `K_ℱ + B` of `(ℙ¹, T_X, 0)` is not pseudo-effective. -/
theorem tangentFoliatedPairP1_not_isPseudoEffective :
    ¬ IsPseudoEffective (tangentFoliatedPairP1 k).KFB :=
  not_isPseudoEffective_of_curveDegree_neg (by rw [curveDegree_tangentFoliatedPairP1_KFB]; norm_num)

/-- F2 for the hypotheses of S60: the model `(ℙ¹, T_X, 0)` is lc, the pair `(ℙ¹, 0)` is klt with `0 ≤ B`, and `K_ℱ + B` is not pseudo-effective. -/
theorem tangentFoliatedModelP1_hypotheses :
    IsFoliatedLc (tangentFoliatedModelP1 k).P ∧
      (∃ P₀ : Pair (tangentFoliatedModelP1 k).X, IsKlt P₀ ∧ P₀.Δ ≤ (tangentFoliatedModelP1 k).P.B) ∧
      ¬ IsPseudoEffective (tangentFoliatedModelP1 k).P.KFB :=
  ⟨tangentFoliatedPairP1_isFoliatedLc, ⟨projectiveLinePair k, projectiveLinePair_isKlt, le_rfl⟩,
    tangentFoliatedPairP1_not_isPseudoEffective⟩

end Model

end MinimalModel
