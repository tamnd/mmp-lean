/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.BlowUpPlaneTorus

/-!
# The blow-down `F₁ ⟶ ℙ²`

This file constructs the blow-down `π : F₁ ⟶ ℙ²` of the exceptional curve `E` of the blow-up `F₁` of `ℙ²` at a point (`MinimalModel.blowDown`). It is the first part of the check F4 of S22: a step of a program needs a contraction, and `π` is the contraction of the step from `(F₁, ½ E)` to `(ℙ², 0)`.

In the Cox coordinates `(a, b, c, e)` of `F₁`, the map is `(a, b, c, e) ↦ (a : b e : c e)`. It has a base point on `E`, so no graded map of the Cox rings gives it, and `Proj.map` does not apply. So the file glues `π` from its four pieces on the charts of `F₁`.

* Two points of `ℙ²` with values in a ring `R`, given in the charts `i` and `j`, are equal when their coordinates satisfy `X_p / Xᵢ = (X_p / Xⱼ) (Xⱼ / Xᵢ)` (`MinimalModel.specMap_planeChart_eq`).
* On the chart `c` of `F₁`, the homogeneous coordinates of `π` are `c (a, b e, c e)` or `b (a, b e, c e)`, three monomials of the Cox ring of the same degree (`MinimalModel.blowDownCox`). Two charts give proportional coordinates (`MinimalModel.blowDownCox_cross`), so the four pieces agree on the overlaps (`MinimalModel.blowDownPiece_compat`).
* On each chart, `π` is a polynomial map `𝔸² ⟶ 𝔸²` to a chart of `ℙ²` (`MinimalModel.blowUpChart_comp_blowDown`): the identity on the charts `0` and `1`, and `(T₀, T₁) ↦ (T₀ T₁, T₀)` and `(T₀, T₁) ↦ (T₀, T₀ T₁)` on the charts `2` and `3`, which meet `E`.
* The map `π` is a morphism over `k` (`MinimalModel.blowDown_comp_P2Str`), and it is proper.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization MvPolynomial.ProjSpace
  AddMonoidAlgebra
open MvPolynomial (X C eval₂Hom eval₂Hom_C eval₂Hom_X')

noncomputable section

namespace MinimalModel

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ## Morphisms to `ℙ²` from two charts -/

section PlaneCharts

variable {k : Type u} [Field k]

/-- The ratio `X_p / Xᵢ` in the ring `A_(Xᵢ)` of the chart `i` of `ℙ²`. -/
def planeRatio (i p : Fin 3) : Away (grading k 2) (X i) :=
  Away.mk (grading k 2) (X_mem_grading k 2 i) 1 (X p) (X_mem_grading' k 2 p)

theorem awayEquiv_symm_planeRatio (i p : Fin 3) :
    (awayEquiv (k := k) i).symm (planeRatio i p) = dehomogenize i (X p) := by
  have h : ∀ y, (awayEquiv (k := k) i).symm y = awayToMv i y := fun y => by
    obtain ⟨z, rfl⟩ := (awayEquiv (k := k) i).surjective y
    rw [RingEquiv.symm_apply_apply]
    exact (RingHom.congr_fun (awayToMv_comp_awayOfMv i) z).symm
  rw [h]
  simp only [awayToMv, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, planeRatio,
    Away.val_mk]
  rw [Localization.awayLift_mk (dehomogenize i) (X i) (X p) 1
    (by rw [dehomogenize_X_self, one_mul]) 1, one_pow, mul_one]

/-- Let `θ` and `θ'` be two points of `ℙ²` with values in a ring `R`, given in the charts `i` and `j`. Suppose that `θ` and `θ'` agree on the constants, that `Xⱼ / Xᵢ` is a unit under `θ`, and that `X_p / Xᵢ = (X_p / Xⱼ) (Xⱼ / Xᵢ)` under `θ` and `θ'` for each `p`. Then the two morphisms `Spec R ⟶ ℙ²` agree. -/
theorem specMap_planeChart_eq {R : CommRingCat.{u}} (i j : Fin 3) (θ θ' : PlaneRing k →+* R)
    (hC : ∀ a, θ (C a) = θ' (C a)) (hu : IsUnit (θ (dehomogenize i (X j))))
    (h : ∀ p, θ (dehomogenize i (X p)) =
      θ' (dehomogenize j (X p)) * θ (dehomogenize i (X j))) :
    Spec.map (CommRingCat.ofHom θ) ≫ planeChartSpec k i =
      Spec.map (CommRingCat.ofHom θ') ≫ planeChartSpec k j := by
  let α : Away (grading k 2) (X i) →+* R := θ.comp (awayEquiv i).symm.toRingHom
  let β : Away (grading k 2) (X j) →+* R := θ'.comp (awayEquiv j).symm.toRingHom
  have hα : ∀ p, α (planeRatio i p) = θ (dehomogenize i (X p)) := fun p => by
    simp only [α, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      awayEquiv_symm_planeRatio]
  have hβ : ∀ p, β (planeRatio j p) = θ' (dehomogenize j (X p)) := fun p => by
    simp only [β, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      awayEquiv_symm_planeRatio]
  have hX : (X i * X j : MvPolynomial (Fin 3) k) = X i * X j := rfl
  let L := awayMap (grading k 2) (X_mem_grading k 2 j) hX
  let L' := awayMap (grading k 2) (X_mem_grading k 2 i) (mul_comm (X i : MvPolynomial (Fin 3) k) (X j))
  let := L.toAlgebra
  have := Away.isLocalization_mul (X_mem_grading k 2 i) (X_mem_grading k 2 j) hX one_ne_zero
  have ht : Away.isLocalizationElem (X_mem_grading k 2 i) (X_mem_grading k 2 j) =
      planeRatio i j := by
    apply val_injective
    simp [planeRatio]
  have hu' : IsUnit (α (Away.isLocalizationElem (X_mem_grading k 2 i) (X_mem_grading k 2 j))) := by
    rw [ht, hα]
    exact hu
  let γ := IsLocalization.Away.lift (S := Away (grading k 2) (X i * X j)) _ hu'
  have hγ : ∀ y, γ (L y) = α y := IsLocalization.Away.lift_eq _ hu'
  have hconst : ∀ a, L (awayConst i a) = L' (awayConst j a) := fun a => by
    simp only [awayConst, RingHom.comp_apply, HomogeneousLocalization.algebraMap_eq]
    exact (awayMap_fromZeroRingHom ..).trans (awayMap_fromZeroRingHom ..).symm
  have hmul : ∀ p, L' (planeRatio j p) * L (planeRatio i j) = L (planeRatio i p) := fun p => by
    apply val_injective
    simp only [L, L', planeRatio, val_mul, awayMap_mk, Away.val_mk, Localization.mk_mul]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [Submonoid.coe_mul, OneMemClass.coe_one]; ring⟩
  have hβγ : β = γ.comp L' := by
    have e : β.comp (awayEquiv j).toRingHom = (γ.comp L').comp (awayEquiv j).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
      · simp only [β, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          awayEquiv_C]
        rw [← hconst, hγ]
        simp only [α, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          ← awayEquiv_C, RingEquiv.symm_apply_apply, hC]
      · have hc : awayEquiv (k := k) j (X l) = planeRatio j (j.succAbove l) :=
          (awayEquiv_X j l).trans rfl
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hc]
        rw [hβ]
        refine (hu.mul_left_inj).mp ?_
        rw [← h, ← hα, ← hα, ← hγ, ← hγ, ← map_mul, hmul]
    refine RingHom.ext fun y => ?_
    simpa using RingHom.congr_fun e ((awayEquiv j).symm y)
  have e1 : Spec.map (CommRingCat.ofHom α) ≫
      Proj.awayι (grading k 2) (X i) (X_mem_grading k 2 i) one_pos =
      Spec.map (CommRingCat.ofHom γ) ≫ Proj.awayι (grading k 2) (X i * X j)
        (SetLike.mul_mem_graded (X_mem_grading k 2 i) (X_mem_grading k 2 j)) (by norm_num) := by
    rw [← Proj.SpecMap_awayMap_awayι (grading k 2) (f_deg := X_mem_grading k 2 i) (hm := one_pos)
      (g_deg := X_mem_grading k 2 j) (hx := hX), ← Category.assoc, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun y => (hγ y).symm)
  have e2 : Spec.map (CommRingCat.ofHom β) ≫
      Proj.awayι (grading k 2) (X j) (X_mem_grading k 2 j) one_pos =
      Spec.map (CommRingCat.ofHom γ) ≫ Proj.awayι (grading k 2) (X i * X j)
        (SetLike.mul_mem_graded (X_mem_grading k 2 i) (X_mem_grading k 2 j)) (by norm_num) := by
    rw [← Proj.SpecMap_awayMap_awayι (grading k 2) (f_deg := X_mem_grading k 2 j) (hm := one_pos)
      (g_deg := X_mem_grading k 2 i) (hx := mul_comm (X i) (X j)), ← Category.assoc,
      ← Spec.map_comp, hβγ]
    rfl
  have hα' : Spec.map (CommRingCat.ofHom θ) ≫ planeChartSpec k i = Spec.map (CommRingCat.ofHom α) ≫
      Proj.awayι (grading k 2) (X i) (X_mem_grading k 2 i) one_pos := by
    change _ ≫ Spec.map (planeChartRingIso k i).hom ≫ _ = _
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  have hβ' : Spec.map (CommRingCat.ofHom θ') ≫ planeChartSpec k j = Spec.map (CommRingCat.ofHom β) ≫
      Proj.awayι (grading k 2) (X j) (X_mem_grading k 2 j) one_pos := by
    change _ ≫ Spec.map (planeChartRingIso k j).hom ≫ _ = _
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  rw [hα', hβ', e1, e2]

end PlaneCharts

/-! ## The blow-down on the charts of `F₁` -/

section BlowDown

variable {k : Type u} [Field k]

/-- The chart of `ℙ²` that receives the chart `c` of `F₁`. -/
def blowDownIdx : Fin 4 → Fin 3 :=
  ![2, 1, 0, 0]

/-- The homogeneous coordinates `(X₀ : X₁ : X₂)` of the blow-down on the chart `c` of `F₁`, as indices of the generators. On the charts `0` and `2` they are `(a c, b c e, c² e) = c (a, b e, c e)`, and on the charts `1` and `3` they are `(a b, b² e, b c e) = b (a, b e, c e)`. -/
def blowDownGen : Fin 4 → Fin 3 → Fin 5 :=
  ![![2, 4, 0], ![3, 1, 4], ![2, 4, 0], ![3, 1, 4]]

theorem blowDownGen_idx (c : Fin 4) : blowDownGen c (blowDownIdx c) = c.castSucc := by
  fin_cases c <;> rfl

/-- The homogeneous coordinates of two charts are proportional: `x_p y_q = y_p x_q`. -/
theorem blowUpGen_blowDownGen_cross (c c' : Fin 4) (p q : Fin 3) :
    blowUpGen (blowDownGen c p) + blowUpGen (blowDownGen c' q) =
      blowUpGen (blowDownGen c' p) + blowUpGen (blowDownGen c q) := by
  apply Subtype.ext
  change blowUpGenVec (blowDownGen c p) + blowUpGenVec (blowDownGen c' q) =
    blowUpGenVec (blowDownGen c' p) + blowUpGenVec (blowDownGen c q)
  revert c c' p q
  decide

variable (k) in
/-- The homogeneous coordinate `X_p` of the blow-down on the chart `c`, as an element of the Cox ring. -/
abbrev blowDownCox (c : Fin 4) (p : Fin 3) : BlowUpRing k :=
  single (blowUpGen (blowDownGen c p)) 1

theorem blowDownCox_idx (c : Fin 4) : blowDownCox k c (blowDownIdx c) = blowUpS k c := by
  rw [blowDownCox, blowDownGen_idx]

theorem blowDownCox_cross (c c' : Fin 4) (p q : Fin 3) :
    blowDownCox k c p * blowDownCox k c' q = blowDownCox k c' p * blowDownCox k c q := by
  rw [single_mul_single, single_mul_single, blowUpGen_blowDownGen_cross]

/-- The ratio `X_p / X_{i}` of the blow-down on the chart `c`, where `i` is the index of the chart of `ℙ²`, as an element of the ring `R_(s)` of the chart. -/
def blowDownCoord (c : Fin 4) (p : Fin 3) : Away (blowUpGrading k) (blowUpS k c) :=
  Away.mk (blowUpGrading k) (blowUpS_mem c) 1 (blowDownCox k c p)
    (single_mem_gradeBy_of_eq _ (by rw [blowUpDeg_gen]; rfl) 1)

variable (k) in
/-- The blow-down on the chart `c` of `F₁`, as a map of polynomial rings: the coordinate `Tₗ` of the chart `blowDownIdx c` of `ℙ²` goes to a monomial of the chart `c` of `F₁`. -/
def blowDownPoly (c : Fin 4) : PlaneRing k →+* PlaneRing k :=
  eval₂Hom C fun l => torusMono k c (blowUpGenVec (blowDownGen c ((blowDownIdx c).succAbove l)))

/-- The blow-down on the chart `c` of `F₁`, as a map to the ring `R_(s)` of the chart. -/
def blowDownHom (c : Fin 4) : PlaneRing k →+* Away (blowUpGrading k) (blowUpS k c) :=
  ((blowUpAwayChart c).awayEquiv (k := k)).toRingHom.comp (blowDownPoly k c)

theorem blowDownHom_dehomogenize (c : Fin 4) (p : Fin 3) :
    blowDownHom c (dehomogenize (blowDownIdx c) (X p)) = blowDownCoord (k := k) c p := by
  induction p using (blowDownIdx c).succAboveCases with
  | x =>
    rw [dehomogenize_X_self, map_one]
    apply val_injective
    simp only [blowDownCoord, val_one, Away.val_mk, blowDownCox_idx, pow_one]
    exact (Localization.mk_self
      (⟨_, Submonoid.mem_powers _⟩ : Submonoid.powers (blowUpS k c))).symm
  | p l =>
    rw [dehomogenize_X_succAbove]
    change (blowUpAwayChart c).awayEquiv (k := k) (blowDownPoly k c (X l)) = _
    rw [blowDownPoly, eval₂Hom_X', ← blowUpGen_val, awayEquiv_torusMono c (blowUpDeg_gen _)]
    rfl

theorem blowDownHom_C (c : Fin 4) (a : k) :
    blowDownHom c (C a) = (blowUpAwayChart c).awayConst (k := k) a := by
  change (blowUpAwayChart c).awayEquiv (k := k) (blowDownPoly k c (C a)) = _
  rw [blowDownPoly, eval₂Hom_C, AwayChart.awayEquiv_C]

variable (k) in
/-- The blow-down on the open set `Spec R_(s)` of the chart `c` of `F₁`. -/
def blowDownPiece (c : Fin 4) : Spec (CommRingCat.of (Away (blowUpGrading k) (blowUpS k c))) ⟶ P2 k :=
  Spec.map (CommRingCat.ofHom (blowDownHom c)) ≫ planeChartSpec k (blowDownIdx c)

variable (k) in
/-- The four charts of `F₁`, as an affine open cover by the open sets `Spec R_(s)`. -/
def blowUpAffineCover : (BlP2 k).AffineOpenCover where
  I₀ := Fin 4
  X c := CommRingCat.of (Away (blowUpGrading k) (blowUpS k c))
  f c := Proj.awayι (blowUpGrading k) (blowUpS k c) (blowUpS_mem c) one_pos
  idx x := (exists_mem_range_blowUpChart k x).choose
  covers x := by
    obtain ⟨y, hy⟩ := (exists_mem_range_blowUpChart k x).choose_spec
    exact ⟨Spec.map (blowUpChartRingIso k _).hom y, hy⟩

/-- The pieces of the blow-down agree on the overlaps of the charts. -/
theorem blowDownPiece_compat (c c' : Fin 4) :
    pullback.fst ((blowUpAffineCover k).openCover.f c) ((blowUpAffineCover k).openCover.f c') ≫
        blowDownPiece k c =
      pullback.snd ((blowUpAffineCover k).openCover.f c) ((blowUpAffineCover k).openCover.f c') ≫
        blowDownPiece k c' := by
  have hx : blowUpS k c * blowUpS k c' = blowUpS k c * blowUpS k c' := rfl
  change pullback.fst (Proj.awayι (blowUpGrading k) (blowUpS k c) (blowUpS_mem c) one_pos)
      (Proj.awayι (blowUpGrading k) (blowUpS k c') (blowUpS_mem c') one_pos) ≫ _ =
    pullback.snd (Proj.awayι (blowUpGrading k) (blowUpS k c) (blowUpS_mem c) one_pos)
      (Proj.awayι (blowUpGrading k) (blowUpS k c') (blowUpS_mem c') one_pos) ≫ _
  rw [← cancel_epi (Proj.pullbackAwayιIso (blowUpGrading k) (blowUpS_mem c) one_pos
    (blowUpS_mem c') one_pos hx).inv, Proj.pullbackAwayιIso_inv_fst_assoc,
    Proj.pullbackAwayιIso_inv_snd_assoc, blowDownPiece, blowDownPiece]
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  rw [← Spec.map_comp, ← Spec.map_comp]
  let L := awayMap (blowUpGrading k) (blowUpS_mem c') hx
  let L' := awayMap (blowUpGrading k) (blowUpS_mem c) (hx.trans (mul_comm _ _))
  have hL : ∀ p, (L (blowDownCoord c p)).val = Localization.mk
      (blowDownCox k c p * blowDownCox k c' (blowDownIdx c'))
      (⟨_, Submonoid.mem_powers _⟩ : Submonoid.powers (blowUpS k c * blowUpS k c')) := fun p => by
    simp only [L, blowDownCoord, awayMap_mk, Away.val_mk, pow_one, blowDownCox_idx]
  have hL' : ∀ p, (L' (blowDownCoord c' p)).val = Localization.mk
      (blowDownCox k c' p * blowDownCox k c (blowDownIdx c))
      (⟨_, Submonoid.mem_powers _⟩ : Submonoid.powers (blowUpS k c * blowUpS k c')) := fun p => by
    simp only [L', blowDownCoord, awayMap_mk, Away.val_mk, pow_one, blowDownCox_idx]
  refine specMap_planeChart_eq
    (R := CommRingCat.of (Away (blowUpGrading k) (blowUpS k c * blowUpS k c')))
    (blowDownIdx c) (blowDownIdx c') (L.comp (blowDownHom c))
    (L'.comp (blowDownHom c')) (fun a => ?_) ?_ (fun p => ?_)
  · change L (blowDownHom c (C a)) = L' (blowDownHom c' (C a))
    simp only [blowDownHom_C, AwayChart.awayConst, RingHom.comp_apply,
      HomogeneousLocalization.algebraMap_eq, L, L']
    exact (awayMap_fromZeroRingHom ..).trans (awayMap_fromZeroRingHom ..).symm
  · change IsUnit (L (blowDownHom c (dehomogenize _ (X _))))
    rw [blowDownHom_dehomogenize]
    refine IsUnit.of_mul_eq_one (L' (blowDownCoord c' (blowDownIdx c))) ?_
    apply val_injective
    rw [val_mul, hL, hL', val_one, Localization.mk_mul, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_mul, OneMemClass.coe_one, one_mul, mul_one]
    rw [← blowDownCox_idx (k := k) c, ← blowDownCox_idx (k := k) c']
    linear_combination (blowDownCox k c (blowDownIdx c) * blowDownCox k c' (blowDownIdx c')) *
      blowDownCox_cross (k := k) c c' (blowDownIdx c') (blowDownIdx c)
  · change L (blowDownHom c (dehomogenize _ (X p))) =
      L' (blowDownHom c' (dehomogenize _ (X p))) * L (blowDownHom c (dehomogenize _ (X _)))
    rw [blowDownHom_dehomogenize, blowDownHom_dehomogenize, blowDownHom_dehomogenize]
    apply val_injective
    rw [val_mul, hL, hL', hL, Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_mul, OneMemClass.coe_one, one_mul]
    rw [← blowDownCox_idx (k := k) c, ← blowDownCox_idx (k := k) c']
    linear_combination (blowDownCox k c (blowDownIdx c) * blowDownCox k c' (blowDownIdx c')) *
      blowDownCox k c' (blowDownIdx c') * blowDownCox k c (blowDownIdx c) *
      blowDownCox_cross (k := k) c c' p (blowDownIdx c')

variable (k) in
/-- The blow-down `π : F₁ ⟶ ℙ²` of the exceptional curve `E`. In the Cox coordinates it is `(a, b, c, e) ↦ (a : b e : c e)`. -/
def blowDown : BlP2 k ⟶ P2 k :=
  (blowUpAffineCover k).openCover.glueMorphisms (blowDownPiece k) blowDownPiece_compat

/-- On the chart `c` of `F₁`, the blow-down is a polynomial map to the chart `blowDownIdx c` of `ℙ²`. -/
theorem blowUpChart_comp_blowDown (c : Fin 4) :
    blowUpChart k c ≫ blowDown k =
      Spec.map (CommRingCat.ofHom (blowDownPoly k c)) ≫ planeChart k (blowDownIdx c) := by
  have h := (blowUpAffineCover k).openCover.ι_glueMorphisms (blowDownPiece k) blowDownPiece_compat c
  change Spec.map (blowUpChartRingIso k c).hom ≫ (blowUpAffineCover k).openCover.f c ≫ blowDown k =
    Spec.map (CommRingCat.ofHom (blowDownPoly k c)) ≫ planeChartSpec k (blowDownIdx c)
  refine (Spec.map (blowUpChartRingIso k c).hom ≫= h).trans ?_
  rw [blowDownPiece]
  refine (Category.assoc _ _ _).symm.trans ?_
  congr 1
  refine (Spec.map_comp _ _).symm.trans ?_
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  change ((blowUpAwayChart c).awayEquiv (k := k)).symm
    ((blowUpAwayChart c).awayEquiv (blowDownPoly k c a)) = _
  rw [RingEquiv.symm_apply_apply]
  rfl

/-- The blow-down is a morphism over `k`. -/
theorem blowDown_comp_P2Str : blowDown k ≫ P2Str k = BlP2Str k := by
  refine (blowUpAffineCover k).openCover.hom_ext _ _ ?_
  change ∀ c : Fin 4, Proj.awayι (blowUpGrading k) (single (blowUpAwayChart c).s (1 : k))
    (blowUpAwayChart c).single_s_mem one_pos ≫ blowDown k ≫ P2Str k =
      Proj.awayι (blowUpGrading k) (single (blowUpAwayChart c).s (1 : k))
        (blowUpAwayChart c).single_s_mem one_pos ≫ BlP2Str k
  intro c
  rw [← cancel_epi (Spec.map (blowUpChartRingIso k c).hom)]
  simp only [← Category.assoc]
  change (blowUpChart k c ≫ blowDown k) ≫ P2Str k = blowUpChart k c ≫ BlP2Str k
  rw [blowUpChart_comp_blowDown]
  refine (Category.assoc _ _ _).trans ?_
  refine (Spec.map (CommRingCat.ofHom (blowDownPoly k c)) ≫=
    planeChart_comp_P2Str k (blowDownIdx c)).trans ?_
  rw [blowUpChart_comp_BlP2Str]
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (PlaneRing k))) =
    Spec.map (CommRingCat.ofHom (algebraMap k (PlaneRing k)))
  rw [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  change blowDownPoly k c (C a) = C a
  rw [blowDownPoly, eval₂Hom_C]

/-- The blow-down is proper, because `F₁` is proper and `ℙ²` is separated over `k`. -/
instance : IsProper (blowDown k) := by
  have : IsProper (blowDown k ≫ P2Str k) := by
    rw [blowDown_comp_P2Str]
    infer_instance
  exact IsProper.of_comp (blowDown k) (P2Str k)

end BlowDown

end MinimalModel
