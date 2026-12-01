/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.FlopSpaceDivisors

/-!
# The canonical divisor of the small resolution of the projective quadric cone

This file gives the canonical divisor of the small resolution `X` of the projective quadric cone (`MinimalModel.flopSpace`), and the pair `(X, 0)`. The method is the method of `MinimalModel/Fidelity/BlowUpPlaneCanonical.lean` for the blow-up `F₁` of `ℙ²`.

* An alternating map `f` of three vectors has `f (a x + b d z, y, d z) = a d f (x, y, z)` and `f (a x + b d z, d z, y) = -a d f (x, y, z)` (`AlternatingMap.map_vecCons_three_shear`, `AlternatingMap.map_vecCons_three_shear_swap`).
* Let `T₀, T₁, T₂` be the coordinates of the chart `0` at the vertex `(0, 0, 0)`, `S₀, S₁, S₂` the coordinates of the chart `1` at the vertex `(2, 0, 0)`, and `R₀, R₁, R₂` the coordinates of the chart `2` at the vertex `(0, 1, 0)`. In the torus coordinates `x, y, z`, `T = (z, x, y)`, `S = (z / x, y, 1 / x)` and `R = (z / y, x, 1 / y)`. So `T₀ = S₀ S₂⁻¹`, `T₁ = S₂⁻¹` and `T₂ = S₁`, and `dT₀ ∧ dT₁ ∧ dT₂ = S₂⁻³ dS₀ ∧ dS₁ ∧ dS₂` (`MinimalModel.flopForm_zero_eq_one`). Also `T₀ = R₀ R₂⁻¹`, `T₁ = R₁` and `T₂ = R₂⁻¹`, so `dT₀ ∧ dT₁ ∧ dT₂ = -R₂⁻³ dR₀ ∧ dR₁ ∧ dR₂` (`MinimalModel.flopForm_zero_eq_two`).
* The torus divisor `D₃` is the plane `S₂ = 0` of the chart `1`, and `D₄` is the plane `R₂ = 0` of the chart `2`. Each other prime divisor of `X` is a prime divisor of the chart `0`. Thus the divisor of `dT₀ ∧ dT₁ ∧ dT₂` is `K = -3 D₃ - 3 D₄` (`MinimalModel.flopSpaceCanonical`).
* Each divisor of `X` is Cartier, so `(X, 0)` with this canonical divisor is a pair (`MinimalModel.flopSpacePair`).
-/

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial

noncomputable section

namespace AlternatingMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- An alternating map `f` of three vectors has `f (a x + b d z, y, d z) = a d f (x, y, z)`. -/
theorem map_vecCons_three_shear (f : M [⋀^Fin 3]→ₗ[R] N) (a b d : R) (x y z : M) :
    f ![a • x + b • (d • z), y, d • z] = (a * d) • f ![x, y, z] := by
  have h := f.map_smul_add_smul_self ![x, y, z] 2 ![a, 1, d] ![b, 0, 0] rfl
  rw [Fin.prod_univ_three] at h
  convert h using 2
  all_goals first
    | (simp; done)
    | (funext i; fin_cases i <;> simp)

/-- An alternating map `f` of three vectors has `f (a x + b d z, d z, y) = -a d f (x, y, z)`. -/
theorem map_vecCons_three_shear_swap (f : M [⋀^Fin 3]→ₗ[R] N) (a b d : R) (x y z : M) :
    f ![a • x + b • (d • z), d • z, y] = -(a * d) • f ![x, y, z] := by
  have hs := f.map_swap ![a • x + b • (d • z), y, d • z] (i := 1) (j := 2) (by decide)
  have hv : ![a • x + b • (d • z), y, d • z] ∘ Equiv.swap 1 2 = ![a • x + b • (d • z), d • z, y] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, map_vecCons_three_shear] at hs
  rw [hs, neg_smul]

end AlternatingMap

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The coordinates of the charts -/

section Coord

/-- The chart functions of a chart are multiplicative. -/
theorem SpaceChart.fn_mul {n : ℕ} {X : NormalVariety k} (φ : SpaceChart n X) (a b : SpaceRing k n) :
    φ.fn (a * b) = φ.fn a * φ.fn b := by
  rw [← SpaceChart.fnHom_apply, map_mul, SpaceChart.fnHom_apply, SpaceChart.fnHom_apply]

/-- The chart function of `1` is `1`. -/
theorem SpaceChart.fn_one {n : ℕ} {X : NormalVariety k} (φ : SpaceChart n X) : φ.fn 1 = 1 := by
  rw [← SpaceChart.fnHom_apply, map_one]

/-- The coordinates of the charts of `X` are not zero. -/
theorem flopCoord_ne_zero (c : Fin 6) (l : Fin 3) : (flopSpaceChart k c).coord l ≠ 0 :=
  (flopSpaceChart k c).fn_ne_zero (MvPolynomial.X_ne_zero l)

/-- The coordinate `Tₗ` of the chart `c` has order one along the plane `Tₗ = 0` of the chart `c`. -/
theorem ordAt_flopCoord (c : Fin 6) (l : Fin 3) :
    ordAt ((flopSpaceChart k c).coord l)
      ((flopSpaceChart k c).divisor (AffSpace.coordDivisor k 3 l)) = 1 := by
  rw [SpaceChart.coord, SpaceChart.ordAt_fn_divisor,
    ← (AffSpace.isDivOn_algebraMap (Q := AffSpace.coordDivisor k 3 l) (p := X l) rfl).2
      (AffSpace.coordDivisor k 3 l) trivial,
    Finsupp.single_eq_same]

/-- A nonzero constant multiple has the same order, so `ord_P (-g) = ord_P g`. -/
theorem ordAt_neg_flop {g : FF (flopSpace k)} (hg : g ≠ 0) (P : PrimeDivisor (flopSpace k)) :
    ordAt (-g) P = ordAt g P := by
  rw [← neg_one_smul k g, ordAt_smul (neg_ne_zero.mpr one_ne_zero) hg]

/-- With the coordinates `T₀, T₁, T₂` of the chart `0` and `S₀, S₁, S₂` of the chart `1`, `T₁ S₂ = 1`. -/
theorem flopCoord_one_mul_one_two :
    (flopSpaceChart k 0).coord 1 * (flopSpaceChart k 1).coord 2 = 1 := by
  have h := fn_flopMono_mul (k := k) 0 1 (flopDeg_gen 6)
  have e1 : flopMono k 0 (flopGen 6).1 = X 1 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 1 * X 2 ^ 0 = X 1
    ring
  have e2 : flopMono k 1 (flopGenVec (flopVertex 0)) = X 2 * X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 0 * X 2 ^ 2 = X 2 * X 2
    ring
  have e3 : flopMono k 1 (flopGen 6).1 = X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 0 * X 2 ^ 1 = X 2
    ring
  rw [e1, e2, e3, SpaceChart.fn_mul] at h
  have hS := flopCoord_ne_zero (k := k) 1 2
  unfold SpaceChart.coord at hS ⊢
  refine mul_right_cancel₀ hS ?_
  rw [one_mul, mul_assoc]
  exact h

/-- With the coordinates `T₀, T₁, T₂` of the chart `0` and `S₀, S₁, S₂` of the chart `1`, `T₀ S₂ = S₀`. -/
theorem flopCoord_zero_mul_one_two :
    (flopSpaceChart k 0).coord 0 * (flopSpaceChart k 1).coord 2 = (flopSpaceChart k 1).coord 0 := by
  have h := fn_flopMono_mul (k := k) 0 1 (flopDeg_gen 4)
  have e1 : flopMono k 0 (flopGen 4).1 = X 0 := by
    change (X 0 : SpaceRing k 3) ^ 1 * X 1 ^ 0 * X 2 ^ 0 = X 0
    ring
  have e2 : flopMono k 1 (flopGenVec (flopVertex 0)) = X 2 * X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 0 * X 2 ^ 2 = X 2 * X 2
    ring
  have e3 : flopMono k 1 (flopGen 4).1 = X 0 * X 2 := by
    change (X 0 : SpaceRing k 3) ^ 1 * X 1 ^ 0 * X 2 ^ 1 = X 0 * X 2
    ring
  rw [e1, e2, e3] at h
  simp only [SpaceChart.fn_mul] at h
  have hS := flopCoord_ne_zero (k := k) 1 2
  unfold SpaceChart.coord at hS ⊢
  refine mul_right_cancel₀ hS ?_
  rw [mul_assoc]
  exact h

/-- With the coordinates `T₀, T₁, T₂` of the chart `0` and `S₀, S₁, S₂` of the chart `1`, `T₂ = S₁`. -/
theorem flopCoord_two_eq_one_one :
    (flopSpaceChart k 0).coord 2 = (flopSpaceChart k 1).coord 1 := by
  have h := fn_flopMono_mul (k := k) 0 1 (flopDeg_gen 2)
  have e1 : flopMono k 0 (flopGen 2).1 = X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 0 * X 2 ^ 1 = X 2
    ring
  have e2 : flopMono k 1 (flopGenVec (flopVertex 0)) = X 2 * X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 0 * X 2 ^ 2 = X 2 * X 2
    ring
  have e3 : flopMono k 1 (flopGen 2).1 = X 1 * (X 2 * X 2) := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 1 * X 2 ^ 2 = X 1 * (X 2 * X 2)
    ring
  rw [e1, e2, e3] at h
  simp only [SpaceChart.fn_mul] at h
  have hS := flopCoord_ne_zero (k := k) 1 2
  unfold SpaceChart.coord at hS ⊢
  exact mul_right_cancel₀ (mul_ne_zero hS hS) h

/-- With the coordinates `T₀, T₁, T₂` of the chart `0` and `R₀, R₁, R₂` of the chart `2`, `T₀ R₂ = R₀`. -/
theorem flopCoord_zero_mul_two_two :
    (flopSpaceChart k 0).coord 0 * (flopSpaceChart k 2).coord 2 = (flopSpaceChart k 2).coord 0 := by
  have h := fn_flopMono_mul (k := k) 0 2 (flopDeg_gen 4)
  have e1 : flopMono k 0 (flopGen 4).1 = X 0 := by
    change (X 0 : SpaceRing k 3) ^ 1 * X 1 ^ 0 * X 2 ^ 0 = X 0
    ring
  have e2 : flopMono k 2 (flopGenVec (flopVertex 0)) = X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 0 * X 2 ^ 1 = X 2
    ring
  have e3 : flopMono k 2 (flopGen 4).1 = X 0 := by
    change (X 0 : SpaceRing k 3) ^ 1 * X 1 ^ 0 * X 2 ^ 0 = X 0
    ring
  rw [e1, e2, e3] at h
  exact h

/-- With the coordinates `T₀, T₁, T₂` of the chart `0` and `R₀, R₁, R₂` of the chart `2`, `T₁ = R₁`. -/
theorem flopCoord_one_eq_two_one :
    (flopSpaceChart k 0).coord 1 = (flopSpaceChart k 2).coord 1 := by
  have h := fn_flopMono_mul (k := k) 0 2 (flopDeg_gen 6)
  have e1 : flopMono k 0 (flopGen 6).1 = X 1 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 1 * X 2 ^ 0 = X 1
    ring
  have e2 : flopMono k 2 (flopGenVec (flopVertex 0)) = X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 0 * X 2 ^ 1 = X 2
    ring
  have e3 : flopMono k 2 (flopGen 6).1 = X 1 * X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 1 * X 2 ^ 1 = X 1 * X 2
    ring
  rw [e1, e2, e3, SpaceChart.fn_mul] at h
  have hR := flopCoord_ne_zero (k := k) 2 2
  unfold SpaceChart.coord at hR ⊢
  exact mul_right_cancel₀ hR h

/-- With the coordinates `T₀, T₁, T₂` of the chart `0` and `R₀, R₁, R₂` of the chart `2`, `T₂ R₂ = 1`. -/
theorem flopCoord_two_mul_two_two :
    (flopSpaceChart k 0).coord 2 * (flopSpaceChart k 2).coord 2 = 1 := by
  have h := fn_flopMono_mul (k := k) 0 2 (flopDeg_gen 2)
  have e1 : flopMono k 0 (flopGen 2).1 = X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 0 * X 2 ^ 1 = X 2
    ring
  have e2 : flopMono k 2 (flopGenVec (flopVertex 0)) = X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 0 * X 2 ^ 1 = X 2
    ring
  have e3 : flopMono k 2 (flopGen 2).1 = 1 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 0 * X 2 ^ 0 = 1
    ring
  rw [e1, e2, e3, SpaceChart.fn_one] at h
  exact h

end Coord

/-! ## The form `dT₀ ∧ dT₁ ∧ dT₂` in the charts `1` and `2` -/

section Form

variable (k) in
/-- The top wedge `v₀ ∧ v₁ ∧ v₂` of three Kähler differentials of `k(X)`. -/
def flopWedge :
    KaehlerDifferential k (FF (flopSpace k)) [⋀^Fin 3]→ₗ[FF (flopSpace k)] TopForm (flopSpace k) :=
  (exteriorPower.ιMulti (FF (flopSpace k)) (flopSpace k).dim).domDomCongr (finCongr (flopSpace_dim k))

/-- The form `dT₀ ∧ dT₁ ∧ dT₂` of the chart `c` is the wedge of the differentials of its coordinates. -/
theorem flopForm_eq (c : Fin 6) :
    (flopSpaceChart k c).form (flopSpace_dim k) =
      flopWedge k ![KaehlerDifferential.D k _ ((flopSpaceChart k c).coord 0),
        KaehlerDifferential.D k _ ((flopSpaceChart k c).coord 1),
        KaehlerDifferential.D k _ ((flopSpaceChart k c).coord 2)] := by
  rw [SpaceChart.form, flopWedge, AlternatingMap.domDomCongr_apply]
  congr 1
  funext i
  simp only [Function.comp_apply]
  generalize finCongr (flopSpace_dim k) i = j
  fin_cases j <;> rfl

/-- With the coordinates `T₀, T₁, T₂` of the chart `0` and `S₀, S₁, S₂` of the chart `1`, `dT₀ ∧ dT₁ ∧ dT₂ = S₂⁻³ dS₀ ∧ dS₁ ∧ dS₂`. -/
theorem flopForm_zero_eq_one :
    (flopSpaceChart k 0).form (flopSpace_dim k) =
      ((flopSpaceChart k 1).coord 2)⁻¹ ^ 3 • (flopSpaceChart k 1).form (flopSpace_dim k) := by
  have hS := flopCoord_ne_zero (k := k) 1 2
  have hT1 : (flopSpaceChart k 0).coord 1 = ((flopSpaceChart k 1).coord 2)⁻¹ :=
    eq_inv_of_mul_eq_one_left flopCoord_one_mul_one_two
  have hT0 : (flopSpaceChart k 0).coord 0 =
      (flopSpaceChart k 1).coord 0 * ((flopSpaceChart k 1).coord 2)⁻¹ := by
    rw [← flopCoord_zero_mul_one_two, mul_inv_cancel_right₀ hS]
  have hD0 : KaehlerDifferential.D k _ ((flopSpaceChart k 0).coord 0) =
      ((flopSpaceChart k 1).coord 2)⁻¹ • KaehlerDifferential.D k _ ((flopSpaceChart k 1).coord 0) +
        (flopSpaceChart k 1).coord 0 • (-((flopSpaceChart k 1).coord 2)⁻¹ ^ 2 •
          KaehlerDifferential.D k _ ((flopSpaceChart k 1).coord 2)) := by
    rw [hT0, Derivation.leibniz, Derivation.leibniz_inv]
    module
  have hD1 : KaehlerDifferential.D k _ ((flopSpaceChart k 0).coord 1) =
      -((flopSpaceChart k 1).coord 2)⁻¹ ^ 2 •
        KaehlerDifferential.D k _ ((flopSpaceChart k 1).coord 2) := by
    rw [hT1, Derivation.leibniz_inv]
  have hD2 : KaehlerDifferential.D k _ ((flopSpaceChart k 0).coord 2) =
      KaehlerDifferential.D k _ ((flopSpaceChart k 1).coord 1) := by
    rw [flopCoord_two_eq_one_one]
  rw [flopForm_eq, flopForm_eq, hD0, hD1, hD2, AlternatingMap.map_vecCons_three_shear_swap]
  congr 1
  ring

/-- With the coordinates `T₀, T₁, T₂` of the chart `0` and `R₀, R₁, R₂` of the chart `2`, `dT₀ ∧ dT₁ ∧ dT₂ = -R₂⁻³ dR₀ ∧ dR₁ ∧ dR₂`. -/
theorem flopForm_zero_eq_two :
    (flopSpaceChart k 0).form (flopSpace_dim k) =
      (-((flopSpaceChart k 2).coord 2)⁻¹ ^ 3) • (flopSpaceChart k 2).form (flopSpace_dim k) := by
  have hR := flopCoord_ne_zero (k := k) 2 2
  have hT2 : (flopSpaceChart k 0).coord 2 = ((flopSpaceChart k 2).coord 2)⁻¹ :=
    eq_inv_of_mul_eq_one_left flopCoord_two_mul_two_two
  have hT0 : (flopSpaceChart k 0).coord 0 =
      (flopSpaceChart k 2).coord 0 * ((flopSpaceChart k 2).coord 2)⁻¹ := by
    rw [← flopCoord_zero_mul_two_two, mul_inv_cancel_right₀ hR]
  have hD0 : KaehlerDifferential.D k _ ((flopSpaceChart k 0).coord 0) =
      ((flopSpaceChart k 2).coord 2)⁻¹ • KaehlerDifferential.D k _ ((flopSpaceChart k 2).coord 0) +
        (flopSpaceChart k 2).coord 0 • (-((flopSpaceChart k 2).coord 2)⁻¹ ^ 2 •
          KaehlerDifferential.D k _ ((flopSpaceChart k 2).coord 2)) := by
    rw [hT0, Derivation.leibniz, Derivation.leibniz_inv]
    module
  have hD1 : KaehlerDifferential.D k _ ((flopSpaceChart k 0).coord 1) =
      KaehlerDifferential.D k _ ((flopSpaceChart k 2).coord 1) := by
    rw [flopCoord_one_eq_two_one]
  have hD2 : KaehlerDifferential.D k _ ((flopSpaceChart k 0).coord 2) =
      -((flopSpaceChart k 2).coord 2)⁻¹ ^ 2 •
        KaehlerDifferential.D k _ ((flopSpaceChart k 2).coord 2) := by
    rw [hT2, Derivation.leibniz_inv]
  rw [flopForm_eq, flopForm_eq, hD0, hD1, hD2, AlternatingMap.map_vecCons_three_shear]
  congr 1
  ring

/-- The form `g dT₀ ∧ dT₁ ∧ dT₂` is regular along `D₃` exactly when `g` vanishes to order at least three there. -/
theorem smul_flopForm_mem_formLattice_three_iff {g : FF (flopSpace k)} (hg : g ≠ 0) :
    g • (flopSpaceChart k 0).form (flopSpace_dim k) ∈
        formLattice (stalkSubring (flopTorusPrime k 3).1) ↔
      3 ≤ ordAt g (flopTorusPrime k 3) := by
  have hS := flopCoord_ne_zero (k := k) 1 2
  have hx : ((flopSpaceChart k 1).coord 2)⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ (inv_ne_zero hS)
  have he : ((flopSpaceChart k 1).coord 2)⁻¹ ^ 3 = (flopSpaceChart k 1).coord 2 ^ (-3 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, inv_pow]
  have h1 : ordAt ((flopSpaceChart k 1).coord 2) (flopTorusPrime k 3) = 1 :=
    ordAt_flopCoord 1 2
  rw [flopForm_zero_eq_one, smul_smul]
  refine ((flopSpaceChart k 1).smul_form_mem_formLattice_iff (flopSpace_dim k)
    (AffSpace.coordDivisor k 3 2).1 _).trans ?_
  refine (mem_stalkSubring_iff (flopTorusPrime k 3) (mul_ne_zero hg hx)).trans ?_
  rw [ordAt_mul hg hx, he, ordAt_zpow hS, h1]
  omega

/-- The form `g dT₀ ∧ dT₁ ∧ dT₂` is regular along `D₄` exactly when `g` vanishes to order at least three there. -/
theorem smul_flopForm_mem_formLattice_four_iff {g : FF (flopSpace k)} (hg : g ≠ 0) :
    g • (flopSpaceChart k 0).form (flopSpace_dim k) ∈
        formLattice (stalkSubring (flopTorusPrime k 4).1) ↔
      3 ≤ ordAt g (flopTorusPrime k 4) := by
  have hR := flopCoord_ne_zero (k := k) 2 2
  have hx : ((flopSpaceChart k 2).coord 2)⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ (inv_ne_zero hR)
  have hh : -((flopSpaceChart k 2).coord 2)⁻¹ ^ 3 ≠ 0 := neg_ne_zero.mpr hx
  have he : ((flopSpaceChart k 2).coord 2)⁻¹ ^ 3 = (flopSpaceChart k 2).coord 2 ^ (-3 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, inv_pow]
  have h1 : ordAt ((flopSpaceChart k 2).coord 2) (flopTorusPrime k 4) = 1 :=
    ordAt_flopCoord 2 2
  rw [flopForm_zero_eq_two, smul_smul]
  refine ((flopSpaceChart k 2).smul_form_mem_formLattice_iff (flopSpace_dim k)
    (AffSpace.coordDivisor k 3 2).1 _).trans ?_
  refine (mem_stalkSubring_iff (flopTorusPrime k 4) (mul_ne_zero hg hh)).trans ?_
  rw [ordAt_mul hg hh, ordAt_neg_flop hx, he, ordAt_zpow hR, h1]
  omega

end Form

/-! ## The canonical divisor and the pair -/

section Canonical

variable (k) in
/-- The canonical divisor `-3 D₃ - 3 D₄` of `X`, as the divisor of the form `dT₀ ∧ dT₁ ∧ dT₂` of the chart `0`. -/
def flopSpaceCanonical : CanonicalDivisor (flopSpace k) :=
  ⟨Finsupp.single (flopTorusPrime k 3) (-3) + Finsupp.single (flopTorusPrime k 4) (-3),
    (flopSpaceChart k 0).form (flopSpace_dim k),
    ⟨(flopSpaceChart k 0).form_ne_zero _, fun P g hg => by
      have h34 := flopTorusPrime_three_ne_four (k := k)
      rcases eq_flopTorusPrime_or_exists P with rfl | rfl | ⟨Q, rfl⟩
      · rw [smul_flopForm_mem_formLattice_three_iff hg, Finsupp.add_apply,
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne' h34.symm]
        omega
      · rw [smul_flopForm_mem_formLattice_four_iff hg, Finsupp.add_apply,
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne' h34]
        omega
      · refine ((flopSpaceChart k 0).smul_form_mem_formLattice_iff (flopSpace_dim k) Q.1 g).trans ?_
        refine (mem_stalkSubring_iff ((flopSpaceChart k 0).divisor Q) hg).trans ?_
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne' (flopTorusPrime_ne_divisor (Or.inl rfl) Q),
          Finsupp.single_eq_of_ne' (flopTorusPrime_ne_divisor (Or.inr rfl) Q)]
        omega⟩⟩

/-- The canonical divisor of `X` is `-3 D₃ - 3 D₄`. -/
theorem flopSpaceCanonical_K :
    (flopSpaceCanonical k).K =
      Finsupp.single (flopTorusPrime k 3) (-3) + Finsupp.single (flopTorusPrime k 4) (-3) :=
  rfl

/-- The canonical divisor of `X` is the divisor of the form `dT₀ ∧ dT₁ ∧ dT₂` of the chart `0`. -/
theorem flopSpaceCanonical_ω :
    (flopSpaceCanonical k).ω = (flopSpaceChart k 0).form (flopSpace_dim k) :=
  rfl

variable (k) in
/-- The pair `(X, 0)` with the canonical divisor `-3 D₃ - 3 D₄`. Each divisor of `X` is Cartier, so `K` is `ℝ`-Cartier. -/
def flopSpacePair : Pair (flopSpace k) where
  K := flopSpaceCanonical k
  Δ := 0
  nonneg := le_refl 0
  rCartier := by
    rw [add_zero]
    exact Submodule.subset_span ⟨_, isCartier_flopSpace _, rfl⟩

/-- The pair `(X, 0)` has the canonical divisor `-3 D₃ - 3 D₄`. -/
theorem flopSpacePair_K : (flopSpacePair k).K = flopSpaceCanonical k :=
  rfl

end Canonical

end MinimalModel
