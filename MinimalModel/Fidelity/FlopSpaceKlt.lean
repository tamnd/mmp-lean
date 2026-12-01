/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.FlopSpaceCanonical
import MinimalModel.Fidelity.SmoothLc

/-!
# The pair of the small resolution of the projective quadric cone is klt

This file shows that the pair `(X, 0)` of the small resolution `X` of the projective quadric cone (`MinimalModel.flopSpacePair`) is canonical, klt and lc. The method is the method of `MinimalModel/Fidelity/ProjectiveSpaceCanonical.lean` for `ℙⁿ⁺¹`: at each point `x` of `X`, the form `dT₀ ∧ dT₁ ∧ dT₂` of the canonical divisor is `u` times the form of a chart through `x`, and the canonical divisor is the divisor of `u` near `x` (`CanonicalDivisor.IsGeneratedAt`).

* An alternating map `f` of three vectors has `f (a x + p d y + q e z, d y, e z) = a d e f (x, y, z)`, `f (d z, x, a y + b d z) = a d f (x, y, z)` and `f (d z + p e y, e y, a x + b d z) = -a d e f (x, y, z)` (`AlternatingMap.map_vecCons_three_tri`, `AlternatingMap.map_vecCons_three_cycle`, `AlternatingMap.map_vecCons_three_rev`).
* Let `T₀, T₁, T₂` be the coordinates of the chart `0` at the vertex `(0, 0, 0)`. In the torus coordinates `x, y, z`, `T = (z, x, y)`. The chart `3` at the vertex `(2, 1, 0)` has the coordinates `W = (z / (x y), 1 / x, 1 / y)`, so `dT₀ ∧ dT₁ ∧ dT₂ = W₁⁻³ W₂⁻³ dW₀ ∧ dW₁ ∧ dW₂` (`MinimalModel.flopForm_zero_eq_three`). The chart `4` at the vertex `(0, 0, 1)` has the coordinates `V = (x, y / z, 1 / z)`, so `dT₀ ∧ dT₁ ∧ dT₂ = -V₂⁻³ dV₀ ∧ dV₁ ∧ dV₂` (`MinimalModel.flopForm_zero_eq_four`). The chart `5` at the vertex `(1, 0, 1)` has the coordinates `U = (x y / z, 1 / x, x / z)`, so `dT₀ ∧ dT₁ ∧ dT₂ = -U₁⁻³ U₂⁻³ dU₀ ∧ dU₁ ∧ dU₂` (`MinimalModel.flopForm_zero_eq_five`).
* The plane `Tₗ = 0` of the chart `c` is the torus divisor `D_{i}` with `i = flopIdx c l`. So on each chart, the canonical divisor `K = -3 D₃ - 3 D₄` is the divisor of the factor `u` of the chart (`MinimalModel.flopSpaceCanonical_isGeneratedAt`).
* Thus `(X, 0)` is canonical, klt and lc (`MinimalModel.flopSpacePair_isCanonical`, `MinimalModel.flopSpacePair_isKlt`, `MinimalModel.flopSpacePair_isLc`).
-/

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial

noncomputable section

namespace AlternatingMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- An alternating map `f` of three vectors has `f (a x + p d y + q e z, d y, e z) = a d e f (x, y, z)`. -/
theorem map_vecCons_three_tri (f : M [⋀^Fin 3]→ₗ[R] N) (a d e p q : R) (x y z : M) :
    f ![a • x + p • (d • y) + q • (e • z), d • y, e • z] = (a * d * e) • f ![x, y, z] := by
  have h1 := f.map_add_smul_self ![a • x + p • (d • y), d • y, e • z] 2 ![q, 0, 0] rfl
  have h2 := f.map_smul_add_smul_self ![x, y, z] 1 ![a, d, e] ![p, 0, 0] rfl
  have e1 : ![a • x + p • (d • y) + q • (e • z), d • y, e • z] =
      fun i => ![a • x + p • (d • y), d • y, e • z] i +
        ![q, 0, 0] i • ![a • x + p • (d • y), d • y, e • z] 2 := by
    funext i
    fin_cases i <;> simp
  have e2 : ![a • x + p • (d • y), d • y, e • z] =
      fun i => ![a, d, e] i • ![x, y, z] i + ![p, 0, 0] i • (![a, d, e] 1 • ![x, y, z] 1) := by
    funext i
    fin_cases i <;> simp
  rw [e1, h1, e2, h2, Fin.prod_univ_three]
  all_goals rfl

/-- An alternating map `f` of three vectors has `f (d z, x, a y + b d z) = a d f (x, y, z)`. -/
theorem map_vecCons_three_cycle (f : M [⋀^Fin 3]→ₗ[R] N) (a b d : R) (x y z : M) :
    f ![d • z, x, a • y + b • (d • z)] = (a * d) • f ![x, y, z] := by
  have hs := f.map_swap ![a • y + b • (d • z), x, d • z] (i := 0) (j := 2) (by decide)
  have hv : ![a • y + b • (d • z), x, d • z] ∘ Equiv.swap 0 2 = ![d • z, x, a • y + b • (d • z)] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, map_vecCons_three_shear] at hs
  have ht := f.map_swap ![x, y, z] (i := 0) (j := 1) (by decide)
  have hw : ![x, y, z] ∘ Equiv.swap 0 1 = ![y, x, z] := by
    funext i
    fin_cases i <;> rfl
  rw [hw] at ht
  rw [hs, ht, smul_neg, neg_neg]

/-- An alternating map `f` of three vectors has `f (d z + p e y, e y, a x + b d z) = -a d e f (x, y, z)`. -/
theorem map_vecCons_three_rev (f : M [⋀^Fin 3]→ₗ[R] N) (a b d e p : R) (x y z : M) :
    f ![d • z + p • (e • y), e • y, a • x + b • (d • z)] = -(a * d * e) • f ![x, y, z] := by
  have h1 := f.map_add_smul_self ![d • z, e • y, a • x + b • (d • z)] 1 ![p, 0, 0] rfl
  have h2 := f.map_smul_add_smul_self ![z, y, x] 0 ![d, e, a] ![0, 0, b] rfl
  have h3 := f.map_swap ![x, y, z] (i := 0) (j := 2) (by decide)
  have hv : ![x, y, z] ∘ Equiv.swap 0 2 = ![z, y, x] := by
    funext i
    fin_cases i <;> rfl
  have e1 : ![d • z + p • (e • y), e • y, a • x + b • (d • z)] =
      fun i => ![d • z, e • y, a • x + b • (d • z)] i +
        ![p, 0, 0] i • ![d • z, e • y, a • x + b • (d • z)] 1 := by
    funext i
    fin_cases i <;> simp
  have e2 : ![d • z, e • y, a • x + b • (d • z)] =
      fun i => ![d, e, a] i • ![z, y, x] i + ![0, 0, b] i • (![d, e, a] 0 • ![z, y, x] 0) := by
    funext i
    fin_cases i <;> simp
  rw [e1, h1, e2, h2, Fin.prod_univ_three]
  change (d * e * a) • f ![z, y, x] = -(a * d * e) • f ![x, y, z]
  rw [← hv, h3, smul_neg, neg_smul, show d * e * a = a * d * e by ring]

end AlternatingMap

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The coordinates of the charts `3`, `4` and `5` -/

section Coord

/-- With the coordinates `T₀, T₁, T₂` of the chart `0` and `W₀, W₁, W₂` of the chart `3`, `T₀ W₁ W₂ = W₀`. -/
theorem flopCoord_zero_mul_three :
    (flopSpaceChart k 0).coord 0 * (flopSpaceChart k 3).coord 1 * (flopSpaceChart k 3).coord 2 =
      (flopSpaceChart k 3).coord 0 := by
  have h := fn_flopMono_mul (k := k) 0 3 (flopDeg_gen 4)
  have e1 : flopMono k 0 (flopGen 4).1 = X 0 := by
    change (X 0 : SpaceRing k 3) ^ 1 * X 1 ^ 0 * X 2 ^ 0 = X 0
    ring
  have e2 : flopMono k 3 (flopGenVec (flopVertex 0)) = X 1 * X 1 * X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 2 * X 2 ^ 1 = X 1 * X 1 * X 2
    ring
  have e3 : flopMono k 3 (flopGen 4).1 = X 0 * X 1 := by
    change (X 0 : SpaceRing k 3) ^ 1 * X 1 ^ 1 * X 2 ^ 0 = X 0 * X 1
    ring
  rw [e1, e2, e3] at h
  simp only [SpaceChart.fn_mul] at h
  have hW := flopCoord_ne_zero (k := k) 3 1
  unfold SpaceChart.coord at hW ⊢
  refine mul_right_cancel₀ hW ?_
  linear_combination h

/-- With the coordinates `T₀, T₁, T₂` of the chart `0` and `W₀, W₁, W₂` of the chart `3`, `T₁ W₁ = 1`. -/
theorem flopCoord_one_mul_three_one :
    (flopSpaceChart k 0).coord 1 * (flopSpaceChart k 3).coord 1 = 1 := by
  have h := fn_flopMono_mul (k := k) 0 3 (flopDeg_gen 6)
  have e1 : flopMono k 0 (flopGen 6).1 = X 1 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 1 * X 2 ^ 0 = X 1
    ring
  have e2 : flopMono k 3 (flopGenVec (flopVertex 0)) = X 1 * X 1 * X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 2 * X 2 ^ 1 = X 1 * X 1 * X 2
    ring
  have e3 : flopMono k 3 (flopGen 6).1 = X 1 * X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 1 * X 2 ^ 1 = X 1 * X 2
    ring
  rw [e1, e2, e3] at h
  simp only [SpaceChart.fn_mul] at h
  have hW1 := flopCoord_ne_zero (k := k) 3 1
  have hW2 := flopCoord_ne_zero (k := k) 3 2
  unfold SpaceChart.coord at hW1 hW2 ⊢
  refine mul_right_cancel₀ (mul_ne_zero hW1 hW2) ?_
  linear_combination h

/-- With the coordinates `T₀, T₁, T₂` of the chart `0` and `W₀, W₁, W₂` of the chart `3`, `T₂ W₂ = 1`. -/
theorem flopCoord_two_mul_three_two :
    (flopSpaceChart k 0).coord 2 * (flopSpaceChart k 3).coord 2 = 1 := by
  have h := fn_flopMono_mul (k := k) 0 3 (flopDeg_gen 2)
  have e1 : flopMono k 0 (flopGen 2).1 = X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 0 * X 2 ^ 1 = X 2
    ring
  have e2 : flopMono k 3 (flopGenVec (flopVertex 0)) = X 1 * X 1 * X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 2 * X 2 ^ 1 = X 1 * X 1 * X 2
    ring
  have e3 : flopMono k 3 (flopGen 2).1 = X 1 * X 1 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 2 * X 2 ^ 0 = X 1 * X 1
    ring
  rw [e1, e2, e3] at h
  simp only [SpaceChart.fn_mul] at h
  have hW1 := flopCoord_ne_zero (k := k) 3 1
  unfold SpaceChart.coord at hW1 ⊢
  refine mul_right_cancel₀ (mul_ne_zero hW1 hW1) ?_
  linear_combination h

/-- With the coordinates `T₀, T₁, T₂` of the chart `0` and `V₀, V₁, V₂` of the chart `4`, `T₀ V₂ = 1`. -/
theorem flopCoord_zero_mul_four_two :
    (flopSpaceChart k 0).coord 0 * (flopSpaceChart k 4).coord 2 = 1 := by
  have h := fn_flopMono_mul (k := k) 0 4 (flopDeg_gen 4)
  have e1 : flopMono k 0 (flopGen 4).1 = X 0 := by
    change (X 0 : SpaceRing k 3) ^ 1 * X 1 ^ 0 * X 2 ^ 0 = X 0
    ring
  have e2 : flopMono k 4 (flopGenVec (flopVertex 0)) = X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 0 * X 2 ^ 1 = X 2
    ring
  have e3 : flopMono k 4 (flopGen 4).1 = 1 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 0 * X 2 ^ 0 = 1
    ring
  rw [e1, e2, e3, SpaceChart.fn_one] at h
  exact h

/-- With the coordinates `T₀, T₁, T₂` of the chart `0` and `V₀, V₁, V₂` of the chart `4`, `T₁ = V₀`. -/
theorem flopCoord_one_eq_four_zero :
    (flopSpaceChart k 0).coord 1 = (flopSpaceChart k 4).coord 0 := by
  have h := fn_flopMono_mul (k := k) 0 4 (flopDeg_gen 6)
  have e1 : flopMono k 0 (flopGen 6).1 = X 1 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 1 * X 2 ^ 0 = X 1
    ring
  have e2 : flopMono k 4 (flopGenVec (flopVertex 0)) = X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 0 * X 2 ^ 1 = X 2
    ring
  have e3 : flopMono k 4 (flopGen 6).1 = X 0 * X 2 := by
    change (X 0 : SpaceRing k 3) ^ 1 * X 1 ^ 0 * X 2 ^ 1 = X 0 * X 2
    ring
  rw [e1, e2, e3, SpaceChart.fn_mul] at h
  have hV := flopCoord_ne_zero (k := k) 4 2
  unfold SpaceChart.coord at hV ⊢
  exact mul_right_cancel₀ hV h

/-- With the coordinates `T₀, T₁, T₂` of the chart `0` and `V₀, V₁, V₂` of the chart `4`, `T₂ V₂ = V₁`. -/
theorem flopCoord_two_mul_four_two :
    (flopSpaceChart k 0).coord 2 * (flopSpaceChart k 4).coord 2 = (flopSpaceChart k 4).coord 1 := by
  have h := fn_flopMono_mul (k := k) 0 4 (flopDeg_gen 2)
  have e1 : flopMono k 0 (flopGen 2).1 = X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 0 * X 2 ^ 1 = X 2
    ring
  have e2 : flopMono k 4 (flopGenVec (flopVertex 0)) = X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 0 * X 2 ^ 1 = X 2
    ring
  have e3 : flopMono k 4 (flopGen 2).1 = X 1 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 1 * X 2 ^ 0 = X 1
    ring
  rw [e1, e2, e3] at h
  exact h

/-- With the coordinates `T₀, T₁, T₂` of the chart `0` and `U₀, U₁, U₂` of the chart `5`, `T₀ U₁ U₂ = 1`. -/
theorem flopCoord_zero_mul_five :
    (flopSpaceChart k 0).coord 0 * (flopSpaceChart k 5).coord 1 * (flopSpaceChart k 5).coord 2 =
      1 := by
  have h := fn_flopMono_mul (k := k) 0 5 (flopDeg_gen 4)
  have e1 : flopMono k 0 (flopGen 4).1 = X 0 := by
    change (X 0 : SpaceRing k 3) ^ 1 * X 1 ^ 0 * X 2 ^ 0 = X 0
    ring
  have e2 : flopMono k 5 (flopGenVec (flopVertex 0)) = X 1 * X 1 * X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 2 * X 2 ^ 1 = X 1 * X 1 * X 2
    ring
  have e3 : flopMono k 5 (flopGen 4).1 = X 1 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 1 * X 2 ^ 0 = X 1
    ring
  rw [e1, e2, e3] at h
  simp only [SpaceChart.fn_mul] at h
  have hU := flopCoord_ne_zero (k := k) 5 1
  unfold SpaceChart.coord at hU ⊢
  refine mul_right_cancel₀ hU ?_
  linear_combination h

/-- With the coordinates `T₀, T₁, T₂` of the chart `0` and `U₀, U₁, U₂` of the chart `5`, `T₁ U₁ = 1`. -/
theorem flopCoord_one_mul_five_one :
    (flopSpaceChart k 0).coord 1 * (flopSpaceChart k 5).coord 1 = 1 := by
  have h := fn_flopMono_mul (k := k) 0 5 (flopDeg_gen 6)
  have e1 : flopMono k 0 (flopGen 6).1 = X 1 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 1 * X 2 ^ 0 = X 1
    ring
  have e2 : flopMono k 5 (flopGenVec (flopVertex 0)) = X 1 * X 1 * X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 2 * X 2 ^ 1 = X 1 * X 1 * X 2
    ring
  have e3 : flopMono k 5 (flopGen 6).1 = X 1 * X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 1 * X 2 ^ 1 = X 1 * X 2
    ring
  rw [e1, e2, e3] at h
  simp only [SpaceChart.fn_mul] at h
  have hU1 := flopCoord_ne_zero (k := k) 5 1
  have hU2 := flopCoord_ne_zero (k := k) 5 2
  unfold SpaceChart.coord at hU1 hU2 ⊢
  refine mul_right_cancel₀ (mul_ne_zero hU1 hU2) ?_
  linear_combination h

/-- With the coordinates `T₀, T₁, T₂` of the chart `0` and `U₀, U₁, U₂` of the chart `5`, `T₂ U₂ = U₀`. -/
theorem flopCoord_two_mul_five_two :
    (flopSpaceChart k 0).coord 2 * (flopSpaceChart k 5).coord 2 = (flopSpaceChart k 5).coord 0 := by
  have h := fn_flopMono_mul (k := k) 0 5 (flopDeg_gen 2)
  have e1 : flopMono k 0 (flopGen 2).1 = X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 0 * X 2 ^ 1 = X 2
    ring
  have e2 : flopMono k 5 (flopGenVec (flopVertex 0)) = X 1 * X 1 * X 2 := by
    change (X 0 : SpaceRing k 3) ^ 0 * X 1 ^ 2 * X 2 ^ 1 = X 1 * X 1 * X 2
    ring
  have e3 : flopMono k 5 (flopGen 2).1 = X 0 * X 1 * X 1 := by
    change (X 0 : SpaceRing k 3) ^ 1 * X 1 ^ 2 * X 2 ^ 0 = X 0 * X 1 * X 1
    ring
  rw [e1, e2, e3] at h
  simp only [SpaceChart.fn_mul] at h
  have hU1 := flopCoord_ne_zero (k := k) 5 1
  unfold SpaceChart.coord at hU1 ⊢
  refine mul_right_cancel₀ (mul_ne_zero hU1 hU1) ?_
  linear_combination h

end Coord

/-! ## The form `dT₀ ∧ dT₁ ∧ dT₂` in the charts `3`, `4` and `5` -/

section Form

/-- With the coordinates `T₀, T₁, T₂` of the chart `0` and `W₀, W₁, W₂` of the chart `3`, `dT₀ ∧ dT₁ ∧ dT₂ = W₁⁻³ W₂⁻³ dW₀ ∧ dW₁ ∧ dW₂`. -/
theorem flopForm_zero_eq_three :
    (flopSpaceChart k 0).form (flopSpace_dim k) =
      (((flopSpaceChart k 3).coord 1)⁻¹ ^ 3 * ((flopSpaceChart k 3).coord 2)⁻¹ ^ 3) •
        (flopSpaceChart k 3).form (flopSpace_dim k) := by
  have hW1 := flopCoord_ne_zero (k := k) 3 1
  have hW2 := flopCoord_ne_zero (k := k) 3 2
  have hT1 : (flopSpaceChart k 0).coord 1 = ((flopSpaceChart k 3).coord 1)⁻¹ :=
    eq_inv_of_mul_eq_one_left flopCoord_one_mul_three_one
  have hT2 : (flopSpaceChart k 0).coord 2 = ((flopSpaceChart k 3).coord 2)⁻¹ :=
    eq_inv_of_mul_eq_one_left flopCoord_two_mul_three_two
  have hT0 : (flopSpaceChart k 0).coord 0 = (flopSpaceChart k 3).coord 0 *
      ((flopSpaceChart k 3).coord 2)⁻¹ * ((flopSpaceChart k 3).coord 1)⁻¹ := by
    rw [← flopCoord_zero_mul_three, mul_inv_cancel_right₀ hW2, mul_inv_cancel_right₀ hW1]
  have hD0 : KaehlerDifferential.D k _ ((flopSpaceChart k 0).coord 0) =
      (((flopSpaceChart k 3).coord 2)⁻¹ * ((flopSpaceChart k 3).coord 1)⁻¹) •
          KaehlerDifferential.D k _ ((flopSpaceChart k 3).coord 0) +
        ((flopSpaceChart k 3).coord 0 * ((flopSpaceChart k 3).coord 2)⁻¹) •
          (-((flopSpaceChart k 3).coord 1)⁻¹ ^ 2 •
            KaehlerDifferential.D k _ ((flopSpaceChart k 3).coord 1)) +
        ((flopSpaceChart k 3).coord 0 * ((flopSpaceChart k 3).coord 1)⁻¹) •
          (-((flopSpaceChart k 3).coord 2)⁻¹ ^ 2 •
            KaehlerDifferential.D k _ ((flopSpaceChart k 3).coord 2)) := by
    rw [hT0, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_inv,
      Derivation.leibniz_inv]
    module
  have hD1 : KaehlerDifferential.D k _ ((flopSpaceChart k 0).coord 1) =
      -((flopSpaceChart k 3).coord 1)⁻¹ ^ 2 •
        KaehlerDifferential.D k _ ((flopSpaceChart k 3).coord 1) := by
    rw [hT1, Derivation.leibniz_inv]
  have hD2 : KaehlerDifferential.D k _ ((flopSpaceChart k 0).coord 2) =
      -((flopSpaceChart k 3).coord 2)⁻¹ ^ 2 •
        KaehlerDifferential.D k _ ((flopSpaceChart k 3).coord 2) := by
    rw [hT2, Derivation.leibniz_inv]
  rw [flopForm_eq, flopForm_eq, hD0, hD1, hD2, AlternatingMap.map_vecCons_three_tri]
  congr 1
  ring

/-- With the coordinates `T₀, T₁, T₂` of the chart `0` and `V₀, V₁, V₂` of the chart `4`, `dT₀ ∧ dT₁ ∧ dT₂ = -V₂⁻³ dV₀ ∧ dV₁ ∧ dV₂`. -/
theorem flopForm_zero_eq_four :
    (flopSpaceChart k 0).form (flopSpace_dim k) =
      (-((flopSpaceChart k 4).coord 2)⁻¹ ^ 3) • (flopSpaceChart k 4).form (flopSpace_dim k) := by
  have hV := flopCoord_ne_zero (k := k) 4 2
  have hT0 : (flopSpaceChart k 0).coord 0 = ((flopSpaceChart k 4).coord 2)⁻¹ :=
    eq_inv_of_mul_eq_one_left flopCoord_zero_mul_four_two
  have hT2 : (flopSpaceChart k 0).coord 2 =
      (flopSpaceChart k 4).coord 1 * ((flopSpaceChart k 4).coord 2)⁻¹ := by
    rw [← flopCoord_two_mul_four_two, mul_inv_cancel_right₀ hV]
  have hD0 : KaehlerDifferential.D k _ ((flopSpaceChart k 0).coord 0) =
      -((flopSpaceChart k 4).coord 2)⁻¹ ^ 2 •
        KaehlerDifferential.D k _ ((flopSpaceChart k 4).coord 2) := by
    rw [hT0, Derivation.leibniz_inv]
  have hD1 : KaehlerDifferential.D k _ ((flopSpaceChart k 0).coord 1) =
      KaehlerDifferential.D k _ ((flopSpaceChart k 4).coord 0) := by
    rw [flopCoord_one_eq_four_zero]
  have hD2 : KaehlerDifferential.D k _ ((flopSpaceChart k 0).coord 2) =
      ((flopSpaceChart k 4).coord 2)⁻¹ • KaehlerDifferential.D k _ ((flopSpaceChart k 4).coord 1) +
        (flopSpaceChart k 4).coord 1 • (-((flopSpaceChart k 4).coord 2)⁻¹ ^ 2 •
          KaehlerDifferential.D k _ ((flopSpaceChart k 4).coord 2)) := by
    rw [hT2, Derivation.leibniz, Derivation.leibniz_inv]
    module
  rw [flopForm_eq, flopForm_eq, hD0, hD1, hD2, AlternatingMap.map_vecCons_three_cycle]
  congr 1
  ring

/-- With the coordinates `T₀, T₁, T₂` of the chart `0` and `U₀, U₁, U₂` of the chart `5`, `dT₀ ∧ dT₁ ∧ dT₂ = -U₁⁻³ U₂⁻³ dU₀ ∧ dU₁ ∧ dU₂`. -/
theorem flopForm_zero_eq_five :
    (flopSpaceChart k 0).form (flopSpace_dim k) =
      (-(((flopSpaceChart k 5).coord 1)⁻¹ ^ 3 * ((flopSpaceChart k 5).coord 2)⁻¹ ^ 3)) •
        (flopSpaceChart k 5).form (flopSpace_dim k) := by
  have hU1 := flopCoord_ne_zero (k := k) 5 1
  have hU2 := flopCoord_ne_zero (k := k) 5 2
  have hT1 : (flopSpaceChart k 0).coord 1 = ((flopSpaceChart k 5).coord 1)⁻¹ :=
    eq_inv_of_mul_eq_one_left flopCoord_one_mul_five_one
  have hT01 : (flopSpaceChart k 0).coord 0 * (flopSpaceChart k 5).coord 1 =
      ((flopSpaceChart k 5).coord 2)⁻¹ :=
    eq_inv_of_mul_eq_one_left flopCoord_zero_mul_five
  have hT0 : (flopSpaceChart k 0).coord 0 =
      ((flopSpaceChart k 5).coord 2)⁻¹ * ((flopSpaceChart k 5).coord 1)⁻¹ := by
    rw [← hT01, mul_inv_cancel_right₀ hU1]
  have hT2 : (flopSpaceChart k 0).coord 2 =
      (flopSpaceChart k 5).coord 0 * ((flopSpaceChart k 5).coord 2)⁻¹ := by
    rw [← flopCoord_two_mul_five_two, mul_inv_cancel_right₀ hU2]
  have hD0 : KaehlerDifferential.D k _ ((flopSpaceChart k 0).coord 0) =
      (((flopSpaceChart k 5).coord 1)⁻¹ * -((flopSpaceChart k 5).coord 2)⁻¹ ^ 2) •
          KaehlerDifferential.D k _ ((flopSpaceChart k 5).coord 2) +
        ((flopSpaceChart k 5).coord 2)⁻¹ • (-((flopSpaceChart k 5).coord 1)⁻¹ ^ 2 •
          KaehlerDifferential.D k _ ((flopSpaceChart k 5).coord 1)) := by
    rw [hT0, Derivation.leibniz, Derivation.leibniz_inv, Derivation.leibniz_inv]
    module
  have hD1 : KaehlerDifferential.D k _ ((flopSpaceChart k 0).coord 1) =
      -((flopSpaceChart k 5).coord 1)⁻¹ ^ 2 •
        KaehlerDifferential.D k _ ((flopSpaceChart k 5).coord 1) := by
    rw [hT1, Derivation.leibniz_inv]
  have hb : (flopSpaceChart k 5).coord 0 * (flopSpaceChart k 5).coord 1 *
      (((flopSpaceChart k 5).coord 1)⁻¹ * -((flopSpaceChart k 5).coord 2)⁻¹ ^ 2) =
      (flopSpaceChart k 5).coord 0 * -((flopSpaceChart k 5).coord 2)⁻¹ ^ 2 := by
    rw [mul_assoc ((flopSpaceChart k 5).coord 0), ← mul_assoc ((flopSpaceChart k 5).coord 1),
      mul_inv_cancel₀ hU1, one_mul]
  have hD2 : KaehlerDifferential.D k _ ((flopSpaceChart k 0).coord 2) =
      ((flopSpaceChart k 5).coord 2)⁻¹ • KaehlerDifferential.D k _ ((flopSpaceChart k 5).coord 0) +
        ((flopSpaceChart k 5).coord 0 * (flopSpaceChart k 5).coord 1) •
          ((((flopSpaceChart k 5).coord 1)⁻¹ * -((flopSpaceChart k 5).coord 2)⁻¹ ^ 2) •
            KaehlerDifferential.D k _ ((flopSpaceChart k 5).coord 2)) := by
    rw [smul_smul, hb, hT2, Derivation.leibniz, Derivation.leibniz_inv]
    module
  rw [flopForm_eq, flopForm_eq, hD0, hD1, hD2, AlternatingMap.map_vecCons_three_rev]
  congr 1
  ring

end Form

/-! ## The canonical divisor is generated at each point -/

section Generated

/-- The coordinate `Tₗ` of the chart `c` has order `1` along the plane `Tₗ = 0` of the chart `c`, and order `0` along the other prime divisors of the chart. -/
theorem ordAt_flopCoord_divisor (c : Fin 6) (l : Fin 3) (Q : PrimeDivisor (affineSpace k 3)) :
    ordAt ((flopSpaceChart k c).coord l) ((flopSpaceChart k c).divisor Q) =
      Finsupp.single (AffSpace.coordDivisor k 3 l) 1 Q := by
  rw [SpaceChart.coord, SpaceChart.ordAt_fn_divisor,
    ← (AffSpace.isDivOn_algebraMap (Q := AffSpace.coordDivisor k 3 l) (p := X l) rfl).2 Q trivial]

/-- The function `Tₗ⁻³` of the chart `c` has order `-3` along the plane `Tₗ = 0` of the chart `c`, and order `0` along the other prime divisors of the chart. -/
theorem ordAt_flopCoord_inv_pow (c : Fin 6) (l : Fin 3) (Q : PrimeDivisor (affineSpace k 3)) :
    ordAt (((flopSpaceChart k c).coord l)⁻¹ ^ 3) ((flopSpaceChart k c).divisor Q) =
      -3 * Finsupp.single (AffSpace.coordDivisor k 3 l) 1 Q := by
  have hT := flopCoord_ne_zero (k := k) c l
  have he : ((flopSpaceChart k c).coord l)⁻¹ ^ 3 = (flopSpaceChart k c).coord l ^ (-3 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, inv_pow]
  rw [he, ordAt_zpow hT, ordAt_flopCoord_divisor]

/-- Let the torus divisor `Dₓ` be the plane `Tₗ = 0` of the chart `c`. Then the coefficient of `Dₓ` at the prime divisor `Q` of the chart is the coefficient of the plane `Tₗ = 0` at `Q`. -/
theorem single_flopTorusPrime_divisor (c : Fin 6) (l : Fin 3) (x : Fin 5) (hx : flopIdx c l = x)
    (Q : PrimeDivisor (affineSpace k 3)) :
    Finsupp.single (flopTorusPrime k x) (1 : ℤ) ((flopSpaceChart k c).divisor Q) =
      Finsupp.single (AffSpace.coordDivisor k 3 l) 1 Q := by
  subst hx
  rw [← flopChartDivisor_coord_eq c l]
  by_cases h : AffSpace.coordDivisor k 3 l = Q
  · subst h
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne' h,
      Finsupp.single_eq_of_ne' fun h' => h ((flopSpaceChart k c).divisor_injective h')]

/-- Let the torus divisor `Dₓ` be no coordinate plane of the chart `c`. Then the coefficient of `Dₓ` at each prime divisor of the chart is `0`. -/
theorem single_flopTorusPrime_divisor_eq_zero (c : Fin 6) (x : Fin 5) (hx : ∀ l, flopIdx c l ≠ x)
    (Q : PrimeDivisor (affineSpace k 3)) :
    Finsupp.single (flopTorusPrime k x) (1 : ℤ) ((flopSpaceChart k c).divisor Q) = 0 := by
  rw [single_flopTorusPrime_apply]
  exact Finset.sum_eq_zero fun l _ => if_neg (hx l)

/-- The coefficient of the canonical divisor `K = -3 D₃ - 3 D₄` at a prime divisor `P`. -/
theorem flopSpaceCanonical_K_apply (P : PrimeDivisor (flopSpace k)) :
    (flopSpaceCanonical k).K P = -3 * Finsupp.single (flopTorusPrime k 3) 1 P +
      -3 * Finsupp.single (flopTorusPrime k 4) 1 P := by
  have h : ∀ D : PrimeDivisor (flopSpace k),
      Finsupp.single D (-3 : ℤ) P = -3 * Finsupp.single D 1 P := fun D => by
    by_cases hD : D = P
    · rw [hD, Finsupp.single_eq_same, Finsupp.single_eq_same, mul_one]
    · rw [Finsupp.single_eq_of_ne' hD, Finsupp.single_eq_of_ne' hD, mul_zero]
  rw [flopSpaceCanonical_K, Finsupp.add_apply, h, h]

/-- Let `x` be a point of the chart `c`. Let the form `dT₀ ∧ dT₁ ∧ dT₂` of the chart `0` be `u` times the form of the chart `c`, and let the canonical divisor be the divisor of `u` on the prime divisors of the chart `c`. Then the canonical divisor is generated at `x`. -/
theorem flopSpaceCanonical_isGeneratedAt_of_chart {c : Fin 6} {u : FF (flopSpace k)} (hu : u ≠ 0)
    (hω : (flopSpaceChart k 0).form (flopSpace_dim k) = u • (flopSpaceChart k c).form (flopSpace_dim k))
    (hK : ∀ Q : PrimeDivisor (affineSpace k 3),
      (flopSpaceCanonical k).K ((flopSpaceChart k c).divisor Q) =
        ordAt u ((flopSpaceChart k c).divisor Q))
    {x : (flopSpace k).toScheme} (hx : x ∈ Set.range (flopSpaceChart k c).hom) :
    (flopSpaceCanonical k).IsGeneratedAt x := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨u, hu, fun i => (flopSpaceChart k c).coord (finCongr (flopSpace_dim k) i),
    fun i => (flopSpaceChart k c).coord_mem _ y, hω, fun Q hQ => ?_⟩
  obtain ⟨Q', rfl⟩ := (flopSpaceChart k c).exists_eq_divisor
    (hQ.mem_open (flopSpaceChart k c).hom.isOpenEmbedding.isOpen_range ⟨y, rfl⟩)
  exact hK Q'

/-- The factor `Tₗ⁻³` of the chart `c` is not zero. -/
theorem flopCoord_inv_pow_ne_zero (c : Fin 6) (l : Fin 3) :
    (((flopSpaceChart k c).coord l)⁻¹ ^ 3 : FF (flopSpace k)) ≠ 0 :=
  pow_ne_zero _ (inv_ne_zero (flopCoord_ne_zero c l))

/-- On the chart `0` the factor is `u = 1`, and the canonical divisor is generated there. -/
theorem flopSpaceCanonical_isGeneratedAt_zero {x : (flopSpace k).toScheme}
    (hx : x ∈ Set.range (flopSpaceChart k 0).hom) :
    (flopSpaceCanonical k).IsGeneratedAt x := by
  refine flopSpaceCanonical_isGeneratedAt_of_chart (c := 0) (u := 1) one_ne_zero
    (by rw [one_smul]) (fun Q => ?_) hx
  rw [ordAt_one, flopSpaceCanonical_K_apply,
    Finsupp.single_eq_of_ne' (flopTorusPrime_ne_divisor (Or.inl rfl) Q),
    Finsupp.single_eq_of_ne' (flopTorusPrime_ne_divisor (Or.inr rfl) Q)]
  all_goals ring

/-- On the chart `1` the factor is `u = S₂⁻³`, and the canonical divisor is generated there. -/
theorem flopSpaceCanonical_isGeneratedAt_one {x : (flopSpace k).toScheme}
    (hx : x ∈ Set.range (flopSpaceChart k 1).hom) :
    (flopSpaceCanonical k).IsGeneratedAt x := by
  refine flopSpaceCanonical_isGeneratedAt_of_chart (c := 1) (flopCoord_inv_pow_ne_zero 1 2)
    flopForm_zero_eq_one (fun Q => ?_) hx
  rw [flopSpaceCanonical_K_apply, single_flopTorusPrime_divisor 1 2 3 rfl Q,
    single_flopTorusPrime_divisor_eq_zero 1 4 (by decide) Q, ordAt_flopCoord_inv_pow]
  all_goals ring

/-- On the chart `2` the factor is `u = -R₂⁻³`, and the canonical divisor is generated there. -/
theorem flopSpaceCanonical_isGeneratedAt_two {x : (flopSpace k).toScheme}
    (hx : x ∈ Set.range (flopSpaceChart k 2).hom) :
    (flopSpaceCanonical k).IsGeneratedAt x := by
  have hi := flopCoord_inv_pow_ne_zero (k := k) 2 2
  refine flopSpaceCanonical_isGeneratedAt_of_chart (c := 2) (neg_ne_zero.mpr hi)
    flopForm_zero_eq_two (fun Q => ?_) hx
  rw [flopSpaceCanonical_K_apply, single_flopTorusPrime_divisor_eq_zero 2 3 (by decide) Q,
    single_flopTorusPrime_divisor 2 2 4 rfl Q, ordAt_neg_flop hi, ordAt_flopCoord_inv_pow]
  all_goals ring

/-- On the chart `3` the factor is `u = W₁⁻³ W₂⁻³`, and the canonical divisor is generated there. -/
theorem flopSpaceCanonical_isGeneratedAt_three {x : (flopSpace k).toScheme}
    (hx : x ∈ Set.range (flopSpaceChart k 3).hom) :
    (flopSpaceCanonical k).IsGeneratedAt x := by
  have h1 := flopCoord_inv_pow_ne_zero (k := k) 3 1
  have h2 := flopCoord_inv_pow_ne_zero (k := k) 3 2
  refine flopSpaceCanonical_isGeneratedAt_of_chart (c := 3) (mul_ne_zero h1 h2)
    flopForm_zero_eq_three (fun Q => ?_) hx
  rw [flopSpaceCanonical_K_apply, single_flopTorusPrime_divisor 3 1 3 rfl Q,
    single_flopTorusPrime_divisor 3 2 4 rfl Q, ordAt_mul h1 h2, ordAt_flopCoord_inv_pow,
    ordAt_flopCoord_inv_pow]
  all_goals ring

/-- On the chart `4` the factor is `u = -V₂⁻³`, and the canonical divisor is generated there. -/
theorem flopSpaceCanonical_isGeneratedAt_four {x : (flopSpace k).toScheme}
    (hx : x ∈ Set.range (flopSpaceChart k 4).hom) :
    (flopSpaceCanonical k).IsGeneratedAt x := by
  have hi := flopCoord_inv_pow_ne_zero (k := k) 4 2
  refine flopSpaceCanonical_isGeneratedAt_of_chart (c := 4) (neg_ne_zero.mpr hi)
    flopForm_zero_eq_four (fun Q => ?_) hx
  rw [flopSpaceCanonical_K_apply, single_flopTorusPrime_divisor_eq_zero 4 3 (by decide) Q,
    single_flopTorusPrime_divisor 4 2 4 rfl Q, ordAt_neg_flop hi, ordAt_flopCoord_inv_pow]
  all_goals ring

/-- On the chart `5` the factor is `u = -U₁⁻³ U₂⁻³`, and the canonical divisor is generated there. -/
theorem flopSpaceCanonical_isGeneratedAt_five {x : (flopSpace k).toScheme}
    (hx : x ∈ Set.range (flopSpaceChart k 5).hom) :
    (flopSpaceCanonical k).IsGeneratedAt x := by
  have h1 := flopCoord_inv_pow_ne_zero (k := k) 5 1
  have h2 := flopCoord_inv_pow_ne_zero (k := k) 5 2
  refine flopSpaceCanonical_isGeneratedAt_of_chart (c := 5) (neg_ne_zero.mpr (mul_ne_zero h1 h2))
    flopForm_zero_eq_five (fun Q => ?_) hx
  rw [flopSpaceCanonical_K_apply, single_flopTorusPrime_divisor 5 1 3 rfl Q,
    single_flopTorusPrime_divisor 5 2 4 rfl Q, ordAt_neg_flop (mul_ne_zero h1 h2),
    ordAt_mul h1 h2, ordAt_flopCoord_inv_pow, ordAt_flopCoord_inv_pow]
  all_goals ring

/-- At each point `x` of `X`, the form `dT₀ ∧ dT₁ ∧ dT₂` of the canonical divisor is `u` times the form of a chart `c` through `x`, and the canonical divisor `K = -3 D₃ - 3 D₄` is the divisor of `u` near `x`. The factors are `u = 1`, `S₂⁻³`, `-R₂⁻³`, `W₁⁻³ W₂⁻³`, `-V₂⁻³` and `-U₁⁻³ U₂⁻³` on the charts `0` to `5`. -/
theorem flopSpaceCanonical_isGeneratedAt (x : (flopSpace k).toScheme) :
    (flopSpaceCanonical k).IsGeneratedAt x := by
  obtain ⟨c, hc⟩ := exists_mem_range_flopSpaceChart k x
  fin_cases c
  · exact flopSpaceCanonical_isGeneratedAt_zero hc
  · exact flopSpaceCanonical_isGeneratedAt_one hc
  · exact flopSpaceCanonical_isGeneratedAt_two hc
  · exact flopSpaceCanonical_isGeneratedAt_three hc
  · exact flopSpaceCanonical_isGeneratedAt_four hc
  · exact flopSpaceCanonical_isGeneratedAt_five hc

end Generated

/-! ## The pair `(X, 0)` is klt -/

section Klt

/-- The pair `(X, 0)` is canonical. -/
theorem flopSpacePair_isCanonical : IsCanonical (flopSpacePair k) :=
  (flopSpacePair k).isCanonical_of_generatedAt rfl flopSpaceCanonical_isGeneratedAt
    (isHartogsAt_flopSpace k)

/-- The pair `(X, 0)` is klt. -/
theorem flopSpacePair_isKlt : IsKlt (flopSpacePair k) :=
  (flopSpacePair k).isKlt_of_generatedAt rfl flopSpaceCanonical_isGeneratedAt
    (isHartogsAt_flopSpace k)

/-- The pair `(X, 0)` is lc. -/
theorem flopSpacePair_isLc : IsLc (flopSpacePair k) :=
  (flopSpacePair k).isLc_of_generatedAt rfl flopSpaceCanonical_isGeneratedAt
    (isHartogsAt_flopSpace k)

end Klt

end MinimalModel
