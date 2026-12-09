/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.LogForm
import MinimalModel.Fidelity.AffineLine
import MinimalModel.ForMathlib.AlternatingMapShear

/-!
# The canonical divisor of a toric variety

The second part of step E1 of milestone S6. Let `X_Σ` be the toric variety of a fan `Σ` in `ℝⁿ`, and let `ω = dχ^{e₁} / χ^{e₁} ∧ ... ∧ dχ^{eₙ} / χ^{eₙ}` be the log form of `MinimalModel/Toric/LogForm.lean`. This file shows that the divisor of `ω` is `-Σ_ρ D_ρ`. So `K_{X_Σ} = -Σ_ρ D_ρ` is a canonical divisor of `X_Σ` (Cox, Little and Schenck, Theorem 8.2.3).

The proof looks at the two kinds of prime divisors `P` of `X_Σ` (`MinimalModel.Toric.Fan.exists_torusPoint_or_eq_rayDivisor`).

* If `P` meets the torus, then `g ω` is regular at `P` if and only if `g` is regular at `P` (`MinimalModel.Toric.Fan.smul_logForm_mem_iff_of_torus`). The derivations `∂ᵤ` keep the stalk of `P`, because it is a localization of `k[M]`. The coefficient map of `∂_{e₁}, ..., ∂_{eₙ}` sends `g ω` to `g`. In the other direction, the characters `χ^{eᵢ}` are units at `P`.
* If `P = D_ρ`, then `g ω` is regular at `P` if and only if `ord_{D_ρ} g ≥ 1` (`MinimalModel.Toric.Fan.smul_logForm_mem_iff_rayDivisor`). Fix `m₀` with `⟨m₀, u_ρ⟩ = 1`. The derivation `(χ^{m₀})⁻¹ ∂_{u_ρ}` keeps the stalk of `D_ρ`, because `∂_{u_ρ}` kills `χ^m` for `⟨m, u_ρ⟩ = 0`. With it, the coefficient maps give `g / χ^{m₀}` from `g ω`. In the other direction, `ω` is a sum of the forms `dχ^{m₁} / χ^{m₁} ∧ ... ∧ dχ^{mₙ} / χ^{mₙ}` with `⟨mᵢ, u_ρ⟩ ≥ 0` and `Σ ⟨mᵢ, u_ρ⟩ = 1` (`MinimalModel.Toric.Fan.logForm_eq_sum`). Each one is `χ^{-Σ mᵢ} dχ^{m₁} ∧ ... ∧ dχ^{mₙ}`, and `χ^{-Σ mᵢ}` has order `-1` along `D_ρ`.

## Main results

* `MinimalModel.Toric.Fan.isDivOfForm_logForm`: the divisor of `ω` is `-Σ_ρ D_ρ`.
* `MinimalModel.Toric.Fan.canonicalDivisor`: the canonical divisor `K_{X_Σ} = -Σ_ρ D_ρ`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AddMonoidAlgebra

/-! ## General facts -/

namespace AlternatingMap

variable {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [DecidableEq ι] [Fintype ι]

/-- Let `f` be an alternating map. If the vector `v p` is replaced by `Σ aᵢ vᵢ`, then the value of `f` is multiplied by `a_p`. -/
theorem map_update_sum_smul (f : M [⋀^ι]→ₗ[R] N) (v : ι → M) (p : ι) (a : ι → R) :
    f (Function.update v p (∑ i, a i • v i)) = a p • f v := by
  rw [f.map_update_sum, Finset.sum_eq_single p]
  · rw [f.map_update_smul, Function.update_eq_self]
  · intro i _ hi
    rw [f.map_update_smul, f.map_update_self v (Ne.symm hi), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ p) h

end AlternatingMap

namespace Matrix

/-- The determinant of the identity matrix with the column `p` replaced by `v` is `v p`. -/
theorem det_updateCol_one {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι) (v : ι → ℤ) :
    ((1 : Matrix ι ι ℤ).updateCol p v).det = v p := by
  have h := Matrix.det_updateCol_sum (1 : Matrix ι ι ℤ) p v
  rw [Matrix.det_one, smul_eq_mul, mul_one] at h
  refine (congrArg (fun w => ((1 : Matrix ι ι ℤ).updateCol p w).det) ?_).trans h
  funext j
  simp [Matrix.one_apply]

end Matrix

namespace MinimalModel.Toric.Fan

private theorem inv_mul_mul_mul_cancel {K : Type*} [Field K] {x : K} (hx : x ≠ 0) (c z : K) :
    x⁻¹ * (c * (z * x)) = z * c := by
  calc x⁻¹ * (c * (z * x)) = (x⁻¹ * x) * (z * c) := by ring
    _ = z * c := by rw [inv_mul_cancel₀ hx, one_mul]

variable {n : ℕ} (k : Type u) [Field k] (F : Fan n) (hF : F.cones.Nonempty)

/-! ## Characters -/

/-- The character of `0` is `1`. -/
theorem character_zero : F.character k hF 0 = 1 := by
  have h : (single ⟨0, mem_dualMonoid_bot 0⟩ 1 :
      AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))) = 1 := rfl
  rw [← F.torusFun_single k hF 0, h, map_one]

/-- The character of `-m` is the inverse of the character of `m`. -/
theorem character_neg (m : Fin n → ℤ) : F.character k hF (-m) = (F.character k hF m)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← F.character_add k hF, neg_add_cancel, F.character_zero k hF]

/-- The character of a sum is the product of the characters. -/
theorem character_sum {ι : Type*} (s : Finset ι) (b : ι → Fin n → ℤ) :
    F.character k hF (∑ i ∈ s, b i) = ∏ i ∈ s, F.character k hF (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, F.character_zero k hF]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, F.character_add k hF, ih]

/-! ## Logarithmic differentials -/

/-- The logarithmic differential `dχ^m / χ^m` of a character. -/
def logDiff (m : Fin n → ℤ) : KaehlerDifferential k (FF (F.toNormalVariety k hF)) :=
  (F.character k hF m)⁻¹ • KaehlerDifferential.D k (FF (F.toNormalVariety k hF)) (F.character k hF m)

/-- `d(χ^m χ^{m'}) / (χ^m χ^{m'}) = dχ^m / χ^m + dχ^{m'} / χ^{m'}`. -/
theorem logDiff_add (m m' : Fin n → ℤ) :
    F.logDiff k hF (m + m') = F.logDiff k hF m + F.logDiff k hF m' := by
  have ha := F.character_ne_zero k hF m
  have hb := F.character_ne_zero k hF m'
  have e1 : (F.character k hF m * F.character k hF m')⁻¹ * F.character k hF m =
      (F.character k hF m')⁻¹ := by
    rw [mul_inv, mul_right_comm, inv_mul_cancel₀ ha, one_mul]
  have e2 : (F.character k hF m * F.character k hF m')⁻¹ * F.character k hF m' =
      (F.character k hF m)⁻¹ := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hb, mul_one]
  simp only [logDiff]
  rw [F.character_add k hF, Derivation.leibniz, smul_add, smul_smul, smul_smul, e1, e2, add_comm]

/-- The map `m ↦ dχ^m / χ^m` is additive. -/
def logDiffHom : (Fin n → ℤ) →+ KaehlerDifferential k (FF (F.toNormalVariety k hF)) :=
  AddMonoidHom.mk' (F.logDiff k hF) (F.logDiff_add k hF)

theorem logDiff_zsmul (z : ℤ) (m : Fin n → ℤ) :
    F.logDiff k hF (z • m) = (z : FF (F.toNormalVariety k hF)) • F.logDiff k hF m := by
  rw [Int.cast_smul_eq_zsmul (FF (F.toNormalVariety k hF))]
  exact map_zsmul (F.logDiffHom k hF) z m

/-- `dχ^v / χ^v = Σ_l v_l dχ^{e_l} / χ^{e_l}`. -/
theorem logDiff_eq_sum (v : Fin n → ℤ) :
    F.logDiff k hF v =
      ∑ l, ((v l : ℤ) : FF (F.toNormalVariety k hF)) • F.logDiff k hF (Pi.single l 1) := by
  have h : ∑ l, v l • (Pi.single l 1 : Fin n → ℤ) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc F.logDiff k hF v = F.logDiffHom k hF (∑ l, v l • (Pi.single l 1 : Fin n → ℤ)) :=
        (congrArg (F.logDiffHom k hF) h).symm
    _ = ∑ l, F.logDiffHom k hF (v l • (Pi.single l 1 : Fin n → ℤ)) := map_sum _ _ _
    _ = _ := Finset.sum_congr rfl fun l _ => F.logDiff_zsmul k hF (v l) _

/-! ## Log forms -/

/-- `dχ^{b₁} / χ^{b₁} ∧ ... ∧ dχ^{bₙ} / χ^{bₙ} = χ^{-Σ bᵢ} dχ^{b₁} ∧ ... ∧ dχ^{bₙ}`. -/
theorem logWedge_eq_smul (b : Fin (F.toNormalVariety k hF).dim → Fin n → ℤ) :
    F.logWedge k hF b = F.character k hF (-∑ i, b i) •
      exteriorPower.ιMulti (FF (F.toNormalVariety k hF)) (F.toNormalVariety k hF).dim
        fun i => KaehlerDifferential.D k (FF (F.toNormalVariety k hF)) (F.character k hF (b i)) := by
  rw [logWedge, AlternatingMap.map_smul_univ, Finset.prod_inv_distrib, ← F.character_sum k hF,
    ← F.character_neg k hF]

/-- **A test for a log form to be regular.** Let `P` be a prime divisor of `X_Σ`. Let `χ^{bᵢ}` be regular at `P` for each `i`, and let `g χ^{-Σ bᵢ}` be regular at `P`. Then `g dχ^{b₁} / χ^{b₁} ∧ ... ∧ dχ^{bₙ} / χ^{bₙ}` is regular at `P`. -/
theorem smul_logWedge_mem (P : PrimeDivisor (F.toNormalVariety k hF))
    (b : Fin (F.toNormalVariety k hF).dim → Fin n → ℤ) {g : FF (F.toNormalVariety k hF)}
    (hg : g ≠ 0) (hb : ∀ i, 0 ≤ ordAt (F.character k hF (b i)) P)
    (h : 0 ≤ ordAt (g * F.character k hF (-∑ i, b i)) P) :
    g • F.logWedge k hF b ∈ formLattice (stalkSubring P.1) := by
  rw [F.logWedge_eq_smul k hF, smul_smul]
  exact AddSubgroup.subset_closure
    ⟨_, (mem_stalkSubring_iff P (mul_ne_zero hg (F.character_ne_zero k hF _))).mpr h,
      fun i => F.character k hF (b i),
      fun i => (mem_stalkSubring_iff P (F.character_ne_zero k hF _)).mpr (hb i), rfl⟩

/-- Replace the vector `e_p` of the standard basis by `v`. The log form of the new basis is `v_p ω`. -/
theorem logWedge_update (p : Fin (F.toNormalVariety k hF).dim) (v : Fin n → ℤ) :
    F.logWedge k hF (Function.update (fun i => (Pi.single (F.formIndex k hF i) 1 : Fin n → ℤ)) p v) =
      ((v (F.formIndex k hF p) : ℤ) : FF (F.toNormalVariety k hF)) • F.logForm k hF := by
  have h1 : (fun i => F.logDiff k hF
      (Function.update (fun i => (Pi.single (F.formIndex k hF i) 1 : Fin n → ℤ)) p v i)) =
      Function.update (fun i => F.logDiff k hF (Pi.single (F.formIndex k hF i) 1)) p
        (∑ j, ((v (F.formIndex k hF j) : ℤ) : FF (F.toNormalVariety k hF)) •
          F.logDiff k hF (Pi.single (F.formIndex k hF j) 1)) := by
    funext i
    by_cases hi : i = p
    · rw [hi, Function.update_self, Function.update_self, F.logDiff_eq_sum k hF v]
      exact ((F.formIndex k hF).sum_comp fun l =>
        ((v l : ℤ) : FF (F.toNormalVariety k hF)) • F.logDiff k hF (Pi.single l 1)).symm
    · simp only [Function.update_of_ne hi]
  have h2 : F.logWedge k hF (Function.update (fun i => (Pi.single (F.formIndex k hF i) 1 : Fin n → ℤ)) p v) =
      exteriorPower.ιMulti (FF (F.toNormalVariety k hF)) (F.toNormalVariety k hF).dim
        (fun i => F.logDiff k hF
          (Function.update (fun i => (Pi.single (F.formIndex k hF i) 1 : Fin n → ℤ)) p v i)) := rfl
  have h3 : F.logForm k hF =
      exteriorPower.ιMulti (FF (F.toNormalVariety k hF)) (F.toNormalVariety k hF).dim
        (fun i => F.logDiff k hF (Pi.single (F.formIndex k hF i) 1)) := rfl
  rw [h2, h3]
  refine (congrArg (fun w => exteriorPower.ιMulti (FF (F.toNormalVariety k hF))
    (F.toNormalVariety k hF).dim w) h1).trans ?_
  exact AlternatingMap.map_update_sum_smul _ _ p _

/-- The basis `eᵢ - ⟨eᵢ, u⟩ m₀` for `i ≠ p`, with `m₀` at the place `p`. When `⟨m₀, u⟩ = 1`, the vectors `eᵢ - ⟨eᵢ, u⟩ m₀` lie on the hyperplane `⟨·, u⟩ = 0`. -/
def rayFamily (u m₀ : Fin n → ℤ) (p : Fin (F.toNormalVariety k hF).dim) :
    Fin (F.toNormalVariety k hF).dim → Fin n → ℤ :=
  Function.update (fun i => Pi.single (F.formIndex k hF i) 1 - u (F.formIndex k hF i) • m₀) p m₀

/-- The log form of the family `rayFamily u m₀ p` is `m₀_p ω`. -/
theorem logWedge_rayFamily (u m₀ : Fin n → ℤ) (p : Fin (F.toNormalVariety k hF).dim) :
    F.logWedge k hF (F.rayFamily k hF u m₀ p) =
      ((m₀ (F.formIndex k hF p) : ℤ) : FF (F.toNormalVariety k hF)) • F.logForm k hF := by
  have h := AlternatingMap.map_add_smul_self
    (exteriorPower.ιMulti (FF (F.toNormalVariety k hF)) (F.toNormalVariety k hF).dim)
    (fun i => F.logDiff k hF (F.rayFamily k hF u m₀ p i)) p
    (Function.update (fun i => ((u (F.formIndex k hF i) : ℤ) : FF (F.toNormalVariety k hF))) p 0)
    (Function.update_self _ _ _)
  have e : (fun i => F.logDiff k hF (F.rayFamily k hF u m₀ p i) +
      Function.update (fun i => ((u (F.formIndex k hF i) : ℤ) : FF (F.toNormalVariety k hF))) p 0
        i • F.logDiff k hF (F.rayFamily k hF u m₀ p p)) =
      fun i => F.logDiff k hF
        (Function.update (fun i => (Pi.single (F.formIndex k hF i) 1 : Fin n → ℤ)) p m₀ i) := by
    funext i
    by_cases hi : i = p
    · rw [hi]
      simp only [rayFamily, Function.update_self, zero_smul, add_zero]
    · simp only [rayFamily, Function.update_self, Function.update_of_ne hi]
      rw [← F.logDiff_zsmul k hF, ← F.logDiff_add k hF, sub_add_cancel]
  refine (h.symm.trans ?_).trans (F.logWedge_update k hF p m₀)
  exact congrArg (fun w => exteriorPower.ιMulti (FF (F.toNormalVariety k hF))
    (F.toNormalVariety k hF).dim w) e

/-- The pairing of the vectors of `rayFamily u m₀ p` with `u`, when `⟨m₀, u⟩ = 1`. -/
theorem rayFamily_dotProduct {u m₀ : Fin n → ℤ} (hm₀ : m₀ ⬝ᵥ u = 1)
    (p i : Fin (F.toNormalVariety k hF).dim) :
    F.rayFamily k hF u m₀ p i ⬝ᵥ u = if i = p then 1 else 0 := by
  by_cases hi : i = p
  · rw [if_pos hi, hi]
    simp only [rayFamily, Function.update_self, hm₀]
  · rw [if_neg hi]
    simp only [rayFamily, Function.update_of_ne hi, sub_dotProduct, single_dotProduct,
      smul_dotProduct, hm₀, one_mul, smul_eq_mul, mul_one, sub_self]

theorem sum_rayFamily_dotProduct {u m₀ : Fin n → ℤ} (hm₀ : m₀ ⬝ᵥ u = 1)
    (p : Fin (F.toNormalVariety k hF).dim) :
    (∑ i, F.rayFamily k hF u m₀ p i) ⬝ᵥ u = 1 := by
  rw [sum_dotProduct]
  simp [F.rayFamily_dotProduct k hF hm₀ p]

/-- The sum `Σ_p v_p w_p` over the indices of the top forms is `⟨v, w⟩`. -/
theorem sum_formIndex (v w : Fin n → ℤ) :
    ∑ p, ((v (F.formIndex k hF p) : ℤ) : FF (F.toNormalVariety k hF)) *
      ((w (F.formIndex k hF p) : ℤ) : FF (F.toNormalVariety k hF)) =
      ((v ⬝ᵥ w : ℤ) : FF (F.toNormalVariety k hF)) := by
  rw [dotProduct, Int.cast_sum]
  simp only [Int.cast_mul]
  exact (F.formIndex k hF).sum_comp fun l =>
    ((v l : ℤ) : FF (F.toNormalVariety k hF)) * ((w l : ℤ) : FF (F.toNormalVariety k hF))

/-- **The log form as a sum.** Let `⟨m₀, u⟩ = 1`. Then `ω = Σ_p u_p dχ^{m₁} / χ^{m₁} ∧ ... ∧ dχ^{mₙ} / χ^{mₙ}`, where `m` is the family `rayFamily u m₀ p`. -/
theorem logForm_eq_sum {u m₀ : Fin n → ℤ} (hm₀ : m₀ ⬝ᵥ u = 1) :
    F.logForm k hF = ∑ p, ((u (F.formIndex k hF p) : ℤ) : FF (F.toNormalVariety k hF)) •
      F.logWedge k hF (F.rayFamily k hF u m₀ p) := by
  simp only [F.logWedge_rayFamily k hF, smul_smul]
  rw [← Finset.sum_smul, F.sum_formIndex k hF, dotProduct_comm, hm₀, Int.cast_one, one_smul]

/-! ## The coefficient maps along `D_ρ` -/

/-- The derivations `∂_{e_l}` for `l ≠ p`, and `(χ^{m₀})⁻¹ ∂ᵤ` at the place `p`. -/
def rayDerivs (u m₀ : Fin n → ℤ) (p l : Fin (F.toNormalVariety k hF).dim) :
    Derivation k (FF (F.toNormalVariety k hF)) (FF (F.toNormalVariety k hF)) :=
  (Pi.mulSingle p (F.character k hF m₀)⁻¹ :
      Fin (F.toNormalVariety k hF).dim → FF (F.toNormalVariety k hF)) l •
    F.logDeriv k hF (Function.update (fun i => (Pi.single (F.formIndex k hF i) 1 : Fin n → ℤ)) p u l)

/-- The coefficient map of `rayDerivs u m₀ p` sends `ω` to `u_p / χ^{m₀}`. -/
theorem wedgeCoeff_rayDerivs_logForm (u m₀ : Fin n → ℤ) (p : Fin (F.toNormalVariety k hF).dim) :
    wedgeCoeff (F.rayDerivs k hF u m₀ p) (F.logForm k hF) =
      (F.character k hF m₀)⁻¹ * ((u (F.formIndex k hF p) : ℤ) : FF (F.toNormalVariety k hF)) := by
  have h0 : wedgeCoeff (F.rayDerivs k hF u m₀ p) (F.logForm k hF) =
      (Matrix.of fun r l => (F.rayDerivs k hF u m₀ p l).liftKaehlerDifferential
        (F.logDiff k hF (Pi.single (F.formIndex k hF r) 1))).det :=
    wedgeCoeff_ιMulti _ fun r => F.logDiff k hF (Pi.single (F.formIndex k hF r) 1)
  have hA : ∀ r l, (Pi.single (F.formIndex k hF r) 1 : Fin n → ℤ) ⬝ᵥ
      Function.update (fun i => (Pi.single (F.formIndex k hF i) 1 : Fin n → ℤ)) p u l =
      Matrix.updateCol (1 : Matrix (Fin (F.toNormalVariety k hF).dim)
        (Fin (F.toNormalVariety k hF).dim) ℤ) p (fun r => u (F.formIndex k hF r)) r l := by
    intro r l
    rw [single_dotProduct, one_mul, Matrix.updateCol_apply]
    by_cases hl : l = p
    · rw [if_pos hl, hl, Function.update_self]
    · rw [if_neg hl]
      simp only [Function.update_of_ne hl, Pi.single_apply, Matrix.one_apply,
        (F.formIndex k hF).injective.eq_iff]
  have hM : (Matrix.of fun r l => (F.rayDerivs k hF u m₀ p l).liftKaehlerDifferential
      (F.logDiff k hF (Pi.single (F.formIndex k hF r) 1))) =
      ((Matrix.updateCol (1 : Matrix (Fin (F.toNormalVariety k hF).dim)
        (Fin (F.toNormalVariety k hF).dim) ℤ) p fun r => u (F.formIndex k hF r)).map
          fun x => (x : FF (F.toNormalVariety k hF))) *
        Matrix.diagonal (Pi.mulSingle p (F.character k hF m₀)⁻¹ :
          Fin (F.toNormalVariety k hF).dim → FF (F.toNormalVariety k hF)) := by
    ext r l
    rw [Matrix.mul_diagonal, Matrix.map_apply, Matrix.of_apply, ← hA, logDiff, map_smul,
      Derivation.liftKaehlerDifferential_comp_D, rayDerivs, Derivation.smul_apply,
      logDeriv_character, smul_eq_mul, smul_eq_mul]
    exact inv_mul_mul_mul_cancel (F.character_ne_zero k hF _) _ _
  rw [h0, hM, Matrix.det_mul, ← Int.cast_det, Matrix.det_updateCol_one, Matrix.det_diagonal,
    Finset.prod_pi_mulSingle', if_pos (Finset.mem_univ p), mul_comm]

/-! ## The derivations keep the stalks -/

/-- **The derivations keep the stalks at the torus.** Let `y` be a point of the torus. Let `δ` be a derivation of `k(X_Σ)` that sends the image of `k[M]` into itself. Then `δ` sends the stalk of `X_Σ` at `y` into itself, since this stalk is a localization of `k[M]`. -/
theorem map_mem_stalkSubring_torusPoint (y : affineToric k (⊥ : PointedCone ℝ (NR n)))
    (δ : Derivation k (FF (F.toNormalVariety k hF)) (FF (F.toNormalVariety k hF)))
    (hδ : ∀ a, ∃ b, F.torusFun k hF b = δ (F.torusFun k hF a)) {g : FF (F.toNormalVariety k hF)}
    (hg : g ∈ stalkSubring (F.torusPoint k hF y)) :
    δ g ∈ stalkSubring (F.torusPoint k hF y) := by
  haveI := PrimeSpectrum.isPrime
    (R := AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))) y
  letI : Algebra (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))))
      ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.torusPoint k hF y)) :=
    (F.torusStalkHom k hF y).toAlgebra
  haveI : IsLocalization.AtPrime
      ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.torusPoint k hF y)) y.asIdeal :=
    F.isLocalization_torusStalkHom k hF y
  haveI : IsScalarTower (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))))
      ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.torusPoint k hF y))
      (FF (F.toNormalVariety k hF)) :=
    IsScalarTower.of_algebraMap_eq fun a => F.torusFun_eq_algebraMap k hF y a
  refine Derivation.map_mem_range_of_isLocalization
    (S := (F.toNormalVariety k hF).toScheme.presheaf.stalk (F.torusPoint k hF y))
    y.asIdeal.primeCompl δ (fun a => ?_) hg
  obtain ⟨b, hb⟩ := hδ a
  exact RingHom.mem_range.mpr ⟨b, hb⟩

/-- An element of `k[S_ρ]` as a rational function on `X_Σ`, through the stalk at `D_ρ`, is its image in `k[M]` as a rational function. -/
theorem algebraMap_rayStalkHom (ρ : F.Ray) (a : AddMonoidAlgebra k (dualMonoid ρ.1)) :
    algebraMap ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.rayDivisor k hF ρ).1)
      (FF (F.toNormalVariety k hF)) (F.rayStalkHom k ρ a) =
      F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ ρ.1) a) := by
  have := F.isIntegral_toricVariety k hF
  have e0 : F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ ρ.1) a) =
      (functionFieldEquivOfIsOpenImmersion (F.toricChart k (F.torusCone hF))).symm
        (torusFF k (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ ρ.1) a)) := rfl
  refine Eq.trans ?_ e0.symm
  let y : affineToric k ρ.1 := orbitPoint k (F.isFaceOf_latticeCone_generator ρ).le
  have h0 : stalkRingEquivOfIsOpenImmersion (F.toricChart k (F.rayCone ρ)) y
      (F.rayStalkHom k ρ a) =
      (affineToric k ρ.1).presheaf.germ ⊤ y _root_.trivial ((Scheme.ΓSpecIso (CommRingCat.of
        (AddMonoidAlgebra k (dualMonoid ρ.1)))).inv.hom a) :=
    RingEquiv.apply_symm_apply _ _
  have h1 : functionFieldEquivOfIsOpenImmersion (F.toricChart k (F.rayCone ρ))
      (algebraMap ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.rayDivisor k hF ρ).1)
        (FF (F.toNormalVariety k hF)) (F.rayStalkHom k ρ a)) =
      (affineToric k (F.rayCone ρ).1).presheaf.germ ⊤ (genericPoint (affineToric k (F.rayCone ρ).1))
        _root_.trivial ((Scheme.ΓSpecIso (CommRingCat.of
          (AddMonoidAlgebra k (dualMonoid (F.rayCone ρ).1)))).inv.hom a) := by
    refine (functionFieldEquivOfIsOpenImmersion_algebraMap (F.toricChart k (F.rayCone ρ)) y
      (F.rayStalkHom k ρ a)).trans ?_
    rw [h0]
    have : Nonempty (⊤ : (affineToric k ρ.1).Opens) := ⟨⟨y, _root_.trivial⟩⟩
    exact Scheme.algebraMap_germ_eq_germToFunctionField _ (U := ⊤) _root_.trivial _
  have h3 : (affineToricMap k (σ := (F.rayCone ρ).1) (τ := (F.torusCone hF).1) bot_le).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of
        (AddMonoidAlgebra k (dualMonoid (F.rayCone ρ).1)))).inv.hom a) =
      (Scheme.ΓSpecIso (CommRingCat.of
        (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))))).inv.hom
        (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ ρ.1) a) := by
    have h2 := congrArg (fun φ => φ.hom a)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (dualMonoidMap k
        (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ ρ.1))))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h2
    exact h2.symm
  have : IsOpenImmersion
      (affineToricMap k (σ := (F.rayCone ρ).1) (τ := (F.torusCone hF).1) bot_le) :=
    isOpenImmersion_affineToricMap k (F.rational _ (F.rays_subset ρ.2))
      (F.isFaceOf_of_le_of_mem (F.rays_subset ρ.2) (F.torusCone hF).2 bot_le) bot_le
  apply (functionFieldEquivOfIsOpenImmersion (F.toricChart k (F.torusCone hF))).injective
  refine (functionFieldEquivOfIsOpenImmersion_congr _
    (F.affineToricMap_toricChart k (τ := F.torusCone hF) (σ := F.rayCone ρ) bot_le).symm _).trans ?_
  refine (functionFieldEquivOfIsOpenImmersion_comp _ _ _).trans ?_
  refine (congrArg (functionFieldEquivOfIsOpenImmersion
    (affineToricMap k (σ := (F.rayCone ρ).1) (τ := (F.torusCone hF).1) bot_le)) h1).trans ?_
  refine (functionFieldEquivOfIsOpenImmersion_germ_top _ _).trans ?_
  refine (congrArg (fun s => (affineToric k (⊥ : PointedCone ℝ (NR n))).presheaf.germ ⊤
    (genericPoint (affineToric k (⊥ : PointedCone ℝ (NR n)))) _root_.trivial s) h3).trans ?_
  exact (RingEquiv.apply_symm_apply _ _).symm

/-- **The derivations keep the stalk at `D_ρ`.** Let `δ` be a derivation of `k(X_Σ)` that sends the image of `k[S_ρ]` into itself. Then `δ` sends the stalk of `X_Σ` at `D_ρ` into itself, since this stalk is a localization of `k[S_ρ]`. -/
theorem map_mem_stalkSubring_rayDivisor (ρ : F.Ray)
    (δ : Derivation k (FF (F.toNormalVariety k hF)) (FF (F.toNormalVariety k hF)))
    (hδ : ∀ a : AddMonoidAlgebra k (dualMonoid ρ.1), ∃ b : AddMonoidAlgebra k (dualMonoid ρ.1),
      F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ ρ.1) b) =
        δ (F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ ρ.1) a)))
    {g : FF (F.toNormalVariety k hF)} (hg : g ∈ stalkSubring (F.rayDivisor k hF ρ).1) :
    δ g ∈ stalkSubring (F.rayDivisor k hF ρ).1 := by
  letI : Algebra (AddMonoidAlgebra k (dualMonoid ρ.1))
      ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.rayDivisor k hF ρ).1) :=
    (F.rayStalkHom k ρ).toAlgebra
  letI : Algebra (AddMonoidAlgebra k (dualMonoid ρ.1)) (FF (F.toNormalVariety k hF)) :=
    ((algebraMap ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.rayDivisor k hF ρ).1)
      (FF (F.toNormalVariety k hF))).comp (F.rayStalkHom k ρ)).toAlgebra
  haveI : IsScalarTower (AddMonoidAlgebra k (dualMonoid ρ.1))
      ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.rayDivisor k hF ρ).1)
      (FF (F.toNormalVariety k hF)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalization.AtPrime
      ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.rayDivisor k hF ρ).1)
      (orbitIdeal k (F.isFaceOf_latticeCone_generator ρ).le) :=
    F.isLocalization_rayStalkHom k ρ
  refine Derivation.map_mem_range_of_isLocalization
    (S := (F.toNormalVariety k hF).toScheme.presheaf.stalk (F.rayDivisor k hF ρ).1)
    (orbitIdeal k (F.isFaceOf_latticeCone_generator ρ).le).primeCompl δ (fun a => ?_) hg
  obtain ⟨b, hb⟩ := hδ a
  refine RingHom.mem_range.mpr ⟨b, ?_⟩
  have e : ∀ c, algebraMap (AddMonoidAlgebra k (dualMonoid ρ.1)) (FF (F.toNormalVariety k hF)) c =
      F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ ρ.1) c) :=
    F.algebraMap_rayStalkHom k hF ρ
  rw [e, e]
  exact hb

/-- The derivation `∂ᵥ` sends the image of `k[S_ρ]` into itself. -/
theorem exists_logDeriv_ray (ρ : F.Ray) (v : Fin n → ℤ) (a : AddMonoidAlgebra k (dualMonoid ρ.1)) :
    ∃ b : AddMonoidAlgebra k (dualMonoid ρ.1),
      F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ ρ.1) b) =
        F.logDeriv k hF v
          (F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ ρ.1) a)) :=
  ⟨weightDeriv k ρ.1 v a, by rw [F.logDeriv_torusFun k hF, weightDeriv_dualMonoidMap]⟩

/-- Let `⟨m₀, u_ρ⟩ = 1`. The derivation `(χ^{m₀})⁻¹ ∂_{u_ρ}` sends the image of `k[S_ρ]` into itself. It sends `χ^m` to `⟨m, u_ρ⟩ χ^{m - m₀}`, and `m - m₀ ∈ S_ρ` when `⟨m, u_ρ⟩ ≥ 1`. -/
theorem exists_rayDeriv (ρ : F.Ray) {m₀ : Fin n → ℤ} (hm₀ : m₀ ⬝ᵥ F.generator ρ = 1)
    (a : AddMonoidAlgebra k (dualMonoid ρ.1)) :
    ∃ b : AddMonoidAlgebra k (dualMonoid ρ.1),
      F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ ρ.1) b) =
        ((F.character k hF m₀)⁻¹ • F.logDeriv k hF (F.generator ρ))
          (F.torusFun k hF (dualMonoidMap k (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ ρ.1) a)) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp only [map_zero]⟩
  | add a a' ha ha' =>
    obtain ⟨b, hb⟩ := ha
    obtain ⟨b', hb'⟩ := ha'
    exact ⟨b + b', by simp only [map_add, hb, hb']⟩
  | single m c =>
    have hmS := (F.mem_dualMonoid_ray_iff ρ m).mp m.2
    simp only [dualMonoidMap_single, Derivation.smul_apply, F.logDeriv_torusFun k hF,
      weightDeriv_single, AddSubmonoid.coe_inclusion, smul_eq_mul]
    by_cases hm : (m : Fin n → ℤ) ⬝ᵥ F.generator ρ = 0
    · refine ⟨0, ?_⟩
      simp [hm]
    · have h1 : (m : Fin n → ℤ) - m₀ ∈ dualMonoid ρ.1 :=
        (F.mem_dualMonoid_ray_iff ρ _).mpr (by
          rw [sub_dotProduct, hm₀]
          omega)
      have e : (⟨-m₀, mem_dualMonoid_bot (-m₀)⟩ : dualMonoid (⊥ : PointedCone ℝ (NR n))) +
          AddSubmonoid.inclusion (dualMonoid_anti (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ ρ.1)) m =
          AddSubmonoid.inclusion (dualMonoid_anti (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ ρ.1))
            ⟨_, h1⟩ :=
        Subtype.ext (sub_eq_neg_add (m : Fin n → ℤ) m₀).symm
      refine ⟨single ⟨_, h1⟩ ((((m : Fin n → ℤ) ⬝ᵥ F.generator ρ : ℤ) : k) * c), ?_⟩
      rw [dualMonoidMap_single, ← F.character_neg k hF, ← F.torusFun_single k hF,
        ← map_mul (F.torusFun k hF), single_mul_single, one_mul]
      exact congrArg (fun x => F.torusFun k hF
        (single x ((((m : Fin n → ℤ) ⬝ᵥ F.generator ρ : ℤ) : k) * c))) e.symm

/-! ## The divisor of the log form -/

/-- **The log form at a prime divisor that meets the torus.** Let the generic point of `P` lie in the torus. Then `g ω` is regular at `P` if and only if `g` is regular at `P`. -/
theorem smul_logForm_mem_iff_of_torus (P : PrimeDivisor (F.toNormalVariety k hF))
    (hP : ∃ y, F.torusPoint k hF y = P.1) {g : FF (F.toNormalVariety k hF)} (hg : g ≠ 0) :
    g • F.logForm k hF ∈ formLattice (stalkSubring P.1) ↔ 0 ≤ ordAt g P := by
  obtain ⟨y, hy⟩ := hP
  constructor
  · intro h
    have hδ : ∀ l, ∀ x ∈ stalkSubring P.1,
        F.logDeriv k hF (Pi.single (F.formIndex k hF l) 1) x ∈ stalkSubring P.1 := by
      intro l x hx
      rw [← hy] at hx ⊢
      exact F.map_mem_stalkSubring_torusPoint k hF y
        (F.logDeriv k hF (Pi.single (F.formIndex k hF l) 1))
        (fun b => ⟨_, (F.logDeriv_torusFun k hF _ b).symm⟩) hx
    have hmem := wedgeCoeff_mem (fun l => F.logDeriv k hF (Pi.single (F.formIndex k hF l) 1)) hδ h
    have e : wedgeCoeff (fun l => F.logDeriv k hF (Pi.single (F.formIndex k hF l) 1))
        (g • F.logForm k hF) = g :=
      F.logCoeff_smul_logForm k hF g
    rw [e] at hmem
    exact (mem_stalkSubring_iff P hg).mp hmem
  · intro h
    have hb : ∀ i, 0 ≤ ordAt (F.character k hF (Pi.single (F.formIndex k hF i) 1)) P := fun i =>
      le_of_eq (F.ordAt_character_of_mem_torus k hF P ⟨y, hy⟩ _).symm
    refine F.smul_logWedge_mem k hF P (fun i => Pi.single (F.formIndex k hF i) 1) hg hb ?_
    rw [ordAt_mul_of_ne_zero hg (F.character_ne_zero k hF _),
      F.ordAt_character_of_mem_torus k hF P ⟨y, hy⟩, add_zero]
    exact h

/-- **The log form along `D_ρ`.** The form `g ω` is regular at `D_ρ` if and only if `ord_{D_ρ} g ≥ 1`. So `ω` has a simple pole along `D_ρ`. -/
theorem smul_logForm_mem_iff_rayDivisor (ρ : F.Ray) {g : FF (F.toNormalVariety k hF)}
    (hg : g ≠ 0) :
    g • F.logForm k hF ∈ formLattice (stalkSubring (F.rayDivisor k hF ρ).1) ↔
      1 ≤ ordAt g (F.rayDivisor k hF ρ) := by
  obtain ⟨m₀, hm₀⟩ := (F.isPrimitive_generator ρ).exists_dotProduct_eq_one
  have hχ := F.character_ne_zero k hF m₀
  constructor
  · intro h
    have hδ : ∀ p l, ∀ x ∈ stalkSubring (F.rayDivisor k hF ρ).1,
        F.rayDerivs k hF (F.generator ρ) m₀ p l x ∈ stalkSubring (F.rayDivisor k hF ρ).1 := by
      intro p l x hx
      by_cases hl : l = p
      · rw [hl, rayDerivs, Pi.mulSingle_eq_same, Function.update_self]
        exact F.map_mem_stalkSubring_rayDivisor k hF ρ
          ((F.character k hF m₀)⁻¹ • F.logDeriv k hF (F.generator ρ))
          (F.exists_rayDeriv k hF ρ hm₀) hx
      · rw [rayDerivs, Pi.mulSingle_eq_of_ne hl, one_smul, Function.update_of_ne hl]
        exact F.map_mem_stalkSubring_rayDivisor k hF ρ
          (F.logDeriv k hF (Pi.single (F.formIndex k hF l) 1))
          (F.exists_logDeriv_ray k hF ρ _) hx
    have key : g * (F.character k hF m₀)⁻¹ =
        ∑ p, ((m₀ (F.formIndex k hF p) : ℤ) : FF (F.toNormalVariety k hF)) *
          wedgeCoeff (F.rayDerivs k hF (F.generator ρ) m₀ p) (g • F.logForm k hF) := by
      simp only [map_smul, F.wedgeCoeff_rayDerivs_logForm k hF, smul_eq_mul]
      calc g * (F.character k hF m₀)⁻¹ = g * (F.character k hF m₀)⁻¹ *
            ((m₀ ⬝ᵥ F.generator ρ : ℤ) : FF (F.toNormalVariety k hF)) := by
            rw [hm₀, Int.cast_one, mul_one]
        _ = _ := by
          rw [← F.sum_formIndex k hF, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
    have hmem : g * (F.character k hF m₀)⁻¹ ∈ stalkSubring (F.rayDivisor k hF ρ).1 := by
      rw [key]
      exact Subring.sum_mem _ fun p _ => mul_mem (intCast_mem _ _)
        (wedgeCoeff_mem (F.rayDerivs k hF (F.generator ρ) m₀ p) (hδ p) h)
    have h1 := (mem_stalkSubring_iff (F.rayDivisor k hF ρ)
      (mul_ne_zero hg (inv_ne_zero hχ))).mp hmem
    rw [ordAt_mul_of_ne_zero hg (inv_ne_zero hχ), ordAt_inv hχ, F.ordAt_character k hF, hm₀]
      at h1
    omega
  · intro h
    rw [F.logForm_eq_sum k hF hm₀, Finset.smul_sum]
    refine sum_mem fun p _ => ?_
    have e : g • (((F.generator ρ (F.formIndex k hF p) : ℤ) : FF (F.toNormalVariety k hF)) •
        F.logWedge k hF (F.rayFamily k hF (F.generator ρ) m₀ p)) =
        F.generator ρ (F.formIndex k hF p) •
          (g • F.logWedge k hF (F.rayFamily k hF (F.generator ρ) m₀ p)) := by
      rw [smul_comm g]
      first
      | exact Int.cast_smul_eq_zsmul _ _ _
      | exact (zsmul_eq_smul_cast _ _ _).symm
      | norm_cast
    refine (congrArg (· ∈ formLattice (stalkSubring (F.rayDivisor k hF ρ).1)) e).mpr ?_
    refine zsmul_mem (F.smul_logWedge_mem k hF (F.rayDivisor k hF ρ)
      (F.rayFamily k hF (F.generator ρ) m₀ p) hg (fun i => ?_) ?_) _
    · rw [F.ordAt_character k hF, F.rayFamily_dotProduct k hF hm₀]
      split_ifs <;> omega
    · rw [ordAt_mul_of_ne_zero hg (F.character_ne_zero k hF _), F.ordAt_character k hF,
        neg_dotProduct, F.sum_rayFamily_dotProduct k hF hm₀]
      omega

/-- The torus-invariant divisor `-Σ_ρ D_ρ`. -/
def canonicalTDivisor : F.TDivisor ℤ :=
  Finsupp.equivFunOnFinite.symm fun _ => -1

theorem canonicalTDivisor_apply (ρ : F.Ray) : F.canonicalTDivisor ρ = -1 :=
  rfl

/-- **The divisor of the log form is `-Σ_ρ D_ρ`** (Cox, Little and Schenck, Theorem 8.2.3). On the toric variety of a fan with a cone, the form `ω = dχ^{e₁} / χ^{e₁} ∧ ... ∧ dχ^{eₙ} / χ^{eₙ}` has a simple pole along each divisor `D_ρ`, and no zero or pole elsewhere. -/
theorem isDivOfForm_logForm :
    IsDivOfForm (F.toDivisor k hF F.canonicalTDivisor) (F.logForm k hF) := by
  refine ⟨F.logForm_ne_zero k hF, fun P g hg => ?_⟩
  rcases F.exists_torusPoint_or_eq_rayDivisor k hF P with hP | ⟨ρ, rfl⟩
  · have h0 : F.toDivisor k hF F.canonicalTDivisor P = 0 :=
      F.toDivisor_of_forall_ne k hF _ P fun ρ h => by
        obtain ⟨y, hy⟩ := hP
        exact F.torusPoint_ne_rayDivisor k hF ρ y (by rw [hy, h])
    rw [h0, neg_zero]
    exact F.smul_logForm_mem_iff_of_torus k hF P hP hg
  · rw [F.toDivisor_rayDivisor k hF, canonicalTDivisor_apply, neg_neg]
    exact F.smul_logForm_mem_iff_rayDivisor k hF ρ hg

/-- **The canonical divisor of a toric variety** (Cox, Little and Schenck, Theorem 8.2.3). On the toric variety `X_Σ` of a fan with a cone, `K_{X_Σ} = -Σ_ρ D_ρ` is a canonical divisor. It is the divisor of the log form `ω`. -/
def canonicalDivisor : CanonicalDivisor (F.toNormalVariety k hF) :=
  ⟨_, _, F.isDivOfForm_logForm k hF⟩

end MinimalModel.Toric.Fan
