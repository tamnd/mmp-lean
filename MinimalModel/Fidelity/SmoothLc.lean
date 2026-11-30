/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.AffineSpaceDivisors
import MinimalModel.ForMathlib.IntegerRelation

/-!
# A criterion for the log discrepancies of a pair with zero boundary

Let `P` be a pair with zero boundary on `X`, and let `x` be a point of `X`. This file gives two local conditions at `x`.

* `CanonicalDivisor.IsGeneratedAt`: near `x`, the form of the canonical divisor is `u • da₁ ∧ ... ∧ daₙ`, with `aᵢ` in the stalk at `x`, and the canonical divisor is the divisor of `u` on the prime divisors through `x`. On a smooth variety, this is true with a regular system of parameters at `x`.
* `IsHartogsAt`: a rational function with no pole along the prime divisors through `x` is in the stalk at `x`. This is true on a normal variety. This file proves it on the affine space (`AffSpace.isHartogsAt`), and in general it uses it as a hypothesis.

If these conditions hold at each point, then each log discrepancy of `P` is at least one (`Pair.one_le_of_logDiscrepancyIs`). So the pair is klt, lc and canonical.

## The proof

Let `v` be a valuation with centre `x`, and write `K + Δ = Σ rᵢ div(hᵢ)` near `x`, with `v hᵢ = exp (-eᵢ)`. Let `v u = exp (-e)`.

* The form `u⁻¹ • ω = da₁ ∧ ... ∧ daₙ` is regular on the valuation ring, so the order `m` of `ω` along `v` is at least `e`.
* Let `z` be integers with `Σ zᵢ ord_Q(hᵢ) + z₀ ord_Q(u) = 0` for each prime divisor `Q` through `x`. Then `f = Π hᵢ^zᵢ · u^z₀` has no zero and no pole along these `Q`, so `f` and `f⁻¹` are in the stalk at `x`. Thus `v f = 1`, and `Σ zᵢ eᵢ + z₀ e = 0`. The real vector `(rᵢ, -1)` is a solution of the same equations, so `Σ rᵢ eᵢ - e = 0` (`Int.dotProduct_eq_zero_of_forall`).
* So the log discrepancy is `1 + m - Σ rᵢ eᵢ = 1 + m - e ≥ 1`.
-/

universe u

open AlgebraicGeometry

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

/-- The canonical divisor `K` is generated at `x` by a regular form: the form of `K` is `u • da₁ ∧ ... ∧ daₙ` with `aᵢ` in the stalk at `x`, and `K` is the divisor of `u` on the prime divisors through `x`. -/
def CanonicalDivisor.IsGeneratedAt (K : CanonicalDivisor X) (x : X.toScheme) : Prop :=
  ∃ u : FF X, u ≠ 0 ∧ ∃ a : Fin X.dim → FF X, (∀ i, a i ∈ stalkSubring x) ∧
    K.ω = u • exteriorPower.ιMulti (FF X) X.dim (fun i => KaehlerDifferential.D k (FF X) (a i)) ∧
    ∀ Q : PrimeDivisor X, Q.1 ⤳ x → K.K Q = ordAt u Q

/-- The Hartogs property at `x`: a nonzero rational function with no pole along the prime divisors through `x` is in the stalk at `x`. -/
def IsHartogsAt (x : X.toScheme) : Prop :=
  ∀ f : FF X, f ≠ 0 → (∀ Q : PrimeDivisor X, Q.1 ⤳ x → 0 ≤ ordAt f Q) → f ∈ stalkSubring x

/-- The order of a finite product of powers. -/
theorem ordAt_prod_zpow {ι : Type*} (s : Finset ι) {g : ι → FF X} (hg : ∀ i, g i ≠ 0) (z : ι → ℤ)
    (Q : PrimeDivisor X) : ordAt (∏ i ∈ s, g i ^ z i) Q = ∑ i ∈ s, z i * ordAt (g i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ordAt_one]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ordAt_mul (zpow_ne_zero _ (hg j))
      (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hg i)), ordAt_zpow (hg j), ih]

/-- A finite product of `exp`. -/
theorem WithZero.prod_exp {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    ∏ i ∈ s, WithZero.exp (a i) = WithZero.exp (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, WithZero.exp_add]

/-- A nonzero rational function with no zero and no pole along the prime divisors through `x` has valuation one for a valuation with centre `x`, when the Hartogs property holds at `x`. -/
theorem IsCentre.valuation_eq_one {v : Valuation (FF X) VZ} {x : X.toScheme} (hx : IsCentre v x)
    (hH : IsHartogsAt x) {f : FF X} (hf : f ≠ 0)
    (hord : ∀ Q : PrimeDivisor X, Q.1 ⤳ x → ordAt f Q = 0) : v f = 1 := by
  have hle : ∀ g : FF X, g ∈ stalkSubring x → v g ≤ 1 := fun g hg => by
    obtain ⟨s, rfl⟩ := RingHom.mem_range.mp hg
    exact hx.1 s
  have h1 := hle f (hH f hf fun Q hQ => (hord Q hQ).ge)
  have h2 := hle f⁻¹ (hH f⁻¹ (inv_ne_zero hf) fun Q hQ => by
    rw [← zpow_neg_one, ordAt_zpow hf, hord Q hQ, mul_zero])
  rw [map_inv₀] at h2
  have hv0 : v f ≠ 0 := (Valuation.ne_zero_iff v).mpr hf
  exact le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.mpr hv0)).mp h2)

/-- Let `x` be the centre of `v`, and let the form `ω` be `u • da₁ ∧ ... ∧ daₙ` with `aᵢ` in the stalk at `x`. If the order of `ω` along `v` is `m`, then `v u⁻¹ ≤ exp m`. -/
theorem IsCentre.valuation_inv_le_of_formOrd {v : Valuation (FF X) VZ} {x : X.toScheme}
    (hx : IsCentre v x) {u : FF X} (hu0 : u ≠ 0) {a : Fin X.dim → FF X}
    (ha : ∀ i, a i ∈ stalkSubring x) {ω : TopForm X}
    (hω : ω = u • exteriorPower.ιMulti (FF X) X.dim (fun i => KaehlerDifferential.D k (FF X) (a i)))
    {m : ℤ} (hm : FormOrd v ω m) : v u⁻¹ ≤ WithZero.exp m := by
  refine (hm u⁻¹ (inv_ne_zero hu0)).mp ?_
  rw [hω, smul_smul, inv_mul_cancel₀ hu0, one_smul]
  refine AddSubgroup.subset_closure ⟨1, v.integer.one_mem, a, fun i => ?_, (one_smul _ _).symm⟩
  obtain ⟨s, hs⟩ := RingHom.mem_range.mp (ha i)
  rw [Valuation.mem_integer_iff, ← hs]
  exact hx.1 s

/-- Let `x` be the centre of `v`, with the Hartogs property at `x`, and let `gₒ` be nonzero rational functions with `v gₒ = exp (-εₒ)`. Let `w` be a real solution of the equations `Σ ord_Q(gₒ) wₒ = 0`, one for each prime divisor `Q` through `x`. Then `Σ εₒ wₒ = 0`. -/
theorem IsCentre.sum_mul_eq_zero {v : Valuation (FF X) VZ} {x : X.toScheme} (hx : IsCentre v x)
    (hH : IsHartogsAt x) {ι : Type*} [Fintype ι] {g : ι → FF X} (hg0 : ∀ o, g o ≠ 0) {ε : ι → ℤ}
    (hgv : ∀ o, v (g o) = WithZero.exp (-(ε o))) {w : ι → ℝ}
    (hw : ∀ Q : PrimeDivisor X, Q.1 ⤳ x → ∑ o, (ordAt (g o) Q : ℝ) * w o = 0) :
    ∑ o, (ε o : ℝ) * w o = 0 := by
  refine Int.dotProduct_eq_zero_of_forall (fun (Q : {Q : PrimeDivisor X // Q.1 ⤳ x}) o =>
    ordAt (g o) Q.1) ε (fun z hz => ?_) w fun Q => hw Q.1 Q.2
  have hf0 : (∏ o, g o ^ z o) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun o _ => zpow_ne_zero _ (hg0 o)
  have hv1 := hx.valuation_eq_one hH hf0 fun Q hQ => by
    rw [ordAt_prod_zpow _ hg0, ← hz ⟨Q, hQ⟩]
    exact Finset.sum_congr rfl fun o _ => mul_comm _ _
  rw [map_prod] at hv1
  simp only [map_zpow₀, hgv, ← WithZero.exp_zsmul, WithZero.prod_exp, WithZero.exp_eq_one,
    smul_eq_mul] at hv1
  rw [← neg_eq_zero, ← hv1, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun o _ => by ring

/-- The log discrepancy of a pair with zero boundary is at least one, when the canonical divisor is generated by a regular form at each point and the Hartogs property holds at each point. -/
theorem Pair.one_le_of_logDiscrepancyIs (P : Pair X) (hΔ : P.Δ = 0)
    (hK : ∀ x, P.K.IsGeneratedAt x) (hH : ∀ x : X.toScheme, IsHartogsAt x)
    {v : Valuation (FF X) VZ} {A : ℝ} (hA : LogDiscrepancyIs P v A) : 1 ≤ A := by
  obtain ⟨x, hx, U, hxU, N, r, h, e, m, hhe, hm, hKΔ, hAeq⟩ := hA
  obtain ⟨u, hu0, a, ha, hω, huK⟩ := hK x
  have hvu : v u ≠ 0 := (Valuation.ne_zero_iff v).mpr hu0
  obtain ⟨eu, heu⟩ : ∃ eu : ℤ, v u = WithZero.exp (-eu) :=
    ⟨-WithZero.log (v u), by rw [neg_neg, WithZero.exp_log hvu]⟩
  -- The order `m` of the form is at least `eu`.
  have hm_ge : eu ≤ m := by
    have := hx.valuation_inv_le_of_formOrd hu0 ha hω hm
    rwa [map_inv₀, heu, ← WithZero.exp_neg, neg_neg, WithZero.exp_le_exp] at this
  have hh0 : ∀ i, h i ≠ 0 := fun i hi => by
    have := hhe i
    rw [hi, map_zero] at this
    exact WithZero.exp_ne_zero this.symm
  -- The functions `u` and `hᵢ`, indexed by `Option (Fin N)`.
  have hsum := hx.sum_mul_eq_zero (hH x) (ι := Option (Fin N)) (g := fun o => o.elim u h)
    (fun o => by cases o with | none => exact hu0 | some i => exact hh0 i)
    (ε := fun o => o.elim eu e)
    (fun o => by cases o with | none => exact heu | some i => exact hhe i)
    (w := fun o => o.elim (-1) r) fun Q hQ => by
      have hK' := hKΔ Q (hQ.mem_open U.isOpen hxU)
      simp only [Pair.KΔ, hΔ, add_zero, Divisor.toReal, Finsupp.mapRange_apply, huK Q hQ] at hK'
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some]
      rw [hK', Finset.sum_congr rfl fun i _ => mul_comm (r i) (ordAt (h i) Q : ℝ)]
      ring
  rw [Fintype.sum_option] at hsum
  simp only [Option.elim_none, Option.elim_some] at hsum
  have hsum' : ∑ i, r i * (e i : ℝ) = eu := by
    rw [← sub_eq_zero, ← hsum]
    rw [Finset.sum_congr rfl fun i _ => mul_comm (r i) (e i : ℝ)]
    ring
  have hle : (eu : ℝ) ≤ m := by exact_mod_cast hm_ge
  rw [hAeq, hsum']
  linarith

/-- The affine space has the Hartogs property at each point. -/
theorem AffSpace.isHartogsAt (n : ℕ) (y : (affineSpace k n).toScheme) : IsHartogsAt y :=
  fun _ _ h => AffSpace.mem_stalkSubring_of_forall y fun Q hQ _ => h Q hQ

/-- A pair with zero boundary is canonical when the canonical divisor is generated by a regular form at each point and the Hartogs property holds at each point. -/
theorem Pair.isCanonical_of_generatedAt (P : Pair X) (hΔ : P.Δ = 0)
    (hK : ∀ x, P.K.IsGeneratedAt x) (hH : ∀ x : X.toScheme, IsHartogsAt x) : IsCanonical P :=
  fun _ _ _ _ hA => P.one_le_of_logDiscrepancyIs hΔ hK hH hA

/-- A pair with zero boundary is klt when the canonical divisor is generated by a regular form at each point and the Hartogs property holds at each point. -/
theorem Pair.isKlt_of_generatedAt (P : Pair X) (hΔ : P.Δ = 0)
    (hK : ∀ x, P.K.IsGeneratedAt x) (hH : ∀ x : X.toScheme, IsHartogsAt x) : IsKlt P :=
  ⟨fun Q => by simp [hΔ], fun _ _ _ hA => one_pos.trans_le (P.one_le_of_logDiscrepancyIs hΔ hK hH hA)⟩

/-- A pair with zero boundary is lc when the canonical divisor is generated by a regular form at each point and the Hartogs property holds at each point. -/
theorem Pair.isLc_of_generatedAt (P : Pair X) (hΔ : P.Δ = 0)
    (hK : ∀ x, P.K.IsGeneratedAt x) (hH : ∀ x : X.toScheme, IsHartogsAt x) : IsLc P :=
  ⟨fun Q => by simp [hΔ], fun _ _ _ hA => zero_le_one.trans (P.one_le_of_logDiscrepancyIs hΔ hK hH hA)⟩

end MinimalModel
