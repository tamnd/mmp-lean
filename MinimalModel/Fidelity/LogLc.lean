/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.SmoothLc
import MinimalModel.ForMathlib.AlternatingMapShear

/-!
# Criteria for lc and klt pairs with a boundary

`MinimalModel/Fidelity/SmoothLc.lean` gives a criterion for a pair with zero boundary. This file gives a criterion for a pair `(X, Δ)` with a boundary, in each dimension `n`. It covers a smooth variety with a boundary of simple normal crossings and coefficients at most one.

The condition at a point `x` is `Pair.IsLogGeneratedAt`. There are a nonzero `u` and nonzero `a₁, ..., aₙ` in the stalk at `x`, and real numbers `δ₁, ..., δₙ` with `δᵢ ≤ 1`, such that

* the form of the canonical divisor is `ω = u • da₁ ∧ ... ∧ daₙ`;
* `K + Δ = div(u) + ∑ δᵢ div(aᵢ)` on the prime divisors through `x`.

The `aᵢ` are regular at `x`. They need not vanish at `x`, and they need not be a regular system of parameters: the proof uses only `aᵢ ≠ 0`, `aᵢ ∈ O_x` and the two equations. The `δᵢ` can be negative. At a smooth point `x` with a boundary `Δ = ∑ dⱼ Dⱼ` of simple normal crossings, take a regular system of parameters `a₁, ..., aₙ` at `x` such that the `Dⱼ` through `x` are the divisors `aᵢ = 0` for some of the `i`. Let `δᵢ = dⱼ` when `Dⱼ` is `aᵢ = 0`, and `δᵢ = 0` otherwise, and let `ω = u • da₁ ∧ ... ∧ daₙ`. Then `K = div(u)` near `x`, and the condition holds when each `dⱼ ≤ 1`. At a point that is in no component of `Δ`, the condition with all `δᵢ = 0` is `CanonicalDivisor.IsGeneratedAt` (`Pair.isLogGeneratedAt_of_isGeneratedAt`). On a surface `X` with `hd : X.dim = 2`, the form `PlaneChart.surfaceWedge k hd a b` is `da₁ ∧ da₂` for the family `![a, b] ∘ finCongr hd`.

If the condition and the Hartogs property hold at each point, then each log discrepancy is nonnegative (`Pair.nonneg_of_logDiscrepancyIs`). So the pair is lc when the coefficients of `Δ` are at most one (`Pair.isLc_of_logGeneratedAt`).

The condition `Pair.IsKltGeneratedAt` is `IsLogGeneratedAt` with `δᵢ < 1`. If it and the Hartogs property hold at each point, then each log discrepancy is positive (`Pair.pos_of_logDiscrepancyIs`). So the pair is klt when the coefficients of `Δ` are less than one (`Pair.isKlt_of_kltGeneratedAt`). Both criteria use the formula `A = 1 + c - ∑ δᵢ nᵢ` with `c ≥ 0` and `c ≥ ∑ nᵢ - 1` (`Pair.exists_logDiscrepancy_eq`).

## The proof

Let `v` be a divisorial valuation with centre `x` and a uniformizer `π`, so `v π = exp (-1)`. Write `v u = exp (-e)` and `v aᵢ = exp (-nᵢ)`. Then `nᵢ ≥ 0`, because `aᵢ` is in the stalk at `x`.

* Each nonzero `a` is `π^n w` with `v w = 1` (`exists_eq_zpow_mul`). So `da / a = n dπ / π + dw / w`. In the wedge product of the `daᵢ / aᵢ`, the terms with `dπ` in two places vanish (`AlternatingMap.map_smul_add_eq_add_sum`, a general fact about alternating maps that can go upstream). So `π • da₁ / a₁ ∧ ... ∧ daₙ / aₙ` is regular on the valuation ring (`smul_ιMulti_dlog_mem_formLattice`). This form is `π u⁻¹ (∏ aᵢ)⁻¹ • ω`, so the order `m` of `ω` along `v` satisfies `m ≥ e + ∑ nᵢ - 1`.
* Write `K + Δ = ∑ rⱼ div(hⱼ)` near `x`, with `v hⱼ = exp (-εⱼ)`. As in `SmoothLc.lean`, the Hartogs property gives `∑ rⱼ εⱼ = e + ∑ δᵢ nᵢ` (`IsCentre.sum_mul_eq_zero`).
* So the log discrepancy is `1 + m - ∑ rⱼ εⱼ ≥ ∑ (1 - δᵢ) nᵢ ≥ 0`.
* Also `m ≥ e`, since the `aᵢ` are regular on the valuation ring. So when all `nᵢ` are `0` the log discrepancy is at least `1`, and when some `nᵢ` is positive and all `δᵢ < 1` it is at least `∑ (1 - δᵢ) nᵢ > 0`.

In the lc criterion, the hypothesis `aᵢ ∈ O_x` enters the proof only through `nᵢ ≥ 0`, and only for the `i` with `δᵢ < 1`. The definition asks it for all `i`. The klt criterion also uses it for `m ≥ e`.
-/

universe u

open AlgebraicGeometry

noncomputable section

/-! ## Alternating maps of vectors on a line -/

namespace AlternatingMap

variable {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [DecidableEq ι] [Fintype ι]

/-- Let each vector be `cᵢ θ + βᵢ` for one vector `θ`. Then `f (cᵢ θ + βᵢ) = f (β) + ∑ⱼ cⱼ f (β with θ in place j)`: the terms with `θ` in two places vanish. -/
theorem map_smul_add_eq_add_sum (f : M [⋀^ι]→ₗ[R] N) (θ : M) (c : ι → R) (β : ι → M) :
    f (fun i => c i • θ + β i) = f β + ∑ j, c j • f (Function.update β j θ) := by
  suffices h : ∀ s : Finset ι, f (fun i => if i ∈ s then c i • θ + β i else β i) =
      f β + ∑ j ∈ s, c j • f (Function.update β j θ) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    set w : ι → M := fun i => if i ∈ s then c i • θ + β i else β i with hw
    have hwj : w j = β j := by simp only [hw, hj, ite_false]
    have heq : (fun i => if i ∈ insert j s then c i • θ + β i else β i) =
        Function.update w j (c j • θ + w j) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp [hwj]
      · simp [Finset.mem_insert, hi, hw]
    have hshear : Function.update w j θ = fun i => Function.update β j θ i +
        (if i ∈ s then c i else 0) • Function.update β j θ j := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp [hj]
      · by_cases his : i ∈ s <;> simp [hi, his, hw, add_comm]
    rw [heq, f.map_update_add, f.map_update_smul, Function.update_eq_self, ih, hshear,
      map_add_smul_self f _ j _ (by simp [hj]), Finset.sum_insert hj]
    abel

end AlternatingMap

namespace MinimalModel

/-! ## Logarithmic derivatives -/

section Dlog

variable {R K M : Type*} [CommRing R] [Field K] [Algebra R K] [AddCommGroup M] [Module K M]
  [Module R M] (D : Derivation R K M)

/-- `d(ab) / ab = da / a + db / b`. -/
theorem Derivation.inv_smul_mul {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ • D (a * b) = a⁻¹ • D a + b⁻¹ • D b := by
  rw [Derivation.leibniz, smul_add, smul_smul, smul_smul, mul_inv, add_comm]
  congr 2 <;> field_simp

/-- `d(a⁻¹) / a⁻¹ = -(da / a)`. -/
theorem Derivation.inv_smul_inv {a : K} (ha : a ≠ 0) : a⁻¹⁻¹ • D a⁻¹ = -(a⁻¹ • D a) := by
  rw [inv_inv, Derivation.leibniz_inv, smul_smul, ← neg_smul]
  congr 1
  field_simp

/-- `d(πⁿ) / πⁿ = n dπ / π`. -/
theorem Derivation.inv_smul_zpow {π : K} (hπ : π ≠ 0) (n : ℤ) :
    (π ^ n)⁻¹ • D (π ^ n) = (n : K) • (π⁻¹ • D π) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one₀ hπ, Derivation.inv_smul_mul D (zpow_ne_zero _ hπ) hπ, ih, Int.cast_add,
      Int.cast_one, add_smul, one_smul]
  | pred n ih =>
    rw [zpow_sub_one₀ hπ, Derivation.inv_smul_mul D (zpow_ne_zero _ hπ) (inv_ne_zero hπ), ih,
      Derivation.inv_smul_inv D hπ, Int.cast_sub, Int.cast_one, sub_smul, one_smul, sub_eq_add_neg]

end Dlog

/-- Let `v π = exp (-1)`. Each nonzero `a` is `πⁿ w` with `v w = 1`, and `v a = exp (-n)`. -/
theorem exists_eq_zpow_mul {K : Type*} [Field K] (v : Valuation K VZ) {π : K}
    (hπ : v π = WithZero.exp (-1)) {a : K} (ha : a ≠ 0) :
    ∃ n : ℤ, ∃ w : K, w ≠ 0 ∧ v w = 1 ∧ a = π ^ n * w ∧ v a = WithZero.exp (-n) := by
  have hva : v a ≠ 0 := (Valuation.ne_zero_iff v).mpr ha
  have hπ0 : π ≠ 0 := fun h => WithZero.exp_ne_zero (hπ.symm.trans (by rw [h, map_zero]))
  have hπn : π ^ (-WithZero.log (v a)) ≠ 0 := zpow_ne_zero _ hπ0
  refine ⟨-WithZero.log (v a), a * (π ^ (-WithZero.log (v a)))⁻¹,
    mul_ne_zero ha (inv_ne_zero hπn), ?_, by field_simp, by rw [neg_neg, WithZero.exp_log hva]⟩
  rw [map_mul, map_inv₀, map_zpow₀, hπ, ← WithZero.exp_zsmul, ← WithZero.exp_neg,
    ← WithZero.exp_log hva, ← WithZero.exp_add, WithZero.log_exp, WithZero.exp_eq_one]
  simp

variable {k : Type u} [Field k] {X : NormalVariety k}

/-! ## The lattice of a valuation ring -/

/-- The form `g • (t₁ db₁) ∧ ... ∧ (tₙ dbₙ)` is in the lattice of `O` when `g`, the `tᵢ` and the `bᵢ` are in `O`. -/
theorem smul_ιMulti_smul_mem_formLattice {O : Subring (FF X)} {g : FF X} (hg : g ∈ O)
    {t b : Fin X.dim → FF X} (ht : ∀ i, t i ∈ O) (hb : ∀ i, b i ∈ O) :
    g • exteriorPower.ιMulti (FF X) X.dim
      (fun i => t i • KaehlerDifferential.D k (FF X) (b i)) ∈ formLattice O := by
  rw [AlternatingMap.map_smul_univ, smul_smul]
  exact AddSubgroup.subset_closure ⟨_, O.mul_mem hg (O.prod_mem fun i _ => ht i), b, hb, rfl⟩

/-- Let `v π = exp (-1)`, and let the `aᵢ` be nonzero. Then the form `π • da₁ / a₁ ∧ ... ∧ daₙ / aₙ` is regular on the valuation ring of `v`. Write `aᵢ = π^nᵢ wᵢ` with `v wᵢ = 1`. Then `daᵢ / aᵢ = nᵢ dπ / π + dwᵢ / wᵢ`, and the terms with `dπ` in two places vanish. -/
theorem smul_ιMulti_dlog_mem_formLattice {v : Valuation (FF X) VZ} {π : FF X}
    (hπ : v π = WithZero.exp (-1)) {a : Fin X.dim → FF X} (ha : ∀ i, a i ≠ 0) :
    π • exteriorPower.ιMulti (FF X) X.dim
      (fun i => (a i)⁻¹ • KaehlerDifferential.D k (FF X) (a i)) ∈ formLattice v.integer := by
  classical
  choose n w hw0 hw1 haw _ using fun i => exists_eq_zpow_mul v hπ (ha i)
  have hπ0 : π ≠ 0 := fun h => WithZero.exp_ne_zero (hπ.symm.trans (by rw [h, map_zero]))
  have hπO : π ∈ v.integer := by
    rw [Valuation.mem_integer_iff, hπ, ← WithZero.exp_zero, WithZero.exp_le_exp]
    norm_num
  have hwO : ∀ i, w i ∈ v.integer := fun i => by rw [Valuation.mem_integer_iff, hw1 i]
  have hwO' : ∀ i, (w i)⁻¹ ∈ v.integer := fun i => by
    rw [Valuation.mem_integer_iff, map_inv₀, hw1 i, inv_one]
  set D := KaehlerDifferential.D k (FF X)
  have hdlog : (fun i => (a i)⁻¹ • D (a i)) =
      fun i => (n i : FF X) • (π⁻¹ • D π) + (w i)⁻¹ • D (w i) := by
    funext i
    rw [haw i, Derivation.inv_smul_mul D (zpow_ne_zero _ hπ0) (hw0 i),
      Derivation.inv_smul_zpow D hπ0]
  rw [hdlog, AlternatingMap.map_smul_add_eq_add_sum, smul_add, Finset.smul_sum]
  refine add_mem (smul_ιMulti_smul_mem_formLattice hπO hwO' hwO) (AddSubgroup.sum_mem _ fun j _ => ?_)
  have hupd : Function.update (fun i => (w i)⁻¹ • D (w i)) j (D π) = fun i =>
      Function.update (fun i => (w i)⁻¹) j 1 i • D (Function.update w j π i) := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp
    · simp [hi]
  rw [smul_comm, ← AlternatingMap.map_update_smul, smul_smul, mul_inv_cancel₀ hπ0, one_smul, hupd,
    Int.cast_smul_eq_zsmul]
  refine AddSubgroup.zsmul_mem _ ?_ _
  have := smul_ιMulti_smul_mem_formLattice (O := v.integer) (g := 1) v.integer.one_mem
    (t := Function.update (fun i => (w i)⁻¹) j 1) (b := Function.update w j π)
    (fun i => by
      by_cases hi : i = j
      · subst hi
        simp
      · simpa [hi] using hwO' i)
    (fun i => by
      by_cases hi : i = j
      · subst hi
        simpa using hπO
      · simpa [hi] using hwO i)
  rwa [one_smul] at this

/-! ## The criterion -/

/-- The condition at `x` of the criterion: there are a nonzero `u` and nonzero `a₁, ..., aₙ` in the stalk at `x`, and real numbers `δᵢ ≤ 1`, such that the form of the canonical divisor is `u • da₁ ∧ ... ∧ daₙ` and `K + Δ = div(u) + ∑ δᵢ div(aᵢ)` on the prime divisors through `x`. At a smooth point with a boundary of simple normal crossings and coefficients at most one, take a regular system of parameters that contains local equations of the components of `Δ` through `x`. -/
def Pair.IsLogGeneratedAt (P : Pair X) (x : X.toScheme) : Prop :=
  ∃ u : FF X, u ≠ 0 ∧ ∃ a : Fin X.dim → FF X, (∀ i, a i ≠ 0) ∧ (∀ i, a i ∈ stalkSubring x) ∧
    ∃ δ : Fin X.dim → ℝ, (∀ i, δ i ≤ 1) ∧
    P.K.ω = u • exteriorPower.ιMulti (FF X) X.dim (fun i => KaehlerDifferential.D k (FF X) (a i)) ∧
    ∀ Q : PrimeDivisor X, Q.1 ⤳ x → P.KΔ Q = ordAt u Q + ∑ i, δ i * (ordAt (a i) Q : ℝ)

/-- At a point in no component of `Δ`, the condition `IsLogGeneratedAt` follows from `IsGeneratedAt`, with all `δᵢ = 0`. -/
theorem Pair.isLogGeneratedAt_of_isGeneratedAt (P : Pair X) {x : X.toScheme}
    (hK : P.K.IsGeneratedAt x) (hΔ : ∀ Q : PrimeDivisor X, Q.1 ⤳ x → P.Δ Q = 0) :
    P.IsLogGeneratedAt x := by
  obtain ⟨u, hu0, a, ha, hω, huK⟩ := hK
  have ha0 : ∀ i, a i ≠ 0 := fun i hi => P.K.isDiv.1 (by
    rw [hω, AlternatingMap.map_coord_zero _ i (by rw [hi, map_zero]), smul_zero])
  refine ⟨u, hu0, a, ha0, ha, 0, fun _ => zero_le_one, hω, fun Q hQ => ?_⟩
  simp only [Pair.KΔ, Divisor.toReal, Finsupp.add_apply, Finsupp.mapRange_apply, huK Q hQ, hΔ Q hQ,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]

/-- The log discrepancy of `v` from a log form at its centre. Let `v` be divisorial with centre `x`, and let `A` be a log discrepancy of `v`. Let the form of the canonical divisor be `u • da₁ ∧ ... ∧ daₙ` with nonzero `aᵢ` in the stalk at `x`, and let `K + Δ = div(u) + ∑ δᵢ div(aᵢ)` on the prime divisors through `x`. Then `A = 1 + c - ∑ δᵢ nᵢ`, where `v aᵢ = exp (-nᵢ)`, `nᵢ ≥ 0`, `c ≥ 0` and `c ≥ ∑ nᵢ - 1`. -/
theorem Pair.exists_logDiscrepancy_eq (P : Pair X) (hH : ∀ x : X.toScheme, IsHartogsAt x)
    {v : Valuation (FF X) VZ} (hv : IsDivisorial v) {A : ℝ} (hA : LogDiscrepancyIs P v A) :
    ∃ x, IsCentre v x ∧ ∀ (u : FF X) (a : Fin X.dim → FF X) (δ : Fin X.dim → ℝ), u ≠ 0 →
      (∀ i, a i ≠ 0) → (∀ i, a i ∈ stalkSubring x) →
      P.K.ω = u • exteriorPower.ιMulti (FF X) X.dim
        (fun i => KaehlerDifferential.D k (FF X) (a i)) →
      (∀ Q : PrimeDivisor X, Q.1 ⤳ x → P.KΔ Q = ordAt u Q + ∑ i, δ i * (ordAt (a i) Q : ℝ)) →
      ∃ (n : Fin X.dim → ℤ) (c : ℤ), (∀ i, 0 ≤ n i) ∧ 0 ≤ c ∧ -1 + ∑ i, n i ≤ c ∧
        A = 1 + c - ∑ i, δ i * (n i : ℝ) := by
  obtain ⟨x, hx, U, hxU, N, r, h, e, m, hhe, hm, hKΔ, hAeq⟩ := hA
  refine ⟨x, hx, fun u a δ hu0 ha0 ha hω hKx => ?_⟩
  obtain ⟨π, hπ⟩ := hv.2.1
  have hπ0 : π ≠ 0 := fun h => WithZero.exp_ne_zero (hπ.symm.trans (by rw [h, map_zero]))
  obtain ⟨eu, heu⟩ : ∃ eu : ℤ, v u = WithZero.exp (-eu) :=
    ⟨-WithZero.log (v u), by rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff v).mpr hu0)]⟩
  choose n hn using fun i => (⟨-WithZero.log (v (a i)),
    by rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff v).mpr (ha0 i))]⟩ :
      ∃ n : ℤ, v (a i) = WithZero.exp (-n))
  -- The `aᵢ` are in the stalk at the centre, so `nᵢ ≥ 0`.
  have hn0 : ∀ i, 0 ≤ n i := fun i => by
    obtain ⟨s, hs⟩ := RingHom.mem_range.mp (ha i)
    have := hx.1 s
    rw [hs, hn i, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
    omega
  -- The order `m` of the form is at least `eu`, since the `aᵢ` are regular on the valuation ring.
  have hm_eu : eu ≤ m := by
    have := hx.valuation_inv_le_of_formOrd hu0 ha hω hm
    rwa [map_inv₀, heu, ← WithZero.exp_neg, neg_neg, WithZero.exp_le_exp] at this
  -- The order `m` of the form is at least `eu + ∑ nᵢ - 1`.
  have hm_ge : -1 + eu + ∑ i, n i ≤ m := by
    have hprod : (∏ i, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => ha0 i
    have hg0 : π * (u * ∏ i, a i)⁻¹ ≠ 0 := mul_ne_zero hπ0 (inv_ne_zero (mul_ne_zero hu0 hprod))
    have hmem := (hm _ hg0).mp (by
      have hgu : π * (u * ∏ i, a i)⁻¹ * u = π * (∏ i, a i)⁻¹ := by field_simp
      rw [hω, smul_smul, hgu, mul_smul, ← Finset.prod_inv_distrib, ← AlternatingMap.map_smul_univ]
      exact smul_ιMulti_dlog_mem_formLattice hπ ha0)
    rw [map_mul, map_inv₀, map_mul, map_prod, hπ, heu, Finset.prod_congr rfl fun i _ => hn i,
      WithZero.prod_exp, ← WithZero.exp_add, ← WithZero.exp_neg, ← WithZero.exp_add,
      WithZero.exp_le_exp, Finset.sum_neg_distrib] at hmem
    linarith
  have hh0 : ∀ i, h i ≠ 0 := fun i hi => by
    have := hhe i
    rw [hi, map_zero] at this
    exact WithZero.exp_ne_zero this.symm
  -- The functions `u`, `hⱼ` and `aᵢ`, indexed by `Option (Fin N ⊕ Fin X.dim)`.
  have hsum := hx.sum_mul_eq_zero (hH x) (ι := Option (Fin N ⊕ Fin X.dim))
    (g := fun o => o.elim u (Sum.elim h a))
    (fun o => by
      rcases o with _ | i | i
      exacts [hu0, hh0 i, ha0 i])
    (ε := fun o => o.elim eu (Sum.elim e n))
    (fun o => by
      rcases o with _ | i | i
      exacts [heu, hhe i, hn i])
    (w := fun o => o.elim (-1) (Sum.elim r fun i => -δ i)) fun Q hQ => by
      have hK' := hKΔ Q (hQ.mem_open U.isOpen hxU)
      have hKx' := hKx Q hQ
      simp only [Fintype.sum_option, Fintype.sum_sum_type, Option.elim_none, Option.elim_some,
        Sum.elim_inl, Sum.elim_inr]
      have e1 : ∑ i, (ordAt (h i) Q : ℝ) * r i = P.KΔ Q := by
        rw [hK']
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have e2 : ∑ i, (ordAt (a i) Q : ℝ) * -δ i = -∑ i, δ i * (ordAt (a i) Q : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e1, e2]
      linarith
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Option.elim_none, Option.elim_some,
    Sum.elim_inl, Sum.elim_inr] at hsum
  have h2 : ∑ i, r i * (e i : ℝ) = ∑ i, (e i : ℝ) * r i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h3 : ∑ i, (n i : ℝ) * -δ i = -∑ i, δ i * (n i : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨n, m - eu, hn0, by omega, by omega, ?_⟩
  rw [hAeq, h2]
  push_cast
  linarith

/-- Each log discrepancy of `P` is nonnegative, when the condition `IsLogGeneratedAt` and the Hartogs property hold at each point. In fact the log discrepancy is at least `∑ (1 - δᵢ) nᵢ`, where `v aᵢ = exp (-nᵢ)`. -/
theorem Pair.nonneg_of_logDiscrepancyIs (P : Pair X) (hP : ∀ x, P.IsLogGeneratedAt x)
    (hH : ∀ x : X.toScheme, IsHartogsAt x) {v : Valuation (FF X) VZ} (hv : IsDivisorial v)
    {A : ℝ} (hA : LogDiscrepancyIs P v A) : 0 ≤ A := by
  obtain ⟨x, -, hb⟩ := P.exists_logDiscrepancy_eq hH hv hA
  obtain ⟨u, hu0, a, ha0, ha, δ, hδ, hω, hKx⟩ := hP x
  obtain ⟨n, c, hn0, -, hc, rfl⟩ := hb u a δ hu0 ha0 ha hω hKx
  have h1 : ((-1 + ∑ i, n i : ℤ) : ℝ) ≤ c := by exact_mod_cast hc
  push_cast at h1
  have h4 : 0 ≤ ∑ i, (1 - δ i) * (n i : ℝ) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hδ i)) (by exact_mod_cast hn0 i)
  have h5 : ∑ i, (1 - δ i) * (n i : ℝ) = ∑ i, (n i : ℝ) - ∑ i, δ i * (n i : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- A pair is lc when the coefficients of the boundary are at most one, and the condition `IsLogGeneratedAt` and the Hartogs property hold at each point. -/
theorem Pair.isLc_of_logGeneratedAt (P : Pair X) (hΔ : ∀ Q, P.Δ Q ≤ 1)
    (hP : ∀ x, P.IsLogGeneratedAt x) (hH : ∀ x : X.toScheme, IsHartogsAt x) : IsLc P :=
  ⟨hΔ, fun _ hv _ hA => P.nonneg_of_logDiscrepancyIs hP hH hv hA⟩

/-! ## The klt criterion -/

/-- The condition at `x` of the klt criterion: the condition `IsLogGeneratedAt` with `δᵢ < 1`. At a smooth point with a boundary of simple normal crossings and coefficients less than one, take a regular system of parameters that contains local equations of the components of `Δ` through `x`. -/
def Pair.IsKltGeneratedAt (P : Pair X) (x : X.toScheme) : Prop :=
  ∃ u : FF X, u ≠ 0 ∧ ∃ a : Fin X.dim → FF X, (∀ i, a i ≠ 0) ∧ (∀ i, a i ∈ stalkSubring x) ∧
    ∃ δ : Fin X.dim → ℝ, (∀ i, δ i < 1) ∧
    P.K.ω = u • exteriorPower.ιMulti (FF X) X.dim (fun i => KaehlerDifferential.D k (FF X) (a i)) ∧
    ∀ Q : PrimeDivisor X, Q.1 ⤳ x → P.KΔ Q = ordAt u Q + ∑ i, δ i * (ordAt (a i) Q : ℝ)

/-- Each log discrepancy of `P` is positive, when the condition `IsKltGeneratedAt` and the Hartogs property hold at each point. Write `A = 1 + c - ∑ δᵢ nᵢ`. If all `nᵢ` are `0`, then `A = 1 + c ≥ 1`. Otherwise `A ≥ ∑ (1 - δᵢ) nᵢ > 0`. -/
theorem Pair.pos_of_logDiscrepancyIs (P : Pair X) (hP : ∀ x, P.IsKltGeneratedAt x)
    (hH : ∀ x : X.toScheme, IsHartogsAt x) {v : Valuation (FF X) VZ} (hv : IsDivisorial v)
    {A : ℝ} (hA : LogDiscrepancyIs P v A) : 0 < A := by
  obtain ⟨x, -, hb⟩ := P.exists_logDiscrepancy_eq hH hv hA
  obtain ⟨u, hu0, a, ha0, ha, δ, hδ, hω, hKx⟩ := hP x
  obtain ⟨n, c, hn0, hc0, hc, rfl⟩ := hb u a δ hu0 ha0 ha hω hKx
  by_cases hn : ∀ i, n i = 0
  · have h0 : ∑ i, δ i * (n i : ℝ) = 0 := Finset.sum_eq_zero fun i _ => by simp [hn i]
    have hc0' : (0 : ℝ) ≤ c := by exact_mod_cast hc0
    linarith
  · push_neg at hn
    obtain ⟨j, hj⟩ := hn
    have h1 : ((-1 + ∑ i, n i : ℤ) : ℝ) ≤ c := by exact_mod_cast hc
    push_cast at h1
    have hterm : ∀ i, 0 ≤ (1 - δ i) * (n i : ℝ) := fun i =>
      mul_nonneg (sub_nonneg.mpr (hδ i).le) (by exact_mod_cast hn0 i)
    have hj1 : (1 : ℝ) ≤ n j := by exact_mod_cast (show 1 ≤ n j by have := hn0 j; omega)
    have hjpos : 0 < (1 - δ j) * (n j : ℝ) := mul_pos (sub_pos.mpr (hδ j)) (by linarith)
    have h4 : (1 - δ j) * (n j : ℝ) ≤ ∑ i, (1 - δ i) * (n i : ℝ) :=
      Finset.single_le_sum (f := fun i => (1 - δ i) * (n i : ℝ)) (fun i _ => hterm i)
        (Finset.mem_univ j)
    have h5 : ∑ i, (1 - δ i) * (n i : ℝ) = ∑ i, (n i : ℝ) - ∑ i, δ i * (n i : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith

/-- The condition `IsKltGeneratedAt` gives the condition `IsLogGeneratedAt`. -/
theorem Pair.IsKltGeneratedAt.isLogGeneratedAt {P : Pair X} {x : X.toScheme}
    (h : P.IsKltGeneratedAt x) : P.IsLogGeneratedAt x := by
  obtain ⟨u, hu0, a, ha0, ha, δ, hδ, hω, hKx⟩ := h
  exact ⟨u, hu0, a, ha0, ha, δ, fun i => (hδ i).le, hω, hKx⟩

/-- A pair is klt when the coefficients of the boundary are less than one, and the condition `IsKltGeneratedAt` and the Hartogs property hold at each point. -/
theorem Pair.isKlt_of_kltGeneratedAt (P : Pair X) (hΔ : ∀ Q, P.Δ Q < 1)
    (hP : ∀ x, P.IsKltGeneratedAt x) (hH : ∀ x : X.toScheme, IsHartogsAt x) : IsKlt P :=
  ⟨hΔ, fun _ hv _ hA => P.pos_of_logDiscrepancyIs hP hH hv hA⟩

end MinimalModel
