/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Order.Filter.Germ.Basic
import MinimalModel.ForMathlib.ConvergentPowerSeries

/-!
# Convergent power series and analytic functions

Let `𝕜` be a complete nontrivially normed field and `σ` a finite type. This file relates the convergent power series of `MinimalModel/ForMathlib/ConvergentPowerSeries.lean` to the analytic functions of Mathlib on `σ → 𝕜`, which are defined with formal multilinear series. A convergent power series sums to a function that is analytic near the origin, and an analytic function at the origin is the sum of a convergent power series near the origin. So the convergent power series give all the germs of analytic functions at the origin. This is the step from the Rückert basis theorem for `ℂ{z₁, …, zₙ}` to the local rings of complex spaces, whose elements are germs of functions.

* `MvPowerSeries.sumAt f y`: the sum `∑ a_m y ^ m` of the power series `f` at the point `y`. It is additive and multiplicative where the series converge absolutely (`sumAt_add`, `sumAt_mul`).
* `MvPowerSeries.toFormalMultilinearSeries f`: the formal multilinear series whose `k`-th term is the homogeneous part of degree `k` of `f`. `MvPowerSeries.hasFPowerSeriesOnBall_sumAt`: when the weighted norm of `f` for the constant polyradius `r` is finite, the sum of `f` has this series on the ball of radius `r`.
* `MvPowerSeries.ofFormalMultilinearSeries q`: the power series with the same values as the formal multilinear series `q` on the diagonal, `q k (y, …, y) = ∑_{|m| = k} a_m y ^ m`.
* `HasFPowerSeriesOnBall.exists_sumAt_eq`: a function with a power series `q` at `a` is `y ↦ ∑ a_m (y - a) ^ m` near `a`, for the convergent power series `ofFormalMultilinearSeries q`.
* `ConvergentPowerSeries.germHom`: the map from the convergent power series to the germs of functions at the origin, as a ring homomorphism. Its image is the set of germs of analytic functions (`ConvergentPowerSeries.analyticAt_sumAt` and `ConvergentPowerSeries.exists_germHom_eq`).

These general facts are not in Mathlib. They can go upstream.
-/

open scoped ENNReal NNReal Topology
open Finset Filter

noncomputable section

namespace MvPowerSeries

variable {σ : Type*}

section Words

variable [Fintype σ] [DecidableEq σ]

/-- The multi-indices of degree `k`. -/
def degreeFinset (k : ℕ) : Finset (σ →₀ ℕ) :=
  finsuppAntidiag univ k

theorem mem_degreeFinset {k : ℕ} {m : σ →₀ ℕ} : m ∈ degreeFinset k ↔ m.degree = k := by
  simp [degreeFinset, Finsupp.degree_eq_sum]

end Words

section Index

/-- The multi-index of a word `r` of length `k` in the letters `σ`: the number of times each letter occurs in `r`. -/
def wordIndex {k : ℕ} (r : Fin k → σ) : σ →₀ ℕ :=
  ∑ j, Finsupp.single (r j) 1

theorem wordIndex_apply [DecidableEq σ] {k : ℕ} (r : Fin k → σ) (i : σ) :
    wordIndex r i = #{j | r j = i} := by
  rw [wordIndex, Finsupp.finsetSum_apply, card_filter]
  simp only [Finsupp.single_apply]

theorem degree_wordIndex {k : ℕ} (r : Fin k → σ) : (wordIndex r).degree = k := by
  simp [wordIndex, map_sum, Finsupp.degree_single]

/-- The product of the letters of a word is the monomial of its multi-index. -/
theorem prod_wordIndex [Fintype σ] {M : Type*} [CommMonoid M] {k : ℕ} (r : Fin k → σ) (y : σ → M) :
    ∏ j, y (r j) = ∏ i, y i ^ wordIndex r i := by
  classical
  rw [← prod_fiberwise_of_maps_to (s := univ) (t := univ) (g := r) (fun _ _ => mem_univ _)]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_congr rfl fun j hj => by rw [(mem_filter.1 hj).2], prod_const, wordIndex_apply]

/-- Each multi-index of degree `k` is the multi-index of a word of length `k`. -/
theorem exists_wordIndex_eq {k : ℕ} {m : σ →₀ ℕ} (hm : m.degree = k) :
    ∃ r : Fin k → σ, wordIndex r = m := by
  induction k generalizing m with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    rw [(Finsupp.degree_eq_zero_iff m).1 hm]
    simp [wordIndex]
  | succ k ih =>
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra h
      push Not at h
      rw [show m = 0 from Finsupp.ext h, map_zero] at hm
      exact Nat.succ_ne_zero k hm.symm
    have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
    have hsum := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single, hm] at hsum
    obtain ⟨r, hr⟩ := ih (m := m - Finsupp.single i 1) (by omega)
    refine ⟨Fin.cons i r, ?_⟩
    rw [wordIndex, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← wordIndex, hr, add_comm, tsub_add_cancel_of_le hle]

end Index

section Regroup

variable [Fintype σ] [DecidableEq σ]

/-- A sum over the multi-indices can be computed degree by degree. -/
theorem HasSum.sum_degreeFinset {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] [RegularSpace E] {t : (σ →₀ ℕ) → E} {a : E} (h : HasSum t a) :
    HasSum (fun k => ∑ m ∈ degreeFinset k, t m) a := by
  have h1 := (Equiv.sigmaFiberEquiv (fun m : σ →₀ ℕ => m.degree)).hasSum_iff.mpr h
  refine h1.sigma fun k => ?_
  have h2 := (Finset.hasSum (degreeFinset (σ := σ) k) t)
  exact (Equiv.subtypeEquivRight fun m => mem_degreeFinset.symm).hasSum_iff.mpr h2

theorem ENNReal.tsum_eq_tsum_degreeFinset (t : (σ →₀ ℕ) → ℝ≥0∞) :
    ∑' m, t m = ∑' k, ∑ m ∈ degreeFinset k, t m :=
  (HasSum.sum_degreeFinset ENNReal.summable.hasSum).tsum_eq.symm

end Regroup

variable [Fintype σ] {𝕜 : Type*} [NontriviallyNormedField 𝕜]

theorem polyWeight_const (r : ℝ≥0) (m : σ →₀ ℕ) :
    polyWeight (fun _ => r) m = (r : ℝ≥0∞) ^ m.degree := by
  simp [polyWeight, prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]

section Sum

/-- The term `a_m y ^ m` of the power series `f` at the point `y`. -/
def sumTerm (f : MvPowerSeries σ 𝕜) (y : σ → 𝕜) (m : σ →₀ ℕ) : 𝕜 :=
  coeff m f * ∏ i, y i ^ m i

/-- The sum `∑ a_m y ^ m` of the power series `f` at the point `y`. It is the value of the function that `f` defines, when the series converges absolutely. -/
def sumAt (f : MvPowerSeries σ 𝕜) (y : σ → 𝕜) : 𝕜 :=
  ∑' m, sumTerm f y m

theorem norm_sumTerm_le (f : MvPowerSeries σ 𝕜) {s : σ → ℝ≥0} {y : σ → 𝕜}
    (hy : ∀ i, ‖y i‖₊ ≤ s i) (m : σ →₀ ℕ) :
    ‖sumTerm f y m‖₊ ≤ ‖coeff m f‖₊ * ∏ i, s i ^ m i := by
  rw [sumTerm, nnnorm_mul, nnnorm_prod]
  simp_rw [nnnorm_pow]
  gcongr with i
  exact hy i

/-- The series converges absolutely in the polydisc of a polyradius with finite weighted norm. -/
theorem summable_norm_sumTerm {f : MvPowerSeries σ 𝕜} {s : σ → ℝ≥0}
    (hf : weightedNorm s f < ⊤) {y : σ → 𝕜} (hy : ∀ i, ‖y i‖₊ ≤ s i) :
    Summable fun m => ‖sumTerm f y m‖ := by
  have hs : Summable fun m => ‖coeff m f‖₊ * ∏ i, s i ^ m i := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    refine ne_of_eq_of_ne ?_ hf.ne
    rw [weightedNorm]
    congr 1
    ext m
    simp [polyWeight]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (NNReal.summable_coe.2 hs)
  exact_mod_cast norm_sumTerm_le f hy m

theorem sumAt_add [CompleteSpace 𝕜] {f g : MvPowerSeries σ 𝕜} {y : σ → 𝕜} (hf : Summable fun m => ‖sumTerm f y m‖)
    (hg : Summable fun m => ‖sumTerm g y m‖) : sumAt (f + g) y = sumAt f y + sumAt g y := by
  rw [sumAt, sumAt, sumAt, ← hf.of_norm.tsum_add hg.of_norm]
  congr 1
  ext m
  simp [sumTerm, add_mul]

theorem sumTerm_mul [DecidableEq σ] (f g : MvPowerSeries σ 𝕜) (y : σ → 𝕜) (m : σ →₀ ℕ) :
    sumTerm (f * g) y m = ∑ p ∈ antidiagonal m, sumTerm f y p.1 * sumTerm g y p.2 := by
  rw [sumTerm, coeff_mul, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  rw [sumTerm, sumTerm, ← hp]
  simp only [Finsupp.add_apply, pow_add, prod_mul_distrib]
  ring

theorem sumAt_mul [CompleteSpace 𝕜] {f g : MvPowerSeries σ 𝕜} {y : σ → 𝕜} (hf : Summable fun m => ‖sumTerm f y m‖)
    (hg : Summable fun m => ‖sumTerm g y m‖) : sumAt (f * g) y = sumAt f y * sumAt g y := by
  classical
  rw [sumAt, sumAt, sumAt, hf.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.of_norm
    (summable_mul_of_summable_norm hf hg)]
  simp_rw [sumTerm_mul]

theorem sumAt_C (a : 𝕜) (y : σ → 𝕜) : sumAt (C a) y = a := by
  classical
  rw [sumAt, tsum_eq_single 0 fun m hm => by simp [sumTerm, coeff_C, hm]]
  simp [sumTerm]

theorem sumAt_one (y : σ → 𝕜) : sumAt (1 : MvPowerSeries σ 𝕜) y = 1 := by
  simpa using sumAt_C (1 : 𝕜) y

theorem sumAt_X (i : σ) (y : σ → 𝕜) : sumAt (X i : MvPowerSeries σ 𝕜) y = y i := by
  classical
  rw [sumAt, tsum_eq_single (Finsupp.single i 1) fun m hm => by simp [sumTerm, coeff_X, hm]]
  simp [sumTerm, Finsupp.single_apply, pow_ite]

end Sum

section Multilinear

/-- The multilinear map `(v₁, …, v_k) ↦ ∏ v_j (r j)` of the word `r`. On the diagonal it is the monomial of the multi-index of `r`. -/
def wordMap (k : ℕ) (r : Fin k → σ) : ContinuousMultilinearMap 𝕜 (fun _ : Fin k => σ → 𝕜) 𝕜 :=
  (ContinuousMultilinearMap.mkPiAlgebraFin 𝕜 k 𝕜).compContinuousLinearMap
    fun j => ContinuousLinearMap.proj (r j)

omit [Fintype σ] in
theorem wordMap_apply (k : ℕ) (r : Fin k → σ) (v : Fin k → σ → 𝕜) :
    wordMap k r v = ∏ j, v j (r j) := by
  simp [wordMap, ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]

theorem norm_wordMap_le (k : ℕ) (r : Fin k → σ) : ‖wordMap (𝕜 := 𝕜) k r‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v => ?_
  rw [wordMap_apply, one_mul, norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => norm_le_pi_norm (v j) (r j)

/-- The formal multilinear series of a power series: its `k`-th term is the homogeneous part of degree `k`, written with one word for each multi-index. -/
def toFormalMultilinearSeries [DecidableEq σ] (f : MvPowerSeries σ 𝕜) : FormalMultilinearSeries 𝕜 (σ → 𝕜) 𝕜 :=
  fun k => ∑ m ∈ (degreeFinset k).attach,
    coeff (m : σ →₀ ℕ) f • wordMap k (exists_wordIndex_eq (mem_degreeFinset.1 m.2)).choose

theorem toFormalMultilinearSeries_apply_diag [DecidableEq σ] (f : MvPowerSeries σ 𝕜) (k : ℕ) (y : σ → 𝕜) :
    toFormalMultilinearSeries f k (fun _ => y) = ∑ m ∈ degreeFinset k, sumTerm f y m := by
  rw [← sum_attach (degreeFinset k) (fun m => sumTerm f y m)]
  simp only [toFormalMultilinearSeries, _root_.sum_apply,
    _root_.smul_apply, wordMap_apply, smul_eq_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [sumTerm,
    prod_wordIndex (exists_wordIndex_eq (mem_degreeFinset.1 m.2)).choose y,
    (exists_wordIndex_eq (mem_degreeFinset.1 m.2)).choose_spec]

theorem norm_toFormalMultilinearSeries_le [DecidableEq σ] (f : MvPowerSeries σ 𝕜) (k : ℕ) :
    ‖toFormalMultilinearSeries f k‖ ≤ ∑ m ∈ degreeFinset k, ‖coeff m f‖ := by
  rw [toFormalMultilinearSeries, ← sum_attach (degreeFinset k) fun m => ‖coeff m f‖]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_wordMap_le _ _)

variable [CompleteSpace 𝕜]

/-- When the weighted norm of `f` for the constant polyradius `r` is finite, the sum of `f` is analytic on the ball of radius `r`, with the formal multilinear series `toFormalMultilinearSeries f`. -/
theorem hasFPowerSeriesOnBall_sumAt [DecidableEq σ] {f : MvPowerSeries σ 𝕜} {r : ℝ≥0} (hr : 0 < r)
    (hf : weightedNorm (fun _ => r) f < ⊤) :
    HasFPowerSeriesOnBall (sumAt f) (toFormalMultilinearSeries f) 0 r where
  r_le := by
    have hs : Summable fun m => ‖coeff m f‖₊ * r ^ m.degree := by
      rw [← ENNReal.tsum_coe_ne_top_iff_summable]
      refine ne_of_eq_of_ne ?_ hf.ne
      rw [weightedNorm]
      congr 1
      ext m
      simp [polyWeight_const]
    refine (toFormalMultilinearSeries f).le_radius_of_bound (∑' m, ‖coeff m f‖ * r ^ m.degree)
      fun k => ?_
    have hs' : Summable fun m => ‖coeff m f‖ * (r : ℝ) ^ m.degree := by
      have := NNReal.summable_coe.2 hs
      push_cast at this
      exact this
    calc ‖toFormalMultilinearSeries f k‖ * (r : ℝ) ^ k
        ≤ (∑ m ∈ degreeFinset k, ‖coeff m f‖) * (r : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (norm_toFormalMultilinearSeries_le f k) (by positivity)
      _ = ∑ m ∈ degreeFinset k, ‖coeff m f‖ * (r : ℝ) ^ m.degree := by
          rw [sum_mul]
          exact sum_congr rfl fun m hm => by rw [mem_degreeFinset.1 hm]
      _ ≤ ∑' m, ‖coeff m f‖ * (r : ℝ) ^ m.degree :=
          hs'.sum_le_tsum _ fun _ _ => by positivity
  r_pos := ENNReal.coe_pos.2 hr
  hasSum {y} hy := by
    rw [zero_add]
    have h : ‖y‖ < r := by simpa [Metric.mem_eball, edist_zero_right] using hy
    have h' : ‖y‖₊ < r := by exact_mod_cast h
    have hy' : ∀ i, ‖y i‖₊ ≤ r := fun i => (nnnorm_le_pi_nnnorm y i).trans h'.le
    simp_rw [toFormalMultilinearSeries_apply_diag]
    exact HasSum.sum_degreeFinset (summable_norm_sumTerm hf hy').of_norm.hasSum

end Multilinear

section Taylor

variable [DecidableEq σ]

/-- The power series of a formal multilinear series `q` on `σ → 𝕜`: the coefficient of `y ^ m` in `q |m| (y, …, y)`, the sum of the values of `q |m|` on the words of basis vectors with multi-index `m`. -/
def ofFormalMultilinearSeries (q : FormalMultilinearSeries 𝕜 (σ → 𝕜) 𝕜) : MvPowerSeries σ 𝕜 :=
  fun m => ∑ r : Fin m.degree → σ with wordIndex r = m, q m.degree fun j => Pi.single (r j) 1

theorem coeff_ofFormalMultilinearSeries (q : FormalMultilinearSeries 𝕜 (σ → 𝕜) 𝕜) {k : ℕ}
    {m : σ →₀ ℕ} (hm : m.degree = k) :
    coeff m (ofFormalMultilinearSeries q) =
      ∑ r : Fin k → σ with wordIndex r = m, q k fun j => Pi.single (r j) 1 := by
  subst hm
  rfl

/-- The value of `q k` on the diagonal, written with the coefficients of `ofFormalMultilinearSeries q`. -/
theorem apply_diag_eq_sum_sumTerm (q : FormalMultilinearSeries 𝕜 (σ → 𝕜) 𝕜) (k : ℕ)
    (y : σ → 𝕜) :
    q k (fun _ => y) = ∑ m ∈ degreeFinset k, sumTerm (ofFormalMultilinearSeries q) y m := by
  have hy : y = ∑ i, y i • Pi.single i (1 : 𝕜) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hy]
  rw [ContinuousMultilinearMap.map_sum]
  simp_rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, prod_wordIndex]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := degreeFinset k) (g := wordIndex)
    fun r _ => mem_degreeFinset.2 (degree_wordIndex r)]
  refine sum_congr rfl fun m hm => ?_
  rw [sumTerm, coeff_ofFormalMultilinearSeries q (mem_degreeFinset.1 hm), sum_mul]
  refine sum_congr rfl fun r hr => ?_
  rw [(mem_filter.1 hr).2, mul_comm]

theorem norm_coeff_ofFormalMultilinearSeries_le (q : FormalMultilinearSeries 𝕜 (σ → 𝕜) 𝕜)
    {k : ℕ} (m : σ →₀ ℕ) (hm : m.degree = k) :
    ‖coeff m (ofFormalMultilinearSeries q)‖ ≤ #{r : Fin k → σ | wordIndex r = m} * ‖q k‖ := by
  rw [coeff_ofFormalMultilinearSeries q hm, ← nsmul_eq_mul, ← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
  refine ((q k).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  rw [Pi.norm_single, norm_one]

theorem sum_norm_coeff_ofFormalMultilinearSeries_le (q : FormalMultilinearSeries 𝕜 (σ → 𝕜) 𝕜)
    (k : ℕ) :
    ∑ m ∈ degreeFinset k, ‖coeff m (ofFormalMultilinearSeries q)‖ ≤
      (Fintype.card σ : ℝ) ^ k * ‖q k‖ := by
  calc ∑ m ∈ degreeFinset k, ‖coeff m (ofFormalMultilinearSeries q)‖
      ≤ ∑ m ∈ degreeFinset k, (#{r : Fin k → σ | wordIndex r = m} : ℝ) * ‖q k‖ :=
        sum_le_sum fun m hm =>
          norm_coeff_ofFormalMultilinearSeries_le q m (mem_degreeFinset.1 hm)
    _ = (Fintype.card σ : ℝ) ^ k * ‖q k‖ := by
        rw [← sum_mul]
        congr 1
        rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (f := wordIndex) (s := univ)
          (t := degreeFinset k) fun r _ => mem_degreeFinset.2 (degree_wordIndex r)]
        simp

/-- A function with the power series `q` on a ball around `a` is the sum of the power series `ofFormalMultilinearSeries q` near `a`, and this power series has a finite weighted norm for a small constant polyradius. -/
theorem _root_.HasFPowerSeriesOnBall.exists_sumAt_eq [CompleteSpace 𝕜] {F : (σ → 𝕜) → 𝕜}
    {q : FormalMultilinearSeries 𝕜 (σ → 𝕜) 𝕜} {a : σ → 𝕜} {R : ℝ≥0∞}
    (hF : HasFPowerSeriesOnBall F q a R) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ weightedNorm (fun _ => ρ) (ofFormalMultilinearSeries q) < ⊤ ∧
      ∀ y : σ → 𝕜, ‖y‖₊ < ρ → F (a + y) = sumAt (ofFormalMultilinearSeries q) y := by
  obtain ⟨ρ', hρ'pos, hρ'R⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hF.r_pos
  have hρ'pos : 0 < ρ' := ENNReal.coe_pos.1 hρ'pos
  set N : ℝ≥0 := Fintype.card σ + 1
  set ρ : ℝ≥0 := ρ' / N
  have hNpos : 0 < N := by positivity
  have hρpos : 0 < ρ := div_pos hρ'pos hNpos
  have hρle : ρ ≤ ρ' := by
    rw [div_le_iff₀ hNpos]
    exact le_mul_of_one_le_right (by positivity) (by simp [N])
  have hNρ : (Fintype.card σ : ℝ≥0) * ρ ≤ ρ' := by
    calc (Fintype.card σ : ℝ≥0) * ρ ≤ N * ρ := by
          gcongr
          exact le_add_of_nonneg_right zero_le_one
      _ = ρ' := mul_div_cancel₀ _ hNpos.ne'
  have hq : Summable fun k => ‖q k‖ * (ρ' : ℝ) ^ k :=
    q.summable_norm_mul_pow (hρ'R.trans_le hF.r_le)
  have hw : weightedNorm (fun _ => ρ) (ofFormalMultilinearSeries q) < ⊤ := by
    rw [weightedNorm, ENNReal.tsum_eq_tsum_degreeFinset]
    calc ∑' k, ∑ m ∈ degreeFinset k,
          (‖coeff m (ofFormalMultilinearSeries q)‖₊ : ℝ≥0∞) * polyWeight (fun _ => ρ) m
        = ∑' k, ENNReal.ofReal
            ((∑ m ∈ degreeFinset k, ‖coeff m (ofFormalMultilinearSeries q)‖) * ρ ^ k) := by
          congr 1
          ext k
          rw [sum_mul, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
          refine sum_congr rfl fun m hm => ?_
          rw [polyWeight_const, mem_degreeFinset.1 hm, ← coe_nnnorm, ← NNReal.coe_pow,
            ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal]
          norm_cast
      _ ≤ ∑' k, ENNReal.ofReal (‖q k‖ * (ρ' : ℝ) ^ k) := by
          refine ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal ?_
          calc (∑ m ∈ degreeFinset k, ‖coeff m (ofFormalMultilinearSeries q)‖) * (ρ : ℝ) ^ k
              ≤ (Fintype.card σ : ℝ) ^ k * ‖q k‖ * (ρ : ℝ) ^ k :=
                mul_le_mul_of_nonneg_right (sum_norm_coeff_ofFormalMultilinearSeries_le q k)
                  (by positivity)
            _ = ‖q k‖ * ((Fintype.card σ : ℝ) * ρ) ^ k := by ring
            _ ≤ ‖q k‖ * (ρ' : ℝ) ^ k := by
                gcongr
                exact_mod_cast hNρ
      _ < ⊤ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hq]
          exact ENNReal.ofReal_lt_top
  refine ⟨ρ, hρpos, hw, fun y hy => ?_⟩
  have hyR : y ∈ Metric.eball (0 : σ → 𝕜) R := by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_le_of_lt ?_ hρ'R
    rw [enorm_eq_nnnorm, ENNReal.coe_le_coe]
    exact hy.le.trans hρle
  have h1 := hF.hasSum hyR
  simp_rw [apply_diag_eq_sum_sumTerm] at h1
  have hy' : ∀ i, ‖y i‖₊ ≤ ρ := fun i => (nnnorm_le_pi_nnnorm y i).trans hy.le
  exact h1.unique (HasSum.sum_degreeFinset (summable_norm_sumTerm hw hy').of_norm.hasSum)

end Taylor

end MvPowerSeries

namespace ConvergentPowerSeries

open MvPowerSeries

variable {σ 𝕜 : Type*} [Fintype σ] [NontriviallyNormedField 𝕜]

/-- A convergent power series has a finite weighted norm for a constant polyradius. -/
theorem exists_weightedNorm_const_lt_top (f : ConvergentPowerSeries σ 𝕜) :
    ∃ r : ℝ≥0, 0 < r ∧ weightedNorm (fun _ => r) (f : MvPowerSeries σ 𝕜) < ⊤ := by
  obtain ⟨s, hs, hfs⟩ := f.isConvergent
  cases isEmpty_or_nonempty σ with
  | inl _ => exact ⟨1, one_pos, by convert hfs using 2⟩
  | inr _ =>
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min s
    exact ⟨s i₀, hs i₀, (weightedNorm_mono hi₀ _).trans_lt hfs⟩

/-- The terms of a convergent power series are absolutely summable near the origin. -/
theorem eventually_summable_norm_sumTerm (f : ConvergentPowerSeries σ 𝕜) :
    ∀ᶠ y in 𝓝 (0 : σ → 𝕜), Summable fun m => ‖sumTerm (f : MvPowerSeries σ 𝕜) y m‖ := by
  obtain ⟨r, hr, hf⟩ := exists_weightedNorm_const_lt_top f
  filter_upwards [Metric.ball_mem_nhds (0 : σ → 𝕜) hr] with y hy
  refine summable_norm_sumTerm hf fun i => (nnnorm_le_pi_nnnorm y i).trans ?_
  rw [mem_ball_zero_iff] at hy
  exact_mod_cast hy.le

variable [CompleteSpace 𝕜]

/-- The sum of a convergent power series is analytic near the origin. -/
theorem analyticAt_sumAt (f : ConvergentPowerSeries σ 𝕜) :
    ∃ r : ℝ≥0, 0 < r ∧ AnalyticOnNhd 𝕜 (sumAt (f : MvPowerSeries σ 𝕜)) (Metric.ball 0 r) := by
  classical
  obtain ⟨r, hr, hf⟩ := exists_weightedNorm_const_lt_top f
  refine ⟨r, hr, fun y hy => (hasFPowerSeriesOnBall_sumAt hr hf).analyticAt_of_mem ?_⟩
  rw [mem_ball_zero_iff] at hy
  have hy' : ‖y‖₊ < r := by exact_mod_cast hy
  rwa [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_coe]

variable (σ 𝕜)

/-- The germ at the origin of the sum of a convergent power series, as a ring homomorphism. -/
def germHom : ConvergentPowerSeries σ 𝕜 →+* Germ (𝓝 (0 : σ → 𝕜)) 𝕜 where
  toFun f := (sumAt (f : MvPowerSeries σ 𝕜) : (σ → 𝕜) → 𝕜)
  map_one' := by
    refine Germ.coe_eq.2 (Eventually.of_forall fun y => ?_)
    exact sumAt_one y
  map_mul' f g := by
    refine Germ.coe_eq.2 ?_
    filter_upwards [eventually_summable_norm_sumTerm f, eventually_summable_norm_sumTerm g]
      with y hf hg
    exact sumAt_mul hf hg
  map_zero' := by
    refine Germ.coe_eq.2 (Eventually.of_forall fun y => ?_)
    simpa using sumAt_C (σ := σ) (0 : 𝕜) y
  map_add' f g := by
    refine Germ.coe_eq.2 ?_
    filter_upwards [eventually_summable_norm_sumTerm f, eventually_summable_norm_sumTerm g]
      with y hf hg
    exact sumAt_add hf hg

variable {σ 𝕜}

theorem germHom_apply (f : ConvergentPowerSeries σ 𝕜) :
    germHom σ 𝕜 f = (sumAt (f : MvPowerSeries σ 𝕜) : (σ → 𝕜) → 𝕜) :=
  rfl

/-- The germ at the origin of a function that is analytic at the origin is the germ of the sum of a convergent power series. -/
theorem exists_germHom_eq {F : (σ → 𝕜) → 𝕜} (hF : AnalyticAt 𝕜 F 0) :
    ∃ f : ConvergentPowerSeries σ 𝕜, germHom σ 𝕜 f = (F : Germ (𝓝 (0 : σ → 𝕜)) 𝕜) := by
  classical
  obtain ⟨q, R, hq⟩ := hF
  obtain ⟨ρ, hρ, hw, h⟩ := hq.exists_sumAt_eq
  refine ⟨⟨ofFormalMultilinearSeries q, fun _ => ρ, fun _ => hρ, hw⟩, ?_⟩
  refine Germ.coe_eq.2 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : σ → 𝕜) hρ] with y hy
  rw [mem_ball_zero_iff] at hy
  simpa using (h y (by exact_mod_cast hy)).symm

end ConvergentPowerSeries
