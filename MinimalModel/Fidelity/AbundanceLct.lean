/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.PositiveNegative
import MinimalModel.Fidelity.TerminationBig
import MinimalModel.Statements.Boundedness

/-!
# Fidelity: the checks F2, F3 and F4 of S42, S44 and S48

Checks F2, F3 and F4 of spec 06.3 for the statements S42 (`AbundanceBig`), S44 (`LiuXuReduction`) and S48 (`ACCLct`) of milestone S1. The models are on the projective line `ℙ¹` over a field `k`, with the canonical divisor `K = -2 [∞]`.

* The divisor `[∞]` of `ℙ¹` is free (`isFree_infinity`). Near a point of the chart `0` the section `1` of `[∞]` does not vanish, and near `∞` the section `X₁ / X₀` does not vanish.
* F2 for S42: the pair `(ℙ¹, ⅘ [∞] + ⅘ [0] + ⅘ [1])` of `TerminationBig.lean` is klt, `K + Δ` is nef and big, and `K + Δ ∼_ℝ ⅖ [∞]` is semiample (`threePointModel_abundanceBig`).
* F3 for S42: S40 in each dimension implies S42, since a klt pair is lc (`abundanceBig_of_abundance`). Without the hypotheses that `K + Δ` is nef and big, the statement is false on `(ℙ¹, 0)` (`not_abundanceBigNoPositivity`).
* F3 for S44: S40 in dimension `d` implies S44 in dimension `d` (`liuXuReduction_of_abundance`). A divisor that is not pseudo-effective has the numerical dimension `⊥` (`numericalDim_of_not_isPseudoEffective`). So without the hypothesis that `K + Δ` is nef, S44 in dimension one holds exactly when non-vanishing fails in dimension one, by `(ℙ¹, 0)` (`liuXuReductionNoNef_one_iff`).
* The log canonical thresholds on `ℙ¹`: for `0 ≤ c ≤ 1`, the threshold of `[∞]` with respect to `(ℙ¹, c [∞])` is `1 - c` (`lct_infinityPair`). The threshold of the divisor `0` with respect to an lc pair is the junk value `0` (`lct_zero_of_isLc`).
* F2 for S48: with `I = {0}`, `J = {0, 1}` and the constant sequence `1`, the hypotheses of S48 hold in dimension one, and the sequence is not strictly increasing (`accLct_instance`).
* F3 for S48: without the hypothesis that `I` satisfies the DCC, the statement is false in dimension one: the thresholds `1 - 1 / (i + 2)` of `[∞]` with respect to `(ℙ¹, 1 / (i + 2) [∞])` increase strictly (`not_accLctNoDCC`).
-/

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## A free divisor of the projective line -/

section Free

/-- The divisor `[∞]` of `ℙ¹` is free. A point `x` of the chart `0` is not `∞`, and the section `1` of `[∞]` gives the effective divisor `[∞]`, which does not pass through `x`. The point `∞` is not `[0]`, and the section `X₁ / X₀` gives the effective divisor `[0]`, since the divisor of `X₁ / X₀` is `[0] - [∞]`. -/
theorem isFree_infinity : IsFree (Finsupp.single (infinity k) (1 : ℤ)) := by
  classical
  refine ⟨isCartier_projectiveLine _, fun x => ?_⟩
  by_cases hx0 : x ∈ Set.range (chart k 0)
  · refine ⟨1, Finsupp.single (infinity k) 1, ⟨one_ne_zero, fun P _ => ?_⟩,
      Finsupp.single_nonneg.mpr zero_le_one,
      (mem_nonvanishing_single_iff _ (Set.mem_univ x)).mpr fun h =>
        infinityPoint_notMem_range_chart_zero (h ▸ hx0)⟩
    rw [sub_self, Finsupp.zero_apply, ordAt_one]
  · have hx' : x = infinityPoint k := eq_infinityPoint_of_notMem hx0
    have hx1 : x ≠ (zeroP1 k).1 := fun h => chart_zeroPoint_notMem 0
      (show chart k 0 (zeroPoint k) ∈ Set.range (chart k 1) from
        ⟨zeroPoint k, hx'.symm.trans h⟩)
    exact ⟨P1coord k, Finsupp.single (zeroP1 k) 1, isDivOn_P1coord,
      Finsupp.single_nonneg.mpr zero_le_one, (mem_nonvanishing_single_iff _ (Set.mem_univ x)).mpr hx1⟩

end Free

/-! ## S42 -/

section AbundanceBig

variable (k) in
/-- `K + Δ` of the pair `(ℙ¹, ⅘ [∞] + ⅘ [0] + ⅘ [1])` is semiample: it is `ℝ`-linearly equivalent to `⅖ [∞]`, and `[∞]` is free. -/
theorem threePointPair_isSemiample_KΔ : IsSemiample (threePointPair k).KΔ := by
  refine ⟨1, fun _ => 2 / 5, fun _ => Finsupp.single (infinity k) 1, fun _ => by norm_num,
    fun _ => ⟨1, one_pos, ?_⟩, ?_⟩
  · rw [Nat.cast_one, one_smul]
    exact isFree_infinity
  · rw [RLinEquiv, Fin.sum_univ_one, threePointPair_KΔ_sub]
    exact threePointDiff_mem_span k

variable (k) in
/-- F2 for S42: the model `(ℙ¹, ⅘ [∞] + ⅘ [0] + ⅘ [1])` is klt, `K + Δ` is nef and big, and `K + Δ` is semiample. -/
theorem threePointModel_abundanceBig [IsAlgClosed k] :
    IsKlt (threePointModel k).P ∧ IsNef (threePointModel k).I (threePointModel k).P.KΔ ∧
      IsBig (threePointModel k).P.KΔ ∧ IsSemiample (threePointModel k).P.KΔ :=
  ⟨threePointPair_isKlt, threePointModel_isNef_KΔ k, threePointPair_isBig_KΔ k,
    threePointPair_isSemiample_KΔ k⟩

variable (k) in
/-- F3 for S42: S40 in each dimension implies S42, since a klt pair is lc. -/
theorem abundanceBig_of_abundance [IsAlgClosed k] [CharZero k] (h : ∀ n, Abundance k n) :
    AbundanceBig k :=
  fun A hA hn _ => h A.X.dim A rfl hA.isLc hn

variable (k) in
/-- S42 without the hypotheses that `K + Δ` is nef and big. -/
def AbundanceBigNoPositivity [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ A : PairModel k, IsKlt A.P → IsSemiample A.P.KΔ

variable (k) in
/-- F3 for S42: without the hypotheses that `K + Δ` is nef and big, the statement is false. The pair `(ℙ¹, 0)` is klt, and `K_{ℙ¹}` has degree `-2`, so it is not semiample. -/
theorem not_abundanceBigNoPositivity [IsAlgClosed k] [CharZero k] :
    ¬ AbundanceBigNoPositivity k := fun h =>
  projectiveLinePair_not_isSemiample k (h (projectiveLinePairModel k) projectiveLinePair_isKlt)

end AbundanceBig

/-! ## S44 -/

section LiuXu

/-- The numerical dimension of a divisor that is not pseudo-effective is `⊥`. -/
theorem numericalDim_of_not_isPseudoEffective {X : NormalVariety k} {D : Divisor ℝ X}
    (h : ¬ IsPseudoEffective D) : numericalDim D = ⊥ := by
  simp [numericalDim, h]

variable (k) in
/-- F3 for S44: S40 in dimension `d` implies S44 in dimension `d`. -/
theorem liuXuReduction_of_abundance [IsAlgClosed k] [CharZero k] {d : ℕ} (h : Abundance k d) :
    LiuXuReduction k d :=
  fun _ A hd hlc hnef _ => h A hd hlc hnef

variable (k) in
/-- S44 without the hypothesis that `K + Δ` is nef. -/
def LiuXuReductionNoNef [IsAlgClosed k] [CharZero k] (d : ℕ) : Prop :=
  NonVanishing k d → ∀ A : PairModel k, A.X.dim = d → IsLc A.P →
    numericalDim A.P.KΔ ≤ 1 → IsSemiample A.P.KΔ

variable (k) in
/-- F3 for S44: without the hypothesis that `K + Δ` is nef, S44 in dimension one holds exactly when non-vanishing fails in dimension one. The pair `(ℙ¹, 0)` is lc of dimension one, `K_{ℙ¹}` is not pseudo-effective, so its numerical dimension is `⊥ ≤ 1`, and it is not semiample. -/
theorem liuXuReductionNoNef_one_iff [IsAlgClosed k] [CharZero k] :
    LiuXuReductionNoNef k 1 ↔ ¬ NonVanishing k 1 :=
  ⟨fun h hnv => projectiveLinePair_not_isSemiample k
    (h hnv (projectiveLinePairModel k) (projectiveLine_dim k) projectiveLinePair_isKlt.isLc
      ((numericalDim_of_not_isPseudoEffective
        (projectiveLinePair_not_isPseudoEffective k)).trans_le bot_le)),
    fun h hnv => absurd hnv h⟩

end LiuXu

/-! ## S48 -/

section ACCLct

variable (k) in
/-- The pair `(ℙ¹, c [∞])` for `c ≥ 0`, with the canonical divisor `-2 [∞]`. -/
def infinityPair (c : ℝ) (hc : 0 ≤ c) : Pair (projectiveLine k) where
  K := projectiveLineCanonical k
  Δ := Finsupp.single (infinity k) c
  nonneg := Finsupp.single_nonneg.mpr hc
  rCartier := isRCartier_projectiveLine _

/-- The coefficients of `c [∞]` are in `[0, 1]` when `0 ≤ c ≤ 1`. -/
theorem infinityPair_coeffsIn {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    (infinityPair k c hc).Δ.CoeffsIn (Set.Icc 0 1) := by
  classical
  intro Q
  change Finsupp.single (infinity k) c Q ∈ Set.Icc (0 : ℝ) 1
  rw [Finsupp.single_apply]
  split_ifs
  exacts [⟨hc, hc1⟩, ⟨le_rfl, zero_le_one⟩]

/-- The pair `(ℙ¹, c [∞])` is lc when `0 ≤ c ≤ 1`. -/
theorem infinityPair_isLc {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) : IsLc (infinityPair k c hc) :=
  isLc_of_dim_eq_one (projectiveLine_dim k) fun Q => (infinityPair_coeffsIn hc hc1 Q).2

/-- For `0 ≤ c ≤ 1`, the log canonical threshold of `[∞]` with respect to `(ℙ¹, c [∞])` is `1 - c`. The pair `(ℙ¹, (c + t) [∞])` is lc exactly when `c + t ≤ 1`, so the thresholds form the interval `[0, 1 - c]`. -/
theorem lct_infinityPair {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    lct (infinityPair k c hc) (Finsupp.single (infinity k) (1 : ℝ)) = 1 - c := by
  classical
  have hset : {t : ℝ | 0 ≤ t ∧ ∃ P' : Pair (projectiveLine k), P'.K = (infinityPair k c hc).K ∧
      P'.Δ = (infinityPair k c hc).Δ + t • Finsupp.single (infinity k) (1 : ℝ) ∧ IsLc P'} =
      Set.Icc 0 (1 - c) := by
    ext t
    constructor
    · rintro ⟨ht, P', -, hΔ, hlc⟩
      have h1 := hlc.1 (infinity k)
      rw [hΔ] at h1
      change (Finsupp.single (infinity k) c + t • Finsupp.single (infinity k) (1 : ℝ))
        (infinity k) ≤ 1 at h1
      rw [Finsupp.smul_single_one, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_same] at h1
      exact ⟨ht, by linarith⟩
    · rintro ⟨ht, ht1⟩
      refine ⟨ht, infinityPair k (c + t) (add_nonneg hc ht), rfl, ?_,
        infinityPair_isLc _ (by linarith)⟩
      change Finsupp.single (infinity k) (c + t) =
        Finsupp.single (infinity k) c + t • Finsupp.single (infinity k) (1 : ℝ)
      rw [Finsupp.smul_single_one, Finsupp.single_add]
  rw [lct, hset, csSup_Icc (show (0 : ℝ) ≤ 1 - c by linarith)]

/-- F4 for S48: the log canonical threshold of the divisor `0` with respect to an lc pair is the junk value `0`. Each `t ≥ 0` is in the set, which is not bounded above, and `sSup` of such a set of reals is `0`. So the divisor `M = 0` adds at most the value `0` to the thresholds of S48. -/
theorem lct_zero_of_isLc {X : NormalVariety k} {P : Pair X} (hP : IsLc P) : lct P 0 = 0 := by
  rw [lct]
  apply Real.sSup_of_not_bddAbove
  rintro ⟨b, hb⟩
  have hmem : max b 0 + 1 ∈ {t : ℝ | 0 ≤ t ∧ ∃ P' : Pair X, P'.K = P.K ∧
      P'.Δ = P.Δ + t • (0 : Divisor ℝ X) ∧ IsLc P'} :=
    ⟨by linarith [le_max_right b 0], P, rfl, by rw [smul_zero, add_zero], hP⟩
  have h := hb hmem
  linarith [le_max_left b 0]

/-- The set `{0, 1}` is in `[0, ∞)`. -/
theorem zero_one_subset_Ici : ({0, 1} : Set ℝ) ⊆ Set.Ici 0 :=
  Set.insert_subset_iff.mpr ⟨Set.mem_Ici.mpr le_rfl,
    Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr zero_le_one)⟩

/-- The coefficients of `[∞]` are in `{0, 1}`. -/
theorem single_infinity_coeffsIn :
    Divisor.CoeffsIn (Finsupp.single (infinity k) (1 : ℝ) : Divisor ℝ (projectiveLine k)) {0, 1} := by
  classical
  intro Q
  rw [Finsupp.single_apply]
  split_ifs <;> simp

variable (k) in
/-- F2 for S48: with `I = {0}`, `J = {0, 1}` and the constant sequence `1`, the hypotheses of S48 hold in dimension one. The sets satisfy the DCC since they are finite, `(ℙ¹, 0 [∞])` is lc with its coefficients in `I`, the divisor `M = [∞]` is `ℝ`-Cartier with its coefficients in `J`, and the threshold is `1`. The constant sequence is not strictly increasing. -/
theorem accLct_instance :
    ({0} : Set ℝ) ⊆ Set.Icc 0 1 ∧ ({0, 1} : Set ℝ) ⊆ Set.Ici 0 ∧ ({0} : Set ℝ).IsWF ∧
      ({0, 1} : Set ℝ).IsWF ∧
      (∃ (X : NormalVariety k) (P : Pair X) (M : Divisor ℝ X), X.dim = 1 ∧ IsLc P ∧
        P.Δ.CoeffsIn {0} ∧ 0 ≤ M ∧ IsRCartier M ∧ M.CoeffsIn {0, 1} ∧ lct P M = 1) ∧
      ¬ StrictMono (fun _ : ℕ => (1 : ℝ)) := by
  refine ⟨Set.singleton_subset_iff.mpr ⟨le_rfl, zero_le_one⟩, zero_one_subset_Ici,
    (Set.finite_singleton (0 : ℝ)).isWF, ((Set.finite_singleton (1 : ℝ)).insert 0).isWF,
    ⟨projectiveLine k, infinityPair k 0 le_rfl, Finsupp.single (infinity k) 1, projectiveLine_dim k,
      infinityPair_isLc le_rfl zero_le_one, fun Q => ?_, Finsupp.single_nonneg.mpr zero_le_one,
      isRCartier_projectiveLine _, single_infinity_coeffsIn, ?_⟩,
    fun h => (h Nat.zero_lt_one).ne rfl⟩
  · change Finsupp.single (infinity k) (0 : ℝ) Q ∈ ({0} : Set ℝ)
    rw [Finsupp.single_zero, Finsupp.zero_apply]
    exact Set.mem_singleton 0
  · rw [lct_infinityPair le_rfl zero_le_one, sub_zero]

variable (k) in
/-- S48 without the hypothesis that `I` satisfies the DCC. -/
def ACCLctNoDCC [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ n : ℕ, ∀ I J : Set ℝ, I ⊆ Set.Icc 0 1 → J ⊆ Set.Ici 0 → J.IsWF →
    ∀ a : ℕ → ℝ, (∀ i, ∃ (X : NormalVariety k) (P : Pair X) (M : Divisor ℝ X), X.dim = n ∧
      IsLc P ∧ P.Δ.CoeffsIn I ∧ 0 ≤ M ∧ IsRCartier M ∧ M.CoeffsIn J ∧ lct P M = a i) →
    ¬ StrictMono a

variable (k) in
/-- F3 for S48: without the hypothesis that `I` satisfies the DCC, the statement is false in dimension one. Take `I = [0, 1]`, `J = {0, 1}` and the pairs `(ℙ¹, cᵢ [∞])` with `cᵢ = 1 / (i + 2)`, which decrease strictly. The thresholds of `[∞]` are `1 - cᵢ`, which increase strictly. -/
theorem not_accLctNoDCC [IsAlgClosed k] [CharZero k] : ¬ ACCLctNoDCC k := by
  intro h
  have hc : ∀ i : ℕ, (0 : ℝ) ≤ 1 / ((i : ℝ) + 2) := fun i => by positivity
  have hc1 : ∀ i : ℕ, 1 / ((i : ℝ) + 2) ≤ 1 := fun i => by
    have h1 : 1 / ((i : ℝ) + 2) ≤ 1 / 1 :=
      one_div_le_one_div_of_le one_pos (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    rwa [div_one] at h1
  have hmono : StrictMono fun i : ℕ => 1 - 1 / ((i : ℝ) + 2) := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    have h1 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have h2 : 1 / (((i + 1 : ℕ) : ℝ) + 2) < 1 / ((i : ℝ) + 2) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact one_div_lt_one_div_of_lt h1 (by linarith)
    show 1 - 1 / ((i : ℝ) + 2) < 1 - 1 / (((i + 1 : ℕ) : ℝ) + 2)
    linarith
  exact h 1 (Set.Icc 0 1) {0, 1} Set.Subset.rfl zero_one_subset_Ici
    ((Set.finite_singleton (1 : ℝ)).insert 0).isWF (fun i : ℕ => 1 - 1 / ((i : ℝ) + 2))
    (fun i => ⟨projectiveLine k, infinityPair k _ (hc i), Finsupp.single (infinity k) 1,
      projectiveLine_dim k, infinityPair_isLc (hc i) (hc1 i), infinityPair_coeffsIn (hc i) (hc1 i),
      Finsupp.single_nonneg.mpr zero_le_one, isRCartier_projectiveLine _, single_infinity_coeffsIn,
      lct_infinityPair (hc i) (hc1 i)⟩)
    hmono

end ACCLct

end MinimalModel
