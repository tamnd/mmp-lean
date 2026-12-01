/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.AffineLinePairs
import MinimalModel.Fidelity.Places
import MinimalModel.Fidelity.ProjectiveLinePrincipal
import MinimalModel.Statements.Termination

/-!
# Fidelity check F4 for S49 and S50: the minimal log discrepancy on a curve

Check F4 of spec 06.3, the triviality attack, for the statements S49 (`MinimalModel.ACCMld`) and S50 (`MinimalModel.LSCMld`) of milestone S0. Both statements are about the minimal log discrepancy `mld P x`. It is the infimum of the log discrepancies of the divisorial valuations with centre `x`. If no valuation had a log discrepancy, then `mld P x` would be `sInf ∅ = 0` at each point. S49 and S50 would then hold for a trivial reason: the sequence of mlds is constant, and the set of closed points with `mld > t` is empty or all of them. This file blocks that attack. It computes the mld at each prime divisor of a curve, and shows that it takes two values on `(𝔸¹, c [0])`.

* The log discrepancy of the valuation `ord_Q` of a prime divisor `Q` is `1 - Δ Q` (`logDiscrepancyIs_primeValuation`). The proof writes `K + Δ` near `Q` as a combination of divisors of rational functions (`exists_local_expression`).
* On a curve, `ord_Q` is divisorial (`isDivisorial_primeValuation`), and each log discrepancy of a valuation with centre `Q` is `1 - Δ Q` (`LogDiscrepancyIs.eq_of_isCentre`). So `mld P Q = 1 - Δ Q` when `Δ Q ≤ 1` (`mld_eq_of_dim_eq_one`).
* On `(𝔸¹, c [0])`, the mld is `1 - c` at the closed point `0` and `1` at the closed point `1` (`affineLinePair_mld_zero` and `affineLinePair_mld_one`).
* S50: for `(𝔸¹, ½ [0])` and `t = ¾`, each open set in the conclusion of S50 contains the point `1` and not the point `0` (`lscMld_conclusion_affineLine`). So the conclusion is not met by the empty set or by the whole space.
* S49: without the hypothesis that `I` satisfies the DCC, S49 fails in dimension one. The coefficients `1 / (i + 2)` give the strictly increasing mlds `1 - 1 / (i + 2)` (`exists_strictMono_mld_dim_one`). So the conclusion of S49 is not vacuous, and the DCC hypothesis is used.
-/

universe u

open AlgebraicGeometry CategoryTheory Order Polynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

/-! ## The log discrepancy of a prime divisor -/

/-- An `ℝ`-Cartier divisor is, near each point `x`, a real combination of divisors of rational functions: there are an open set `U ∋ x`, reals `r i` and nonzero functions `h i` with `D Q = ∑ r i * ord_Q (h i)` for each prime divisor `Q` in `U`. -/
theorem exists_local_expression {D : Divisor ℝ X} (hD : IsRCartier D) (x : X.toScheme) :
    ∃ U : X.toScheme.Opens, x ∈ U ∧ ∃ (N : ℕ) (r : Fin N → ℝ) (h : Fin N → FF X), (∀ i, h i ≠ 0) ∧
      ∀ Q : PrimeDivisor X, Q.1 ∈ U → D Q = ∑ i, r i * (ordAt (h i) Q : ℝ) := by
  induction hD using Submodule.span_induction with
  | mem D hD =>
    obtain ⟨E, hE, rfl⟩ := hD
    obtain ⟨U, hxU, φ, hφ, hdiv⟩ := hE x
    refine ⟨U, hxU, 1, fun _ => 1, fun _ => φ, fun _ => hφ, fun Q hQ => ?_⟩
    simp [Divisor.toReal, hdiv Q hQ]
  | zero => exact ⟨⊤, trivial, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun Q _ => by simp⟩
  | add D D' _ _ hD hD' =>
    obtain ⟨U, hxU, N, r, h, hh, hU⟩ := hD
    obtain ⟨U', hxU', N', r', h', hh', hU'⟩ := hD'
    refine ⟨U ⊓ U', ⟨hxU, hxU'⟩, N + N', Fin.append r r', Fin.append h h', ?_, fun Q hQ => ?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        exact hh j
      · rw [Fin.append_right]
        exact hh' j
    · rw [Finsupp.add_apply, hU Q hQ.1, hU' Q hQ.2, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
  | smul c D _ hD =>
    obtain ⟨U, hxU, N, r, h, hh, hU⟩ := hD
    refine ⟨U, hxU, N, fun i => c * r i, h, hh, fun Q hQ => ?_⟩
    rw [Finsupp.smul_apply, hU Q hQ, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The order of the form of a canonical divisor `K` along the valuation of a prime divisor `Q` is `K Q`. -/
theorem formOrd_primeValuation (K : CanonicalDivisor X) (Q : PrimeDivisor X) :
    FormOrd (primeValuation Q) K.ω (K.K Q) := by
  intro g hg
  rw [(isCentre_primeValuation Q).integer_eq (exists_primeValuation_eq Q), K.isDiv.2 Q g hg,
    primeValuation_eq Q hg, WithZero.exp_le_exp]
  omega

/-- The log discrepancy of the valuation of a prime divisor `Q` is `1 - Δ Q`. -/
theorem logDiscrepancyIs_primeValuation (P : Pair X) (Q : PrimeDivisor X) :
    LogDiscrepancyIs P (primeValuation Q) (1 - P.Δ Q) := by
  obtain ⟨U, hQU, N, r, h, hh, hU⟩ := exists_local_expression P.rCartier Q.1
  refine ⟨Q.1, isCentre_primeValuation Q, U, hQU, N, r, h, fun i => ordAt (h i) Q, P.K.K Q,
    fun i => primeValuation_eq Q (hh i), formOrd_primeValuation P.K Q, fun Q' hQ' => hU Q' hQ', ?_⟩
  have h1 := hU Q hQU
  simp only [Finsupp.add_apply, Divisor.toReal, Finsupp.mapRange_apply] at h1
  rw [← h1]
  ring

/-- Let `v` take the value `exp (-1)` and have the centre `Q`, a prime divisor. Then each log discrepancy of `v` is `1 - Δ Q`. -/
theorem LogDiscrepancyIs.eq_of_isCentre {P : Pair X} {v : Valuation (FF X) VZ}
    (hπ : ∃ π, v π = WithZero.exp (-1 : ℤ)) {Q : PrimeDivisor X} (hQ : IsCentre v Q.1) {A : ℝ}
    (hA : LogDiscrepancyIs P v A) : A = 1 - P.Δ Q := by
  obtain ⟨x, hx, U, hxU, N, r, h, e, m, hhe, hm, hKΔ, rfl⟩ := hA
  have hQU : Q.1 ∈ U := by
    rw [← hx.eq hQ]
    exact hxU
  have he : ∀ i, e i = ordAt (h i) Q := fun i => by
    have h0 : h i ≠ 0 := by
      intro h0
      have h3 := hhe i
      rw [h0, map_zero] at h3
      exact WithZero.exp_ne_zero h3.symm
    have h3 := (hhe i).symm.trans (hQ.valuation_eq_exp hπ h0)
    rw [WithZero.exp_inj, neg_inj] at h3
    exact h3
  have hmK : m = P.K.K Q := hQ.formOrd_eq hπ P.K.isDiv hm
  have hs : ∑ i, r i * (e i : ℝ) = P.KΔ Q := by
    rw [hKΔ Q hQU]
    exact Finset.sum_congr rfl fun i _ => by rw [he i]
  rw [hs, hmK]
  simp only [Pair.KΔ, Finsupp.add_apply, Divisor.toReal, Finsupp.mapRange_apply]
  ring

/-- On a variety of dimension one, the valuation of a prime divisor is divisorial. The residue field condition asks for no element, as `dim X - 1 = 0`. -/
theorem isDivisorial_primeValuation (hX : X.dim = 1) (Q : PrimeDivisor X) :
    IsDivisorial (primeValuation Q) := by
  have hk : ∀ c : k, c ≠ 0 → primeValuation Q (algebraMap k (FF X) c) = 1 := fun c hc => by
    rw [primeValuation_eq Q ((_root_.map_ne_zero _).mpr hc), ordAt_algebraMap c Q, neg_zero,
      WithZero.exp_zero]
  have : IsEmpty (Fin (X.dim - 1)) := ⟨fun i => by have := i.2; omega⟩
  refine ⟨hk, exists_primeValuation_eq Q, fun _ => 0, fun _ => by simp, fun p hp => ?_⟩
  rw [MvPolynomial.eq_C_of_isEmpty p, MvPolynomial.aeval_C]
  refine hk _ fun h0 => hp ?_
  rw [MvPolynomial.eq_C_of_isEmpty p, h0, map_zero]

/-- On a variety of dimension one, the mld at a prime divisor `Q` with `Δ Q ≤ 1` is `1 - Δ Q`. The valuation of `Q` is the only divisorial valuation with centre `Q`, up to its log discrepancy. -/
theorem mld_eq_of_dim_eq_one (hX : X.dim = 1) (P : Pair X) (Q : PrimeDivisor X) (hQ : P.Δ Q ≤ 1) :
    mld P Q.1 = ((1 - P.Δ Q : ℝ) : WithBot ℝ) := by
  have hS : {A | ∃ v, IsDivisorial v ∧ IsCentre v Q.1 ∧ LogDiscrepancyIs P v A} = {1 - P.Δ Q} := by
    ext A
    refine ⟨fun ⟨v, hv, hc, hA⟩ => hA.eq_of_isCentre hv.2.1 hc, fun hA => ?_⟩
    rw [Set.mem_singleton_iff] at hA
    subst hA
    exact ⟨primeValuation Q, isDivisorial_primeValuation hX Q, isCentre_primeValuation Q,
      logDiscrepancyIs_primeValuation P Q⟩
  have hneg : ¬ ∃ v A, IsDivisorial v ∧ IsCentre v Q.1 ∧ LogDiscrepancyIs P v A ∧ A < 0 := by
    rintro ⟨v, A, hv, hc, hA, hneg⟩
    rw [hA.eq_of_isCentre hv.2.1 hc] at hneg
    linarith
  unfold mld
  rw [ite_eq_right hneg, hS, csInf_singleton]

/-! ## The mld on `(𝔸¹, c [0])` -/

/-- The point `r` of the affine line is closed. -/
theorem isClosed_pointAt (r : k) : IsClosed ({pointAt r} : Set (affineLine k).toScheme) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal (toPrime (pointAt r))).mpr
    (PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C r))

/-- The point `0` of the affine line is closed. -/
theorem isClosed_zeroPoint : IsClosed ({zeroPoint k} : Set (affineLine k).toScheme) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal (toPrime (zeroPoint k))).mpr
    (PrincipalIdealRing.isMaximal_of_irreducible irreducible_X)

/-- The prime divisors `[1]` and `[0]` of the affine line are distinct. -/
theorem pointDivisor_one_ne_zeroDivisor : pointDivisor (1 : k) ≠ zeroDivisor k := fun h => by
  have h1 : (X - C 1 : k[X]) ∈ (toPrime (pointDivisor (1 : k)).1).asIdeal :=
    Ideal.subset_span rfl
  rw [h] at h1
  change (X - C 1 : k[X]) ∈ Ideal.span {X} at h1
  rw [Ideal.mem_span_singleton, X_dvd_iff] at h1
  simp at h1

variable (k)

/-- The mld of `(𝔸¹, c [0])` at the closed point `0` is `1 - c`, for `0 ≤ c ≤ 1`. -/
theorem affineLinePair_mld_zero {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    mld (affineLinePair k c hc) (zeroPoint k) = ((1 - c : ℝ) : WithBot ℝ) := by
  rw [show zeroPoint k = (zeroDivisor k).1 from rfl,
    mld_eq_of_dim_eq_one (affineLine_dim k) _ _ (by simpa [affineLinePair] using hc1)]
  simp [affineLinePair]

/-- The mld of `(𝔸¹, c [0])` at the closed point `1` is `1`. -/
theorem affineLinePair_mld_one {c : ℝ} (hc : 0 ≤ c) :
    mld (affineLinePair k c hc) (pointAt (1 : k)) = ((1 : ℝ) : WithBot ℝ) := by
  have hne := (pointDivisor_one_ne_zeroDivisor (k := k)).symm
  rw [show pointAt (1 : k) = (pointDivisor (1 : k)).1 from rfl,
    mld_eq_of_dim_eq_one (affineLine_dim k) _ _ (by simp [affineLinePair, hne])]
  simp [affineLinePair, hne]

/-- F4 for S50: the mld is not constant on the closed points of an lc pair. Take `(𝔸¹, ½ [0])`, of dimension one, and `t = ¾`. Each set `U` that meets the conclusion of S50 contains the closed point `1`, where the mld is `1`, and not the closed point `0`, where the mld is `½`. So the conclusion is not met by `∅` or by the whole space. -/
theorem lscMld_conclusion_affineLine (U : Set (affineLine k).toScheme)
    (hU : ∀ x : (affineLine k).toScheme, IsClosed ({x} : Set (affineLine k).toScheme) →
      (x ∈ U ↔ ((3 / 4 : ℝ) : WithBot ℝ) < mld (affineLinePair k (1 / 2) (by norm_num)) x)) :
    pointAt (1 : k) ∈ U ∧ zeroPoint k ∉ U := by
  refine ⟨(hU _ (isClosed_pointAt 1)).mpr ?_, fun h => ?_⟩
  · rw [affineLinePair_mld_one, WithBot.coe_lt_coe]
    norm_num
  · have h1 := (hU _ isClosed_zeroPoint).mp h
    rw [affineLinePair_mld_zero k _ (by norm_num), WithBot.coe_lt_coe] at h1
    norm_num at h1

/-- F4 for S49: the pair `(𝔸¹, ½ [0])` is lc of dimension one, so it is in the class of S50. -/
theorem affineLinePair_half_hypotheses :
    (affineLine k).dim = 1 ∧ IsLc (affineLinePair k (1 / 2) (by norm_num)) :=
  ⟨affineLine_dim k, affineLinePair_isLc k _ (by norm_num)⟩

/-- F4 for S49: without the DCC on the set `I` of coefficients, the conclusion of S49 fails in dimension one. Let `I` be `0` and the numbers `1 / (i + 2)`. The pairs `(𝔸¹, 1 / (i + 2) [0])` are lc, with coefficients in `I`, and their mlds `1 - 1 / (i + 2)` at the closed point `0` increase strictly. So the conclusion of S49 is not vacuous, and its DCC hypothesis is used. -/
theorem exists_strictMono_mld_dim_one :
    ∃ I : Set ℝ, I ⊆ Set.Icc 0 1 ∧ ∃ a : ℕ → ℝ, StrictMono a ∧
      ∀ i, ∃ (X : NormalVariety k) (P : Pair X) (x : X.toScheme), X.dim = 1 ∧
        IsLc P ∧ P.Δ.CoeffsIn I ∧ IsClosed ({x} : Set X.toScheme) ∧ mld P x = (a i : WithBot ℝ) := by
  have hpos : ∀ i : ℕ, (0 : ℝ) ≤ 1 / ((i : ℝ) + 2) := fun i => by positivity
  have hle : ∀ i : ℕ, 1 / ((i : ℝ) + 2) ≤ 1 := fun i => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  refine ⟨insert 0 (Set.range fun i : ℕ => 1 / ((i : ℝ) + 2)), ?_, fun i => 1 - 1 / ((i : ℝ) + 2),
    ?_, fun i => ⟨affineLine k, affineLinePair k _ (hpos i), zeroPoint k, affineLine_dim k,
      affineLinePair_isLc k _ (hle i), fun Q => ?_, isClosed_zeroPoint, affineLinePair_mld_zero k _ (hle i)⟩⟩
  · rintro x (rfl | ⟨i, rfl⟩)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨hpos i, hle i⟩
  · intro i j hij
    have hij' : (i : ℝ) < j := by exact_mod_cast hij
    have : 1 / ((j : ℝ) + 2) < 1 / ((i : ℝ) + 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    simp only
    linarith
  · by_cases hQ : Q = zeroDivisor k
    · subst hQ
      exact Set.mem_insert_of_mem _ ⟨i, by simp [affineLinePair]⟩
    · rw [show (affineLinePair k _ (hpos i)).Δ Q = 0 by simp [affineLinePair, Ne.symm hQ]]
      exact Set.mem_insert _ _

end MinimalModel
