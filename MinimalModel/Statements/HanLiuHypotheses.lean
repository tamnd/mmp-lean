/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.Termination

/-!
# The named hypotheses of S29

The named hypotheses HL1 to HL5 of the reduction of Han and Liu, S29 `HanLiuReduction` (spec 09.2, rule 2). The theorem `MinimalModel.Reductions.hanLiu` proves S29 from them, so its status is `proved-mod` (spec 14.2). Each hypothesis is a `def … : Prop`, never an `axiom`, and each one is a published theorem. The plan is `docs/reductions/S29-han-liu.md`.

The source is J. Han and J. Liu, "On termination of flips and exceptionally non-canonical singularities", Geom. Topol. 29 (2025) 399–441, arXiv:2209.13122, Section 4.1. The proof of Theorem 1.1 of the source has two parts. The klt case runs a sequence of klt flips of dimension `d`, finds that the exceptional divisors with log discrepancy at most one and their log discrepancies become constant, and lifts the sequence to `ℚ`-factorial terminal flips. The general case uses Lemma 4.1 of the source, induction on the dimension and special termination. The hypotheses are the inputs of these two parts that are deep geometry:

* `HanLiuDimensionDescent` (HL1): Lemma 4.1 of the source, the descent of both hypotheses of S29 to lower dimensions;
* `LcTerminationOfKltTermination` (HL2): special termination in the form of Lazić, Moraga and Tsakanikas, Lemma 2.14;
* `FlipLogDiscrepancies` (HL3): the uniqueness of log discrepancies, the finiteness of `D(X, B)≤1` for a klt pair (Definition 4.2 of the source), and the behaviour of log discrepancies under a flip;
* `HanLiuEncSequence` (HL4): Lemma 4.3 of the source, with finite coefficients;
* `TerminalLiftOfFlips` (HL5): the claim in the proof of Theorem 1.1 of the source that lifts the flips to `ℚ`-factorial terminal flips.

The file also defines the termination of klt flips `KltTermination` and the sets `D(X, B)≤1` and `Γ` of the source that the hypotheses use.
-/

universe u

namespace MinimalModel

open AlgebraicGeometry

variable (k : Type u) [Field k]

/-- The termination of klt flips in dimension `n`: for each projective klt pair of dimension `n`, each sequence of `(K + Δ)`-flips is finite. This is the klt case of S20 `Termination`, the first part of the proof of Theorem 1.1 of Han and Liu. -/
def KltTermination [IsAlgClosed k] [CharZero k] (n : ℕ) : Prop :=
  ∀ A : PairModel k, A.X.dim = n → IsKlt A.P → ¬ HasInfiniteFlips A

variable {k}

/-- The set `D(X, Δ)≤1` of Han and Liu, Definition 4.2: the divisorial valuations of `k(X)` that are exceptional over `X` and whose log discrepancy is at most one. -/
def exceptionalDivisorsLeOne {X : NormalVariety k} (P : Pair X) : Set (Valuation (FF X) VZ) :=
  {v | IsDivisorial v ∧ IsExceptional v ∧ ∃ a, LogDiscrepancyIs P v a ∧ a ≤ 1}

/-- The set `Γ` of Han and Liu, Lemma 4.3: the log discrepancies of the divisorial valuations exceptional over `X` that lie in `[0, 1]`. -/
def exceptionalLogDiscrepanciesLeOne {X : NormalVariety k} (P : Pair X) : Set ℝ :=
  {a | ∃ v, IsDivisorial v ∧ IsExceptional v ∧ LogDiscrepancyIs P v a} ∩ Set.Icc 0 1

variable (k)

/-- HL1, a named hypothesis of S29: Han and Liu, Lemma 4.1. Let `d ≥ 2`. (1) The ACC for the global mlds of enc pairs with finite coefficients in dimension `d` implies the same ACC in each dimension `m ≤ d`. (2) The termination of `ℚ`-factorial terminal flips in dimension `d` implies the same termination in each dimension `m ≤ d`. The source proves both with the product by an elliptic curve `C`: `(X × C, B × C)` is enc with the same mld when `(X, B)` is enc, by KM98 Proposition 2.36 and Chen and Han, Lemma 3.3 (part 1), and a sequence of flips of `(X, B)` gives a sequence of flips of `(X × C, B × C)` (part 2). -/
def HanLiuDimensionDescent [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (EncMldACC k d → ∀ m ≤ d, EncMldACC k m) ∧
      (QFactorialTerminalTermination k d → ∀ m ≤ d, QFactorialTerminalTermination k m)

/-- HL2, a named hypothesis of S29: special termination reduces lc flips to klt flips. If each sequence of klt flips of dimension at most `d` terminates, then each sequence of lc flips of dimension `d` terminates. This is Lemma 2.14 of V. Lazić, J. Moraga and N. Tsakanikas, "Special termination for log canonical pairs", arXiv:2007.06458, from O. Fujino, "Foundations of the minimal model program", Lemmas 4.3.8 and 4.9.3. The source asks only for `ℚ`-factorial klt pairs, so this form, which asks for all klt pairs, is weaker. Han and Liu use it in the last paragraph of the proof of Theorem 1.1, with Shokurov 2004 Corollary 4, Fujino 2007, Chen and Tsakanikas Lemma 2.17(1) and Han and Li 2022. -/
def LcTerminationOfKltTermination [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ d : ℕ, (∀ m ≤ d, KltTermination k m) → Termination k d

/-- HL3, a named hypothesis of S29: log discrepancies and flips. Three standard facts.

1. The log discrepancy of a valuation does not depend on the choices in `LogDiscrepancyIs`: it is `a(E, X, Δ)`, which depends only on `E` (KM98 Definition 2.25).
2. For a klt pair, `D(X, Δ)≤1` is finite: only finitely many exceptional divisors have discrepancy at most zero (KM98 Proposition 2.36(2); Han and Liu, Definition 4.2).
3. Let `s` be a step from `A` to `B` whose contraction `f` is small, a flip. Then `X_B` has the dimension of `X_A`, and the flip is a birational map `σ` over the base. It is small, so a divisorial valuation is exceptional over `X_A` when it is exceptional over `X_B`. The log discrepancies do not decrease: `a(E, X_A, Δ_A) ≤ a(E, X_B, Δ_B)` for each divisorial valuation `E` (KM98 Lemma 3.38; Chen and Tsakanikas, "On the termination of flips for log canonical generalized pairs", Acta Math. Sin. 39 (2023), Lemma 2.17). -/
def FlipLogDiscrepancies [IsAlgClosed k] [CharZero k] : Prop :=
  (∀ (X : NormalVariety k) (P : Pair X) (v : Valuation (FF X) VZ) (a b : ℝ),
      LogDiscrepancyIs P v a → LogDiscrepancyIs P v b → a = b) ∧
    (∀ (X : NormalVariety k) (P : Pair X), IsKlt P → (exceptionalDivisorsLeOne P).Finite) ∧
    ∀ (A B : PairModel k) (s : MMPStepData A B), IsSmallHom s.f →
      B.X.dim = A.X.dim ∧ ∃ σ : FF B.X ≃ₐ[k] FF A.X, IsBirMapOver s.f s.g σ ∧
        ∀ v : Valuation (FF B.X) VZ, IsDivisorial v →
          (IsExceptional v → IsExceptional (v.comap σ.symm.toRingHom)) ∧
            ∀ b, LogDiscrepancyIs B.P v b →
              ∃ a, LogDiscrepancyIs A.P (v.comap σ.symm.toRingHom) a ∧ a ≤ b

/-- HL4, a named hypothesis of S29: Han and Liu, Lemma 4.3, with finite coefficients. Let `Γ ⊆ [0, 1]` be finite and `N` a natural number. Let `(X_i, B_i)` be klt pairs of dimension `d` with coefficients in `Γ`, and `Γ_i` the set of their exceptional log discrepancies in `[0, 1]`. Assume `1 ≤ #Γ_i ≤ N` for each `i`, that `⋃ Γ_i` satisfies the DCC, and that `⋃ Γ_i` does not satisfy the ACC. Then there are a finite set `Γ' ⊆ [0, 1]` and enc pairs of dimension `d` with coefficients in `Γ'` whose global mlds form a strictly increasing sequence. The source also gives that the enc pairs are `ℚ`-factorial and that their mlds bound those of `(X_i, B_i)`; this form drops both. The proof of the source uses Liu 2018, Lemma 5.3, and extractions of divisors. -/
def HanLiuEncSequence [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ (d N : ℕ) (Γ : Set ℝ), Γ ⊆ Set.Icc 0 1 → Γ.Finite →
    ∀ (X : ℕ → NormalVariety k) (P : ∀ i, Pair (X i)),
      (∀ i, (X i).dim = d) → (∀ i, IsKlt (P i)) → (∀ i, (P i).Δ.CoeffsIn (insert 0 Γ)) →
      (∀ i, 1 ≤ (exceptionalLogDiscrepanciesLeOne (P i)).ncard ∧
        (exceptionalLogDiscrepanciesLeOne (P i)).ncard ≤ N) →
      (⋃ i, exceptionalLogDiscrepanciesLeOne (P i)).IsWF →
      ¬ (⋃ i, exceptionalLogDiscrepanciesLeOne (P i)).WellFoundedOn (· > ·) →
      ∃ Γ' : Set ℝ, Γ' ⊆ Set.Icc 0 1 ∧ Γ'.Finite ∧ ∃ a : ℕ → ℝ, StrictMono a ∧
        ∀ j, ∃ (X' : NormalVariety k) (P' : Pair X'), X'.dim = d ∧ IsEnc P' ∧
          P'.Δ.CoeffsIn (insert 0 Γ') ∧ globalMld P' = (a j : WithBot ℝ)

/-- HL5, a named hypothesis of S29: the claim in the proof of Theorem 1.1 of Han and Liu. Let `(X_i, B_i)` be a sequence of klt flips of dimension `d`, with the steps `s i` and the birational maps `σ i` of the flips. Assume that each exceptional divisor `E` over `X_i` with `a(E, X_i, B_i) ≤ 1` has the same log discrepancy on `X_{i+1}`. Then there is a projective `ℚ`-factorial terminal pair of dimension `d` with an infinite sequence of flips. The source extracts the divisors `E₁, …, E_k` of `D(X_0, B_0)≤1` on a `ℚ`-factorial model `Y_0` (Birkar, Cascini, Hacon and McKernan, Corollary 1.4.3), so that `(Y_0, B_{Y_0})` is terminal, and runs the `(K + B_{Y_i})`-MMP over the base of each flip. That MMP has at least one step and consists of flips, since no `E_l` is contracted. Chen and Tsakanikas, Lemma 2.18, is a similar lifting. -/
def TerminalLiftOfFlips [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ (d : ℕ) (model : ℕ → PairModel k) (s : ∀ i, MMPStepData (model i) (model (i + 1)))
    (σ : ∀ i, FF (model (i + 1)).X ≃ₐ[k] FF (model i).X),
    (∀ i, (model i).X.dim = d) → (∀ i, IsKlt (model i).P) → (∀ i, IsSmallHom (s i).f) →
    (∀ i, IsBirMapOver (s i).f (s i).g (σ i)) →
    (∀ i, ∀ v ∈ exceptionalDivisorsLeOne (model i).P, ∀ a,
      LogDiscrepancyIs (model i).P v a →
        LogDiscrepancyIs (model (i + 1)).P (v.comap (σ i).toRingHom) a) →
    ∃ A : PairModel k, A.X.dim = d ∧ IsQFactorial A.X ∧ IsTerminal A.P ∧ HasInfiniteFlips A

end MinimalModel
