/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.Foliations

/-!
# Family H: other settings

The statements of family H of spec 06.2.2: the minimal model program for lc 3-folds over a perfect field of positive characteristic (S58, planned at S4), and the minimal model program for algebraically integrable foliations (S60, planned at S6). The vocabulary of S60 is in `Foliations.lean`.

## The choices

* The field `k` is perfect of characteristic `p`, and the statement asks `5 ≤ p` (spec 06.2.3). The other families assume `[IsAlgClosed k] [CharZero k]`.
* The vocabulary of `Basic.lean` works over any field. The intersection numbers count each place of a curve with its degree over `k`, so they are the degrees over `k`, as in the source.
* The source proves that some program terminates (HNT Theorem 1.1). So the statement asks for one complete program, not for the termination of every program. This is the weaker form of spec 06.2.3, and it is not the form of S18.
* The statement S58 is the absolute case: the base is `Spec k`, and the pair is projective over `k`.
* S60 is over an algebraically closed field of characteristic zero, as the other families are. The source works over `ℂ`.
* S60 is the absolute case of LMX25 Theorem 1.4: the base `U` is `Spec k`, and `X` is projective over `k`.
* The source says that some `(K_ℱ + B)`-program with scaling of an ample divisor runs, and that each such program ends with a Mori fibre space. S60 says this for each program with scaling of each ample divisor: no such program is infinite, and at the last model of each finite one, there is a Mori fibre space or one more step with scaling. Each projective variety has an ample divisor, so some such program is complete.
-/

universe u

namespace MinimalModel

open AlgebraicGeometry CategoryTheory

/-- S58, the minimal model program for lc 3-folds in positive characteristic. Let `k` be a perfect field of characteristic `p ≥ 5`, and let `(X, Δ)` be a projective lc pair of dimension 3 over `k`, with a boundary `Δ` with real coefficients. Then some `(K + Δ)`-program from `(X, Δ)` ends: there is a finite sequence of divisorial contractions and flips that ends with a minimal model or a Mori fibre space.

For `p > 5` this is Hashizume, Nakamura and Tanaka, Minimal model program for log canonical threefolds in positive characteristic, Math. Res. Lett. 27 (2020), arXiv:1711.10706, Theorem 1.1 with `Z = Spec k`. The steps of their program are the steps of Fujino (their 4.9.1), which are the steps of `MMPStepData`. For `p = 5`, Hacon and Witaszek, The minimal model program for threefolds in characteristic five, Duke Math. J. 171 (2022), arXiv:1911.12895, prove the existence of flips for `ℚ`-factorial dlt 3-folds (Theorem 1.1), and they say that the results of HNT extend to characteristic five with this theorem (Section 1). -/
def CharP3foldLcMMP (k : Type u) [Field k] [PerfectField k] (p : ℕ) [CharP k p] : Prop :=
  5 ≤ p → ∀ A : PairModel k, A.X.dim = 3 → IsLc A.P → ∃ q : Program A, q.IsComplete

/-- S60, the minimal model program for algebraically integrable foliations. Let `(X, ℱ, B)` be a projective lc foliated triple with `ℱ` algebraically integrable, such that `(X, Δ)` is klt for some `Δ` with `0 ≤ Δ ≤ B`. Assume that `K_ℱ + B` is not pseudo-effective. Then each `(K_ℱ + B)`-program with scaling of an ample `ℝ`-divisor ends with a Mori fibre space: no such program is infinite, and at the last model of each finite one, there is a Mori fibre space or one more step with scaling.

This is Liu, Meng and Xie, Minimal model program for algebraically integrable foliations on klt varieties, Compositio Math. 161 (2025), arXiv:2404.01559, Theorem 1.4, with `U = Spec k`. The steps exist by their Theorem 1.2. The divisor `C i` on the model `i` is the strict transform of the ample divisor `C 0`. -/
def AlgIntFoliationMMP (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ A : FoliatedModel k, IsFoliatedLc A.P → (∃ P₀ : Pair A.X, IsKlt P₀ ∧ P₀.Δ ≤ A.P.B) →
    ¬ IsPseudoEffective A.P.KFB →
    ∀ (model : ℕ → FoliatedModel k) (C : ∀ i, Divisor ℝ (model i).X), model 0 = A →
      IsAmple (C 0) →
      (¬ ∀ i, IsFoliatedScalingStep (model i) (model (i + 1)) (C i) (C (i + 1))) ∧
      ∀ n : ℕ, (∀ i < n, IsFoliatedScalingStep (model i) (model (i + 1)) (C i) (C (i + 1))) →
        IsFoliatedMoriFibreSpace (model n) ∨
          ∃ (B : FoliatedModel k) (C' : Divisor ℝ B.X), IsFoliatedScalingStep (model n) B (C n) C'

end MinimalModel
