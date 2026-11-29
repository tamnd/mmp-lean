/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.Basic

/-!
# Family H: other settings

The statements of family H of spec 06.2.2 that are planned at S4: the minimal model program for lc 3-folds over a perfect field of positive characteristic (S58).

## The choices

* The field `k` is perfect of characteristic `p`, and the statement asks `5 ≤ p` (spec 06.2.3). The other families assume `[IsAlgClosed k] [CharZero k]`.
* The vocabulary of `Basic.lean` works over any field. The intersection numbers count each place of a curve with its degree over `k`, so they are the degrees over `k`, as in the source.
* The source proves that some program terminates (HNT Theorem 1.1). So the statement asks for one complete program, not for the termination of every program. This is the weaker form of spec 06.2.3, and it is not the form of S18.
* The statement is the absolute case: the base is `Spec k`, and the pair is projective over `k`.
-/

universe u

namespace MinimalModel

open AlgebraicGeometry CategoryTheory

/-- S58, the minimal model program for lc 3-folds in positive characteristic. Let `k` be a perfect field of characteristic `p ≥ 5`, and let `(X, Δ)` be a projective lc pair of dimension 3 over `k`, with a boundary `Δ` with real coefficients. Then some `(K + Δ)`-program from `(X, Δ)` ends: there is a finite sequence of divisorial contractions and flips that ends with a minimal model or a Mori fibre space.

For `p > 5` this is Hashizume, Nakamura and Tanaka, Minimal model program for log canonical threefolds in positive characteristic, Math. Res. Lett. 27 (2020), arXiv:1711.10706, Theorem 1.1 with `Z = Spec k`. The steps of their program are the steps of Fujino (their 4.9.1), which are the steps of `MMPStepData`. For `p = 5`, Hacon and Witaszek, The minimal model program for threefolds in characteristic five, Duke Math. J. 171 (2022), arXiv:1911.12895, prove the existence of flips for `ℚ`-factorial dlt 3-folds (Theorem 1.1), and they say that the results of HNT extend to characteristic five with this theorem (Section 1). -/
def CharP3foldLcMMP (k : Type u) [Field k] [PerfectField k] (p : ℕ) [CharP k p] : Prop :=
  5 ≤ p → ∀ A : PairModel k, A.X.dim = 3 → IsLc A.P → ∃ q : Program A, q.IsComplete

end MinimalModel
