/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.Abundance

/-!
# Tier T9: non-vanishing and dlt extension give good minimal models

The statement of the row T9-04 of spec 07.10:

* `DHPReduction` (T9-04): the consequence of the DLT extension conjecture and of non-vanishing that Demailly, Hacon and Păun use gives good minimal models of klt pairs (Demailly, Hacon and Păun, Extension theorems, non-vanishing and the existence of good minimal models, Acta Math. 210 (2013), arXiv:1012.0493, Theorems 1.4 and 7.1).

The helper definitions `DltBoundaryNonVanishing` and `KltGoodMinimalModels` are the hypothesis and the conclusion of this statement. They are definitions, not claims.

The source states its hypotheses with semi-log canonical and semi-dlt pairs (Conjecture 1.2 for these pairs) and with the restriction map of sections to the reduced boundary (Conjecture 1.3). The reduced boundary of a dlt pair is a reducible scheme that is not normal in general. The vocabulary of `Basic.lean` has neither non-normal varieties nor the sections of a sheaf on a subscheme, so neither conjecture can be written here faithfully. The proof of Theorem 7.1 of the source uses the two conjectures at one point only, and `DltBoundaryNonVanishing` is the statement that it uses there. The docstring of `DHPReduction` says how this differs from the source.

Each definition has a body, and the file uses none of the escape hatches of spec 09.2.
-/

universe u

namespace MinimalModel

open AlgebraicGeometry CategoryTheory

variable (k : Type u) [Field k]

/-- The non-vanishing of `K + Δ` off a component of the reduced boundary, in dimension `n`. Let `(X, Δ)` be a projective `ℚ`-factorial dlt pair of dimension `n` whose boundary has rational coefficients, such that `K + Δ` is nef and the reduced boundary `S = ⌊Δ⌋` is not zero. Let `D ≥ 0` with `K + Δ ∼_ℝ D` such that each component of `S` is a component of `D`. Then there is `D' ≥ 0` with `K + Δ ∼_ℝ D'` such that some component of `S` is not a component of `D'`.

This is the consequence of two conjectures of Demailly, Hacon and Păun (Acta Math. 210 (2013), arXiv:1012.0493) that the proof of their Theorem 7.1 uses. Non-vanishing in dimension `n - 1` for semi-dlt pairs (Conjecture 1.2) gives a nonzero section of `m (K_S + B_S) = m (K + Δ)|_S` for some `m > 0`, since `K + Δ` is nef. The DLT extension conjecture in dimension `n` (Conjecture 1.3) lifts it to a section of `m (K + Δ)` on `X`, whose divisor `m D'` does not contain `S`. The conjecture asks for `K + Δ ∼_ℚ D` with `S ⊆ Supp D`. Since `K + Δ` has rational coefficients, a divisor `D` as above gives such a `ℚ`-divisor with the same support. This is a conjecture, written here as the hypothesis of `DHPReduction`. -/
def DltBoundaryNonVanishing [IsAlgClosed k] [CharZero k] (n : ℕ) : Prop :=
  ∀ A : PairModel k, A.X.dim = n → IsQFactorial A.X → IsDlt A.P → A.P.IsRationalBoundary →
    IsNef A.I A.P.KΔ → (∃ P, A.P.Δ P = 1) →
    ∀ D : Divisor ℝ A.X, 0 ≤ D → RLinEquiv A.P.KΔ D → (∀ P, A.P.Δ P = 1 → D P ≠ 0) →
      ∃ D' : Divisor ℝ A.X, 0 ≤ D' ∧ RLinEquiv A.P.KΔ D' ∧ ∃ P, A.P.Δ P = 1 ∧ D' P = 0

/-- The existence of good minimal models of klt pairs with `κ(K + Δ) ≥ 0` in dimension `n` (Demailly, Hacon and Păun, arXiv:1012.0493, the conclusion of Theorem 7.1). Each projective klt pair of dimension `n` whose boundary has rational coefficients, such that `K + Δ` is `ℝ`-linearly equivalent to an effective divisor, has a minimal model in the sense of KM98 Definition 3.50 on which `K + Δ` is semiample. This is a conjecture, written here as the conclusion of `DHPReduction`. -/
def KltGoodMinimalModels [IsAlgClosed k] [CharZero k] (n : ℕ) : Prop :=
  ∀ A : PairModel k, A.X.dim = n → IsKlt A.P → A.P.IsRationalBoundary → IsREffective A.P.KΔ →
    ∃ B, IsMinimalModel A B ∧ IsSemiample B.P.KΔ

/-- T9-04, non-vanishing and dlt extension give good minimal models (Demailly, Hacon and Păun, Extension theorems, non-vanishing and the existence of good minimal models, Acta Math. 210 (2013), arXiv:1012.0493, Theorem 7.1, from which Theorem 1.4 follows). Assume `DltBoundaryNonVanishing` in each dimension at most `n`. Then each projective klt pair of dimension `n` whose boundary has rational coefficients and with `K + Δ` `ℝ`-linearly equivalent to an effective divisor has a good minimal model (`KltGoodMinimalModels`).

What the Lean form changes:
* The source assumes the DLT extension conjecture (Conjecture 1.3) in dimension `n` and non-vanishing (Conjecture 1.2) in dimension `n - 1` for semi-dlt pairs. These two give `DltBoundaryNonVanishing` in dimension `n`, and the proof of Theorem 7.1 uses them only through it, on the dlt model `(X', S' + B')` at its end. The source states its hypotheses for semi-dlt pairs, which the vocabulary cannot express, so the statement assumes this consequence in their place.
* The proof of the source is an induction on the dimension, which uses the conclusion in dimension `n - 1`. The statement assumes the hypothesis in each dimension at most `n`, so that the induction runs inside the statement.
* Theorem 1.4 of the source also assumes non-vanishing in dimension `n` (Conjecture 1.2), which turns pseudo-effective into `κ ≥ 0` and gives Conjecture 1.1 in dimension `n`. The statement keeps `κ ≥ 0` as a hypothesis, as Theorem 7.1 does. With `NonVanishing k n` for klt pairs it gives Theorem 1.4.
* The source writes `∼_ℚ` for `ℚ`-divisors. Here `Δ` has rational coefficients and the statement uses `∼_ℝ`. For a `ℚ`-divisor, `ℝ`-linear equivalence to an effective divisor gives `ℚ`-linear equivalence to an effective `ℚ`-divisor with the same support.
* The minimal models of the source (Section 2.3) are birational contractions to a `ℚ`-factorial variety. The statement uses the minimal models of KM98 Definition 3.50 (`IsMinimalModel`), which do not ask that the model is `ℚ`-factorial. A good minimal model is one on which `K + Δ` is semiample, as in the source.
* `k` is algebraically closed of characteristic zero. The source works over `ℂ`. -/
def DHPReduction [IsAlgClosed k] [CharZero k] (n : ℕ) : Prop :=
  (∀ m ≤ n, DltBoundaryNonVanishing k m) → KltGoodMinimalModels k n

end MinimalModel
