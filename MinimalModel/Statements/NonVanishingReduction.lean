/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.Abundance

/-!
# Tier T9: the reduction of non-vanishing and minimal models to smooth varieties

The statement of the row T9-07 of spec 07.10:

* `HashizumeReduction` (T9-07): non-vanishing for smooth projective varieties in dimension `n` gives non-vanishing and minimal models in each dimension at most `n` (Hashizume, On the non-vanishing conjecture and existence of log minimal models, arXiv:1609.00121, Theorem 1.4).

The helper definition `SmoothNonVanishing` is the hypothesis of this statement, Conjecture 1.3 of the source. It is a definition, not a claim.

The row also cites Lazić and Tsakanikas, On the existence of minimal models for log canonical pairs, Publ. RIMS 58 (2022). Their reductions are for pairs over a base and for the minimal models of lc pairs in the sense of Birkar, which may extract divisors. This file states the reduction of Hashizume, in the projective form of `NonVanishing`, and does not state the reductions of Lazić and Tsakanikas separately.

Each definition has a body, and the file uses none of the escape hatches of spec 09.2.
-/

universe u

namespace MinimalModel

open AlgebraicGeometry CategoryTheory

variable (k : Type u) [Field k]

/-- Non-vanishing for smooth varieties in dimension `n` (Hashizume, arXiv:1609.00121, Conjecture 1.3). Let `X` be a smooth projective variety of dimension `n`. If `K_X` is pseudo-effective, then `K_X ∼_ℚ D` for an effective `ℚ`-divisor `D`. This is a conjecture, written here as the hypothesis of `HashizumeReduction`. -/
def SmoothNonVanishing [IsAlgClosed k] [CharZero k] (n : ℕ) : Prop :=
  ∀ X : NormalVariety k, X.IsSmooth → IsProjective X → X.dim = n → ∀ K : CanonicalDivisor X,
    IsPseudoEffective K.K.toReal → ∃ D : Divisor ℚ X, 0 ≤ D ∧ QLinEquiv K.K.toRat D

/-- T9-07, the reduction of non-vanishing and of the existence of minimal models to smooth varieties (Hashizume, On the non-vanishing conjecture and existence of log minimal models, Publ. RIMS, arXiv:1609.00121, Theorem 1.4). Assume non-vanishing for smooth projective varieties of dimension `n` (`SmoothNonVanishing`, Conjecture 1.3 of the source). Then for each `m ≤ n`:
1. non-vanishing holds in dimension `m` (Conjecture 1.1 of the source, S41 `NonVanishing`): for each projective lc pair of dimension `m` with `K + Δ` pseudo-effective, `K + Δ` is `ℝ`-linearly equivalent to an effective divisor;
2. each projective klt pair of dimension `m` with `K + Δ` pseudo-effective has a minimal model in the sense of KM98 Definition 3.50.

What the Lean form changes:
* Conjecture 1.2 of the source asks for log minimal models of lc pairs in the sense of Birkar, which may extract divisors with log discrepancy `0`. This statement keeps the klt pairs, for which these models extract no divisor, by the negativity lemma, and are the minimal models of KM98 3.50 (`IsMinimalModel`). For lc pairs the two notions differ, so the second part does not cover lc pairs.
* `k` is algebraically closed of characteristic zero, as in the source. -/
def HashizumeReduction [IsAlgClosed k] [CharZero k] (n : ℕ) : Prop :=
  SmoothNonVanishing k n → ∀ m ≤ n, NonVanishing k m ∧
    ∀ A : PairModel k, A.X.dim = m → IsKlt A.P → IsPseudoEffective A.P.KΔ → ∃ B, IsMinimalModel A B

end MinimalModel
