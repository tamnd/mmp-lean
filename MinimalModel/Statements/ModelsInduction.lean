/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.Models

/-!
# Tier T7: the inductions for flips and minimal models, and the strong Sarkisov program in dimension four

The statements of the rows T7-01, T7-05 and T7-08 of spec 07.8:

* `HaconMcKernanFlips` (T7-01): the minimal model program in dimension `n` gives the flips in dimension `n + 1` (Hacon and McKernan, On the existence of flips, math/0507597, Theorem 1.1);
* `BirkarEffectiveFive` and `BirkarWeakNonVanishing` (T7-05): minimal models of effective pairs in dimension five, and weak non-vanishing gives minimal models (Birkar, On existence of log minimal models I and II, arXiv:0706.1792 and arXiv:0907.4170);
* `StrongSarkisovLe4` (T7-08): the strong Sarkisov program S38 in dimension at most four (Y. He, arXiv:2311.08750).

The helper definitions `QKltFlips`, `QFactorialKltTermination` and `WeakNonVanishing` are the hypotheses and the conclusions of these statements. They are definitions, not claims.

Each definition has a body, and the file uses none of the escape hatches of spec 09.2.
-/

universe u

namespace MinimalModel

open AlgebraicGeometry CategoryTheory

variable (k : Type u) [Field k]

/-- The existence of flips for `ℚ`-factorial klt pairs of dimension `d` with a rational boundary, `(1.4)_{ℚ,d}` of Hacon and McKernan (math/0507597, Conjecture 1.4 with `K = ℚ`). Let `(X, Δ)` be a projective `ℚ`-factorial klt pair of dimension `d` whose boundary has rational coefficients, and let `f : X → Z` be a flipping contraction to a projective variety `Z`: a small contraction of relative Picard number one with `-(K + Δ)` ample over `Z`. Then the flip `g : X⁺ → Z` exists. This is the form of `ThreefoldFlips` in dimension `d`, with a rational boundary. -/
def QKltFlips [IsAlgClosed k] [CharZero k] (d : ℕ) : Prop :=
  ∀ A : PairModel k, A.X.dim = d → IsQFactorial A.X → IsKlt A.P → A.P.IsRationalBoundary →
    ∀ (Z : NormalVariety k) (f : A.X.toScheme ⟶ Z.toScheme),
    f ≫ Z.str = A.X.str → IsProjective Z → IsContraction f → IsSmallHom f →
    IsExtremalContraction A.I f → IsRAmpleOver (-A.P.KΔ) f →
    ∃ (B : PairModel k) (g : B.X.toScheme ⟶ Z.toScheme), g ≫ Z.str = B.X.str ∧
      IsContraction g ∧ IsSmallHom g ∧ IsRAmpleOver B.P.KΔ g ∧ IsStrictTransform A B f g

/-- The termination of flips for `ℚ`-factorial klt pairs of dimension `d`, `(1.5)_{ℝ,d}` of Hacon and McKernan (math/0507597, Conjecture 1.5 with `K = ℝ`). For each projective `ℚ`-factorial klt pair of dimension `d`, with a boundary with real coefficients, each sequence of `(K + Δ)`-flips is finite. -/
def QFactorialKltTermination [IsAlgClosed k] [CharZero k] (d : ℕ) : Prop :=
  ∀ A : PairModel k, A.X.dim = d → IsQFactorial A.X → IsKlt A.P → ¬ HasInfiniteFlips A

/-- T7-01, the existence of flips from the minimal model program in one dimension less (Hacon and McKernan, On the existence of flips, math/0507597, Theorem 1.1). Assume the real minimal model program in dimension `n`, which the source defines as `(1.4)_{ℚ,n}` and `(1.5)_{ℝ,n}`: the flips of `ℚ`-factorial klt pairs with a rational boundary exist (`QKltFlips`), and each sequence of flips of `ℚ`-factorial klt pairs with a real boundary is finite (`QFactorialKltTermination`). Then flips exist in dimension `n + 1`: `(1.4)_{ℚ,n+1}`. The source writes the theorem with `n - 1` and `n`. The proof constructs the pl flips by the extension theorems of the source, and gets the klt flips from the pl flips by Shokurov's reduction.

What the Lean form changes:
* The pairs are projective, as `PairModel` asks, and the base `Z` of the flipping contraction is projective, as in `ThreefoldFlips`. Hacon and McKernan use the hypotheses for pairs that are projective over a base. The `reader` role checks that the projective form of the hypotheses is enough before F5.
* `k` is algebraically closed of characteristic zero, where Hacon and McKernan work over `ℂ`.

Corollary 1.3 of the source, the flips in dimension four, follows with Shokurov's termination of 3-fold flips with a real boundary. -/
def HaconMcKernanFlips [IsAlgClosed k] [CharZero k] (n : ℕ) : Prop :=
  QKltFlips k n → QFactorialKltTermination k n → QKltFlips k (n + 1)

/-- The weak non-vanishing conjecture in dimension `d` (Birkar, On existence of log minimal models II, arXiv:0907.4170, Conjecture 1.3). Let `π : X → Z` be a projective morphism of normal quasi-projective varieties, and let `(X, Δ)` be a `ℚ`-factorial dlt pair of dimension `d`. If `K + Δ` is pseudo-effective over `Z`, then it is effective over `Z`: `K + Δ ≡ M` over `Z` for an `ℝ`-Cartier divisor `M ≥ 0`. The numerical equivalence over `Z` is `IsNumTrivialRel` of the difference, which is `ℝ`-Cartier, as `M` is. `X` is quasi-projective, because it is projective over the quasi-projective `Z`. This is a conjecture, written here as the hypothesis of `BirkarWeakNonVanishing`. -/
def WeakNonVanishing [IsAlgClosed k] [CharZero k] (d : ℕ) : Prop :=
  ∀ (X Z : NormalVariety k) (π : X.toScheme ⟶ Z.toScheme) (P : Pair X), π ≫ Z.str = X.str →
    IsProjectiveHom π → IsQuasiProjective Z → X.dim = d → IsQFactorial X → IsDlt P →
    IsPseudoEffectiveOver P.KΔ π →
    ∃ M : Divisor ℝ X, 0 ≤ M ∧ IsRCartier M ∧ IsNumTrivialRel (P.KΔ - M) π

/-- T7-05, weak non-vanishing gives minimal models (Birkar, On existence of log minimal models II, arXiv:0907.4170, Theorem 1.4). Assume the weak non-vanishing conjecture in dimension `d` (`WeakNonVanishing`). Then each projective klt pair of dimension `d` with `K + Δ` pseudo-effective has a minimal model in the sense of KM98 Definition 3.50.

What the Lean form changes:
* Birkar's theorem gives the minimal model conjecture (1.1) of the source for each lc pair over a base. This statement keeps the projective klt pairs. The log minimal models of Birkar (arXiv:0706.1792, Definition 2.1) may extract divisors with log discrepancy `0`. For a klt pair the negativity lemma shows that they extract no divisor, so they are the minimal models of KM98 3.50, which `IsMinimalModel` defines. For an lc pair the two notions differ, so this statement does not cover lc pairs.
* The second part of the theorem, that a program from a `ℚ`-factorial dlt pair ends with a minimal model or a Mori fibre space, and the part of Conjecture 1.1 for the pairs that are not pseudo-effective are not stated.
* The hypothesis is the conjecture over a base, as the source assumes it. -/
def BirkarWeakNonVanishing [IsAlgClosed k] [CharZero k] (d : ℕ) : Prop :=
  WeakNonVanishing k d →
    ∀ A : PairModel k, A.X.dim = d → IsKlt A.P → IsPseudoEffective A.P.KΔ → ∃ B, IsMinimalModel A B

/-- T7-05, minimal models of effective pairs in dimension five (Birkar, On existence of log minimal models, arXiv:0706.1792, Corollary 1.5). Let `(X, Δ)` be a projective klt pair of dimension 5 that is effective: `K + Δ ≡ M` for an `ℝ`-Cartier divisor `M ≥ 0`. Then `(X, Δ)` has a minimal model in the sense of KM98 Definition 3.50. A pair with `κ(K + Δ) ≥ 0` is effective.

What the Lean form changes:
* Birkar states the corollary for lc pairs over a base, with his log minimal models (Definition 2.1), which may extract divisors with log discrepancy `0`. This statement keeps the projective klt pairs, for which these models extract no divisor, by the negativity lemma, and are the minimal models of KM98 3.50 (`IsMinimalModel`).
* `k` is algebraically closed of characteristic zero, as in the source. -/
def BirkarEffectiveFive [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ A : PairModel k, A.X.dim = 5 → IsKlt A.P →
    (∃ M : Divisor ℝ A.X, 0 ≤ M ∧ NumEquiv A.I A.P.KΔ M) → ∃ B, IsMinimalModel A B

/-- T7-08, the strong Sarkisov program in dimension at most four (Y. He, On the strong Sarkisov program, J. Pure Appl. Algebra 230 (2026), arXiv:2311.08750). For each `n ≤ 4`, the statement S38 `StrongSarkisov k n` holds. In dimension four this is Corollary 1.9 (also Corollary 3.4) of the source. In dimension three it is Corti's theorem (Theorem 1.2 of the source). In dimension at most three it also follows from Theorem 1.8(1) of the source, because the termination of 3-fold flips is known (Kawamata 1992; Shokurov). The source works over `ℂ`, and this statement over an algebraically closed field of characteristic zero, as S38 does. -/
def StrongSarkisovLe4 [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ n ≤ 4, StrongSarkisov k n

end MinimalModel
