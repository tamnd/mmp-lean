/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# The dimension of the polynomials of bounded total degree

This file counts the polynomials in `n + 1` variables of total degree at most `d`.

* The number of exponent vectors `s : Fin m →₀ ℕ` with `s₀ + ⋯ + s_{m-1} ≤ d` is the sum over `j ≤ d` of `C(m + j - 1, j)` (`MvPolynomial.card_setOf_sum_le`). This is the count of stars and bars for each value `j` of the sum.
* The polynomials in `n + 1` variables of total degree at most `d` form a free module of rank `C(d + n + 1, n + 1)` (`MvPolynomial.finrank_restrictTotalDegree`). The proof adds the counts of the first item with the hockey-stick identity `Nat.sum_range_add_choose`.

For `n = 1` the rank is `C(d + 2, 2)`. This is the dimension of the space of sections of `𝒪(d)` on `ℙ²` (Hartshorne, Algebraic Geometry, Proposition II.5.13).

These are general facts that are not in Mathlib. They can go upstream.
-/

open Finset

namespace MvPolynomial

/-- The number of exponent vectors `s : Fin m →₀ ℕ` with `s₀ + ⋯ + s_{m-1} ≤ d` is the sum over `j ≤ d` of `C(m + j - 1, j)`. The vectors with sum `j` are the ways to put `j` stars into `m` boxes, and there are `C(m + j - 1, j)` of them. -/
theorem card_setOf_sum_le (m d : ℕ) :
    Nat.card ({s : Fin m →₀ ℕ | (s.sum fun _ e => e) ≤ d} : Set (Fin m →₀ ℕ)) =
      ∑ j ∈ range (d + 1), (m + j - 1).choose j := by
  classical
  have hset : ({s : Fin m →₀ ℕ | (s.sum fun _ e => e) ≤ d} : Set (Fin m →₀ ℕ)) =
      ↑((range (d + 1)).biUnion fun j => (univ : Finset (Fin m)).finsuppAntidiag j) := by
    ext s
    rw [Set.mem_setOf_eq, mem_coe, mem_biUnion]
    constructor
    · intro hs
      exact ⟨_, mem_range.mpr (Nat.lt_succ_of_le hs),
        mem_finsuppAntidiag'.mpr ⟨rfl, subset_univ _⟩⟩
    · rintro ⟨j, hj, hs⟩
      rw [(mem_finsuppAntidiag'.mp hs).1]
      exact Nat.le_of_lt_succ (mem_range.mp hj)
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, card_biUnion]
  · refine sum_congr rfl fun j _ => ?_
    rw [card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    show Disjoint _ _
    refine disjoint_left.mpr fun s hi hj => hij ?_
    exact (mem_finsuppAntidiag'.mp hi).1.symm.trans (mem_finsuppAntidiag'.mp hj).1

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- The polynomials in `n + 1` variables of total degree at most `d` form a module of rank `C(d + n + 1, n + 1)`. The monomials of total degree at most `d` are a basis. For each `j ≤ d` there are `C(n + j, n)` monomials of total degree `j`, and the hockey-stick identity adds these numbers. -/
theorem finrank_restrictTotalDegree (n d : ℕ) :
    Module.finrank R (restrictTotalDegree (Fin (n + 1)) R d) = (d + n + 1).choose (n + 1) := by
  refine (Module.finrank_eq_nat_card_basis
    (basisRestrictSupport R {s : Fin (n + 1) →₀ ℕ | (s.sum fun _ e => e) ≤ d})).trans ?_
  rw [card_setOf_sum_le, ← Nat.sum_range_add_choose]
  refine sum_congr rfl fun j _ => ?_
  rw [show n + 1 + j - 1 = j + n by omega]
  exact Nat.choose_symm_add

end MvPolynomial
