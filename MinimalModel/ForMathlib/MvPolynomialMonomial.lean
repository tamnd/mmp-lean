/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Ideal.Operations

/-!
# Monomials in prime ideals

A prime ideal of `R[X_i]` that contains a monic monomial contains one of the variables of the monomial (`MvPolynomial.exists_X_mem_of_monomial_mem`). A monic monomial is in the ideal `(X_i)` exactly when its exponent of `X_i` is not zero (`MvPolynomial.monomial_mem_span_X_iff`).

These are general facts that are not in Mathlib. They can go upstream.
-/

namespace MvPolynomial

variable {σ R : Type*} [CommRing R]

/-- A prime ideal that contains the monomial `∏ X_i ^ s_i` contains a variable `X_i` with `s_i ≠ 0`. -/
theorem exists_X_mem_of_monomial_mem {I : Ideal (MvPolynomial σ R)} [I.IsPrime] {s : σ →₀ ℕ}
    (h : monomial s (1 : R) ∈ I) : ∃ i, s i ≠ 0 ∧ X i ∈ I := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod] at h
  obtain ⟨i, hi, hmem⟩ := Ideal.IsPrime.prod_mem_iff.mp h
  exact ⟨i, Finsupp.mem_support_iff.mp hi, Ideal.IsPrime.mem_of_pow_mem ‹_› _ hmem⟩

/-- The monomial `∏ X_j ^ s_j` is in the ideal `(X_i)` exactly when `s_i ≠ 0`. -/
theorem monomial_mem_span_X_iff [Nontrivial R] {s : σ →₀ ℕ} {i : σ} :
    monomial s (1 : R) ∈ Ideal.span {X i} ↔ s i ≠ 0 := by
  rw [Ideal.mem_span_singleton, X_dvd_monomial]
  simp

end MvPolynomial
