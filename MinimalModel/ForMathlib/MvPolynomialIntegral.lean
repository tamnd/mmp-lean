/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.TrdegKrullDim

/-!
# Quotients of polynomial rings that are integral over the field

Let `I` be an ideal of `k[X_i]` that contains a polynomial `X_i ^ d - c_i` for each `i`, with `d ≥ 1`. Then the image of each `X_i` in `k[X_i] ⧸ I` is a root of the monic polynomial `T ^ d - c_i`, so `k[X_i] ⧸ I` is integral over `k` (`MvPolynomial.isIntegral_quotient_of_pow_sub_C_mem`). Thus the Krull dimension of `k[X_i] ⧸ I` is at most zero (`MvPolynomial.ringKrullDim_quotient_le_zero_of_pow_sub_C_mem`).

These are general facts that are not in Mathlib. They can go upstream.
-/

namespace MvPolynomial

variable {σ k : Type*} [Field k]

/-- Let `I` contain a polynomial `X_i ^ d - c_i` for each `i`, with `d ≥ 1`. Then `k[X_i] ⧸ I` is integral over `k`. -/
theorem isIntegral_quotient_of_pow_sub_C_mem {I : Ideal (MvPolynomial σ k)} {d : ℕ} (hd : d ≠ 0)
    (h : ∀ i, ∃ c : k, X i ^ d - C c ∈ I) : Algebra.IsIntegral k (MvPolynomial σ k ⧸ I) := by
  have hX : ∀ i, IsIntegral k (Ideal.Quotient.mk I (X i)) := fun i => by
    obtain ⟨c, hc⟩ := h i
    refine ⟨Polynomial.X ^ d - Polynomial.C c, Polynomial.monic_X_pow_sub_C c hd, ?_⟩
    have hC : Ideal.Quotient.mk I (C c) = algebraMap k (MvPolynomial σ k ⧸ I) c :=
      Ideal.Quotient.mk_algebraMap (R₁ := k) I c
    rw [← Polynomial.aeval_def, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ← hC,
      ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hc
  refine ⟨fun q => ?_⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [show Ideal.Quotient.mk I (C a) = algebraMap k _ a from
      Ideal.Quotient.mk_algebraMap (R₁ := k) I a]
    exact isIntegral_algebraMap
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul]
    exact hp.mul (hX i)

/-- Let `I` contain a polynomial `X_i ^ d - c_i` for each `i`, with `d ≥ 1`. Then the Krull dimension of `k[X_i] ⧸ I` is at most zero. -/
theorem ringKrullDim_quotient_le_zero_of_pow_sub_C_mem {I : Ideal (MvPolynomial σ k)} {d : ℕ}
    (hd : d ≠ 0) (h : ∀ i, ∃ c : k, X i ^ d - C c ∈ I) :
    ringKrullDim (MvPolynomial σ k ⧸ I) ≤ 0 := by
  have := isIntegral_quotient_of_pow_sub_C_mem hd h
  exact (ringKrullDim_le_base_of_isIntegral k _).trans (ringKrullDim_eq_zero_of_field k).le

end MvPolynomial
