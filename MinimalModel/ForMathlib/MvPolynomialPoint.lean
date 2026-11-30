/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Span

/-!
# The ideal of a rational point

Let `c` be a point with coordinates in a field `k`, and let `I` be an ideal of `k[X_i]` that contains each `X_i - c_i`. Then `I` contains `f - f(c)` for each polynomial `f` (`MvPolynomial.sub_C_eval_mem`). So `I` is the ideal of the point `c` when it is proper, and each proper ideal that contains `I` is equal to `I` (`MvPolynomial.le_of_X_sub_C_mem`).

These are general facts that are not in Mathlib. They can go upstream.
-/

namespace MvPolynomial

variable {σ R : Type*}

/-- Let `I` contain each `X_i - c_i`. Then `I` contains `f - f(c)` for each polynomial `f`. -/
theorem sub_C_eval_mem [CommRing R] (c : σ → R) {I : Ideal (MvPolynomial σ R)}
    (hI : ∀ i, X i - C (c i) ∈ I) (f : MvPolynomial σ R) : f - C (eval c f) ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [eval_C, sub_self]; exact I.zero_mem
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact I.add_mem hp hq
  | mul_X p i hp =>
    have h : p * X i - C (eval c (p * X i)) =
        (p - C (eval c p)) * X i + C (eval c p) * (X i - C (c i)) := by
      rw [eval_mul, eval_X, map_mul]
      ring
    rw [h]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hI i))

/-- Let `I` be an ideal of `k[X_i]` that contains each `X_i - c_i`, and let `J` be a proper ideal that contains `I`. Then `J` is contained in `I`. -/
theorem le_of_X_sub_C_mem [Field R] (c : σ → R) {I J : Ideal (MvPolynomial σ R)}
    (hI : ∀ i, X i - C (c i) ∈ I) (hIJ : I ≤ J) (hJ : J ≠ ⊤) : J ≤ I := by
  intro f hf
  have h1 := sub_C_eval_mem c hI f
  have h2 : C (eval c f) ∈ J := by
    have h := J.sub_mem hf (hIJ h1)
    rwa [sub_sub_cancel] at h
  have h3 : eval c f = 0 := by
    by_contra h
    exact hJ (J.eq_top_of_isUnit_mem h2 ((Ne.isUnit h).map C))
  rwa [h3, map_zero, sub_zero] at h1

end MvPolynomial
