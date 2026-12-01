/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Alternating maps and shears

Let `f` be an alternating map, and let `v` be a family of vectors. Fix an index `p`. This file shows that `f` does not change when a multiple of `v p` is added to each other vector `v i` (`AlternatingMap.map_add_smul_self`). With `AlternatingMap.map_smul_univ`, this gives `f (bᵢ wᵢ + cᵢ b_p w_p) = (∏ bᵢ) f (w)` when `c_p = 0` (`AlternatingMap.map_smul_add_smul_self`). This is the rule for a top form under a change of coordinates with a triangular Jacobian matrix.

These are general facts that are not in Mathlib. They can go upstream.
-/

namespace AlternatingMap

variable {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [DecidableEq ι] [Fintype ι]

/-- An alternating map does not change when a multiple of `v p` is added to each vector `v i`, with the coefficient zero at `p`. -/
theorem map_add_smul_self (f : M [⋀^ι]→ₗ[R] N) (v : ι → M) (p : ι) (c : ι → R) (hc : c p = 0) :
    f (fun i => v i + c i • v p) = f v := by
  suffices h : ∀ s : Finset ι, f (fun i => if i ∈ s then v i + c i • v p else v i) = f v by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    set w : ι → M := fun i => if i ∈ s then v i + c i • v p else v i with hw
    have hwp : w p = v p := by
      simp only [hw]
      split_ifs <;> simp [hc]
    have hwj : w j = v j := by simp only [hw, hj, ite_false]
    have heq : (fun i => if i ∈ insert j s then v i + c i • v p else v i) =
        Function.update w j (w j + c j • w p) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp [hwj, hwp]
      · simp [Finset.mem_insert, hi, hw]
    rw [heq, f.map_update_add, f.map_update_smul, Function.update_eq_self, ih]
    by_cases hjp : j = p
    · subst hjp
      rw [hc, zero_smul, add_zero]
    · rw [f.map_update_self w hjp, smul_zero, add_zero]

/-- Let `c p = 0`. Then `f (bᵢ wᵢ + cᵢ b_p w_p) = (∏ bᵢ) f (w)`. -/
theorem map_smul_add_smul_self (f : M [⋀^ι]→ₗ[R] N) (w : ι → M) (p : ι) (b c : ι → R)
    (hc : c p = 0) : f (fun i => b i • w i + c i • (b p • w p)) = (∏ i, b i) • f w := by
  rw [map_add_smul_self f (fun i => b i • w i) p c hc, map_smul_univ]

end AlternatingMap
