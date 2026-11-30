/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Basic.Real.Basic

/-!
# Real solutions of integer linear equations

Let `rⱼ` be a family of integer row vectors, indexed by a type that can be infinite, and let `φ` be an integer row vector. Suppose that `φ · z = 0` for each integer vector `z` with `rⱼ · z = 0` for all `j`. Then `φ · w = 0` for each real vector `w` with `rⱼ · w = 0` for all `j` (`Int.dotProduct_eq_zero_of_forall`).

The proof works over `ℚ`. A rational solution `z` is a multiple of an integer solution, so `φ` vanishes on the common kernel of the rows over `ℚ`. In finite dimension, this kernel is the annihilator of the span of the rows, and its annihilator is this span. So `φ` is a finite rational combination of the rows, and it vanishes on each real solution.
-/

open Module

namespace Int

variable {ι κ : Type*} [Fintype ι]

/-- The row vector `c` as a linear form on `ℚ^ι`. -/
noncomputable def ratForm (c : ι → ℤ) : Module.Dual ℚ (ι → ℚ) :=
  ∑ i, (c i : ℚ) • LinearMap.proj i

theorem ratForm_apply (c : ι → ℤ) (z : ι → ℚ) : ratForm c z = ∑ i, (c i : ℚ) * z i := by
  simp [ratForm]

/-- Let `rⱼ` be integer row vectors and let `φ` be an integer row vector such that `φ · z = 0` for each integer solution `z` of the equations `rⱼ · z = 0`. Then `φ · w = 0` for each real solution `w` of these equations. -/
theorem dotProduct_eq_zero_of_forall (r : κ → ι → ℤ) (φ : ι → ℤ)
    (hφ : ∀ z : ι → ℤ, (∀ j, ∑ i, r j i * z i = 0) → ∑ i, φ i * z i = 0)
    (w : ι → ℝ) (hw : ∀ j, ∑ i, (r j i : ℝ) * w i = 0) : ∑ i, (φ i : ℝ) * w i = 0 := by
  classical
  let W : Submodule ℚ (Module.Dual ℚ (ι → ℚ)) := Submodule.span ℚ (Set.range fun j => ratForm (r j))
  -- `φ` vanishes on the rational solutions.
  have hker : ∀ z ∈ W.dualCoannihilator, ratForm φ z = 0 := by
    intro z hz
    have hzj : ∀ j, ratForm (r j) z = 0 := fun j =>
      (Submodule.mem_dualCoannihilator z).mp hz _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨⟨b, hb⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finset
      (nonZeroDivisors ℤ) (Finset.univ.image z)
    choose y hy using fun i => hint (z i) (Finset.mem_image_of_mem z (Finset.mem_univ i))
    have hy' : ∀ i, (y i : ℚ) = b * z i := fun i => by
      have := hy i
      simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at this
      exact this
    have hb0 : (b : ℚ) ≠ 0 := by
      exact_mod_cast nonZeroDivisors.ne_zero hb
    have key : ∀ c : ι → ℤ, ((∑ i, c i * y i : ℤ) : ℚ) = b * ratForm c z := fun c => by
      rw [ratForm_apply, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hy']
      ring
    have h0 := hφ y fun j => by
      have := key (r j)
      rw [hzj j, mul_zero] at this
      exact_mod_cast this
    have := key φ
    rw [h0, Int.cast_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hb0
  -- So `φ` is in the span of the rows.
  have hmem : ratForm φ ∈ W := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W)]
    exact (Submodule.mem_dualAnnihilator _).mpr fun z hz => hker z hz
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hmem
  -- The coordinates of `φ` are the combinations of the coordinates of the rows.
  have hcoord : ∀ i, (φ i : ℚ) = c.sum fun j a => a * r j i := fun i => by
    have := congrArg (fun f : Module.Dual ℚ (ι → ℚ) => f (Pi.single i 1)) hc
    simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, ratForm_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, smul_eq_mul] at this
    rw [← this, Finsupp.sum]
  calc ∑ i, (φ i : ℝ) * w i
      = ∑ i, (c.sum fun j a => (a : ℝ) * r j i) * w i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        have := congrArg (fun q : ℚ => (q : ℝ)) (hcoord i)
        simpa [Finsupp.sum] using this
    _ = c.sum fun j a => (a : ℝ) * ∑ i, (r j i : ℝ) * w i := by
        simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = 0 := by
        simp [hw]

end Int
