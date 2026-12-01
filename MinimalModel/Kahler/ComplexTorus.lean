/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.IsLocalHomeomorph

/-!
# The complex torus `ℂⁿ / ℤ[i]ⁿ` as a topological space

The complex torus `T = ℂⁿ / Λ` for the lattice `Λ = ℤ[i]ⁿ` of points whose coordinates are Gaussian integers is compact and Hausdorff, and the projection `π : ℂⁿ → T` is a local homeomorphism: it is injective on each ball of radius `1 / 2`, since a nonzero point of `Λ` has norm at least `1`. This is step P2 of the plan in `docs/fidelity/S59-instance.md` for the check F2 of S59 `KahlerThreefoldMMP` (Höring-Peternell), where `n = 3`. The structure of reduced complex space on `T` is step P3. This file does not state S59.

* `ComplexTorus.gaussianLattice`, `ComplexTorus.lattice`: the Gaussian integers `ℤ[i]` in `ℂ` and the lattice `ℤ[i]ⁿ` in `ℂⁿ`. Both are closed (`ComplexTorus.isClosed_gaussianLattice`, `ComplexTorus.isClosed_lattice`), and their only point of norm less than `1` is `0` (`ComplexTorus.eq_zero_of_mem_lattice`).
* `ComplexTorus.Torus`, `ComplexTorus.proj`: the quotient `ℂⁿ / ℤ[i]ⁿ` and the projection. The torus is compact (`ComplexTorus.compactSpace`), since each point is the image of a point of norm less than `2` (`ComplexTorus.exists_proj_eq_norm_lt`), and it is Hausdorff (`ComplexTorus.t2Space`), since the lattice is closed.
* `ComplexTorus.injOn_proj_ball`, `ComplexTorus.isOpenEmbedding_proj_ball`, `ComplexTorus.isLocalHomeomorph_proj`: the projection is injective on each ball of radius `1 / 2`, so it is an open embedding on each ball of radius at most `1 / 2`, and a local homeomorphism.
-/

open Set Metric Topology

noncomputable section

namespace MinimalModel

namespace ComplexTorus

/-- The Gaussian integers `ℤ[i]` in `ℂ`: the complex numbers whose real and imaginary parts are integers. -/
def gaussianLattice : AddSubgroup ℂ :=
  (Int.castAddHom ℝ).range.comap Complex.reAddGroupHom ⊓
    (Int.castAddHom ℝ).range.comap Complex.imAddGroupHom

theorem mem_gaussianLattice {z : ℂ} :
    z ∈ gaussianLattice ↔ z.re ∈ range ((↑) : ℤ → ℝ) ∧ z.im ∈ range ((↑) : ℤ → ℝ) :=
  Iff.rfl

theorem coe_gaussianLattice :
    (gaussianLattice : Set ℂ) =
      Complex.re ⁻¹' range ((↑) : ℤ → ℝ) ∩ Complex.im ⁻¹' range ((↑) : ℤ → ℝ) :=
  Set.ext fun _ => mem_gaussianLattice

/-- The Gaussian integers are closed in `ℂ`. -/
theorem isClosed_gaussianLattice : IsClosed (gaussianLattice : Set ℂ) := by
  rw [coe_gaussianLattice]
  exact (Real.isClosed_range_intCast.preimage Complex.continuous_re).inter
    (Real.isClosed_range_intCast.preimage Complex.continuous_im)

/-- A Gaussian integer of norm less than `1` is `0`. -/
theorem eq_zero_of_mem_gaussianLattice {z : ℂ} (hz : z ∈ gaussianLattice) (h : ‖z‖ < 1) :
    z = 0 := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := mem_gaussianLattice.1 hz
  have key : ∀ c : ℤ, |(c : ℝ)| < 1 → (c : ℝ) = 0 := fun c hc => by
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hc
    simp [hc]
  have hre : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt h
  have him : |z.im| < 1 := (Complex.abs_im_le_norm z).trans_lt h
  rw [← ha] at hre
  rw [← hb] at him
  apply Complex.ext
  · rw [← ha, key a hre, Complex.zero_re]
  · rw [← hb, key b him, Complex.zero_im]

/-- The lattice `ℤ[i]ⁿ` in `ℂⁿ` of the points whose coordinates are Gaussian integers. -/
def lattice (n : ℕ) : AddSubgroup (Fin n → ℂ) :=
  AddSubgroup.pi univ fun _ => gaussianLattice

variable {n : ℕ}

theorem mem_lattice {z : Fin n → ℂ} : z ∈ lattice n ↔ ∀ i, z i ∈ gaussianLattice := by
  simp [lattice, AddSubgroup.mem_pi]

/-- The lattice `ℤ[i]ⁿ` is closed in `ℂⁿ`. -/
instance isClosed_lattice (n : ℕ) : IsClosed (lattice n : Set (Fin n → ℂ)) := by
  have h : (lattice n : Set (Fin n → ℂ)) = univ.pi fun _ => (gaussianLattice : Set ℂ) := by
    ext z
    simp [mem_lattice]
  rw [h]
  exact isClosed_set_pi fun _ _ => isClosed_gaussianLattice

/-- A point of the lattice `ℤ[i]ⁿ` of norm less than `1` is `0`. -/
theorem eq_zero_of_mem_lattice {z : Fin n → ℂ} (hz : z ∈ lattice n) (h : ‖z‖ < 1) : z = 0 :=
  funext fun i =>
    eq_zero_of_mem_gaussianLattice (mem_lattice.1 hz i) ((norm_le_pi_norm z i).trans_lt h)

variable (n) in
/-- The complex torus `ℂⁿ / ℤ[i]ⁿ`. -/
abbrev Torus : Type :=
  (Fin n → ℂ) ⧸ lattice n

variable (n) in
/-- The projection `ℂⁿ → ℂⁿ / ℤ[i]ⁿ`. -/
abbrev proj : (Fin n → ℂ) → Torus n :=
  QuotientAddGroup.mk

variable (n) in
theorem continuous_proj : Continuous (proj n) :=
  QuotientAddGroup.continuous_mk

variable (n) in
theorem isOpenMap_proj : IsOpenMap (proj n) :=
  QuotientAddGroup.isOpenMap_coe

theorem proj_eq_proj_iff {z w : Fin n → ℂ} : proj n z = proj n w ↔ -z + w ∈ lattice n :=
  QuotientAddGroup.eq

/-- Each point of the torus is the image of a point of norm less than `2`: subtract the integer parts of the real and imaginary parts of the coordinates. -/
theorem exists_proj_eq_norm_lt (z : Fin n → ℂ) : ∃ w, proj n w = proj n z ∧ ‖w‖ < 2 := by
  let l : Fin n → ℂ := fun i => (⌊(z i).re⌋ : ℂ) + (⌊(z i).im⌋ : ℂ) * Complex.I
  have hl : l ∈ lattice n := mem_lattice.2 fun i =>
    mem_gaussianLattice.2 ⟨⟨⌊(z i).re⌋, by simp [l]⟩, ⌊(z i).im⌋, by simp [l]⟩
  refine ⟨z - l, ?_, (pi_norm_lt_iff two_pos).2 fun i => ?_⟩
  · rw [proj_eq_proj_iff]
    simpa using hl
  · have hre : (z i - l i).re = Int.fract (z i).re := by simp [l, Int.fract]
    have him : (z i - l i).im = Int.fract (z i).im := by simp [l, Int.fract]
    calc ‖z i - l i‖ ≤ |(z i - l i).re| + |(z i - l i).im| := Complex.norm_le_abs_re_add_abs_im _
      _ < 1 + 1 := by
        rw [hre, him, abs_of_nonneg (Int.fract_nonneg _), abs_of_nonneg (Int.fract_nonneg _)]
        exact add_lt_add (Int.fract_lt_one _) (Int.fract_lt_one _)
      _ = 2 := one_add_one_eq_two

/-- The torus `ℂⁿ / ℤ[i]ⁿ` is compact: it is the image of the closed ball of radius `2`. -/
instance compactSpace : CompactSpace (Torus n) := by
  refine ⟨?_⟩
  have h : (univ : Set (Torus n)) = proj n '' closedBall 0 2 := by
    refine (eq_univ_of_forall fun t => ?_).symm
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective t
    obtain ⟨w, hw, hw2⟩ := exists_proj_eq_norm_lt z
    exact ⟨w, mem_closedBall_zero_iff.2 hw2.le, hw⟩
  rw [h]
  exact (isCompact_closedBall 0 2).image (continuous_proj n)

/-- The torus `ℂⁿ / ℤ[i]ⁿ` is Hausdorff, since the lattice is closed. -/
instance t2Space : T2Space (Torus n) :=
  inferInstance

variable (n) in
/-- The projection is injective on each ball of radius `1 / 2`: two points of the ball differ by a point of the lattice of norm less than `1`, which is `0`. -/
theorem injOn_proj_ball (a : Fin n → ℂ) : InjOn (proj n) (ball a (1 / 2)) := by
  intro z hz w hw h
  have hm : -z + w ∈ lattice n := proj_eq_proj_iff.1 h
  have hn : ‖-z + w‖ < 1 := by
    rw [neg_add_eq_sub]
    calc ‖w - z‖ = dist w z := (dist_eq_norm w z).symm
      _ ≤ dist w a + dist z a := dist_triangle_right w z a
      _ < 1 / 2 + 1 / 2 := add_lt_add (mem_ball.1 hw) (mem_ball.1 hz)
      _ = 1 := add_halves 1
  have h0 := eq_zero_of_mem_lattice hm hn
  rw [neg_add_eq_sub, sub_eq_zero] at h0
  exact h0.symm

variable (n) in
/-- The projection is an open embedding on each ball of radius at most `1 / 2`. -/
theorem isOpenEmbedding_proj_ball (a : Fin n → ℂ) {r : ℝ} (hr : r ≤ 1 / 2) :
    IsOpenEmbedding ((ball a r).domRestrict (proj n)) :=
  .of_continuous_injective_isOpenMap ((continuous_proj n).comp continuous_subtype_val)
    (fun z w h => Subtype.ext
      (injOn_proj_ball n a (ball_subset_ball hr z.2) (ball_subset_ball hr w.2) h))
    ((isOpenMap_proj n).domRestrict isOpen_ball)

variable (n) in
/-- The projection `ℂⁿ → ℂⁿ / ℤ[i]ⁿ` is a local homeomorphism. -/
theorem isLocalHomeomorph_proj : IsLocalHomeomorph (proj n) :=
  isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun a =>
    ⟨ball a (1 / 2), ball_mem_nhds a (by norm_num), isOpenEmbedding_proj_ball n a le_rfl⟩

end ComplexTorus

end MinimalModel
