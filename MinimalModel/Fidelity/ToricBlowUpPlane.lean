/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.Examples
import MinimalModel.Toric.Program

/-!
# The fan of the blow-up of `ℙ²` at a point

This file builds the fan of the toric surface `F₁`, the blow-up of `ℙ²` at a torus-fixed point (Cox, Little and Schenck, Example 3.1.15). It is the model of the fidelity checks of `MinimalModel/Fidelity/ToricStep.lean` for the toric program: unlike `ℙ²`, it has Picard number two, so a toric step starts on it.

The rays are spanned by `e₁ = (1, 0)`, `e₂ = (0, 1)`, `e₀ = (-1, -1)` of `ℙ²` and by `e₃ = e₁ + e₂ = (1, 1)`. The maximal cones are `c13 = cone(e₁, e₃)`, `c32 = cone(e₃, e₂)` and the cones `c20` and `c01` of `ℙ²`. The ray `r3` of `e₃` is the exceptional curve `E`.

* `BlowUpP2.fan` is a complete simplicial fan with four rays.
* The anticanonical divisor `-K` has the support function `min(-x₀, -x₁, 2x₀ - x₁, -x₀ + 2x₁)`, which is strictly convex at each maximal cone, so `-K` is ample and the fan is projective (`BlowUpP2.isProjectiveFan`).
* The cones `c13` and `c32` are a wall pair with the wall `r3`. The relation `e₂ = -e₁ + e₃` gives the wall data, and the degree of the prime divisor `D₃ = E` on this wall is `-1` (`BlowUpP2.degree_single_ray3`), the self-intersection of `E`.
-/

namespace MinimalModel.Toric.BlowUpP2

open P2 (ext eq_zero e1 e2 e0 e1_zero e1_one e2_zero e2_one e0_zero e0_one e1_ne_zero e2_ne_zero
  e0_ne_zero r1 r2 r0 c20 c01 mem_r1 mem_r2 mem_r0 mem_c20 mem_c01 isStronglyConvex_r1
  isStronglyConvex_r2 isStronglyConvex_r0 isStronglyConvex_c20 isStronglyConvex_c01 r2_le_c20
  r0_le_c20 r0_le_c01 r1_le_c01 r2_face_c20 r0_face_c20 r0_face_c01 r1_face_c01 r1_inf_r2
  r1_inf_r0 r2_inf_r0 r2_inf_r1 r0_inf_r1 r0_inf_r2 r1_inf_c20 r2_inf_c01 c20_inf_r1 c01_inf_r2
  c20_inf_c01 c01_inf_c20 form form_apply isFaceOf_of_form isSimplicial_pair not_isRay_of_mem
  not_isRay_c20 not_isRay_c01 isRay_r1 isRay_r2 isRay_r0 toNR_e1_mem_r1 toNR_e2_mem_r2
  toNR_e0_mem_r0 toNR_e2_mem_c20 toNR_e0_mem_c20 toNR_e0_mem_c01 toNR_e1_mem_c01 r1_ne_r2 r1_ne_r0
  r2_ne_r0 rayGenerator_r1 rayGenerator_r2 rayGenerator_r0)

/-- The lattice point `e₃ = e₁ + e₂ = (1, 1)`. -/
def e3 : Fin 2 → ℤ := ![1, 1]

/-- A coordinate of `e3`. -/
@[simp]
theorem e3_zero : e3 0 = 1 := rfl
/-- A coordinate of `e3`. -/
@[simp]
theorem e3_one : e3 1 = 1 := rfl

/-- The point `e₃` is not zero. -/
theorem e3_ne_zero : e3 ≠ 0 := fun h => by simpa using congrFun h 0

/-- The point `e₃` is primitive. -/
theorem isPrimitive_e3 : IsPrimitive e3 := isPrimitive_of_isUnit (i := 0) (by simp)

/-- The ray `ℝ≥0 · e₃`, the exceptional curve. -/
noncomputable def r3 : PointedCone ℝ (NR 2) := latticeCone {e3}

/-- The 2-cone spanned by `e₁` and `e₃`. -/
noncomputable def c13 : PointedCone ℝ (NR 2) := latticeCone {e1, e3}

/-- The 2-cone spanned by `e₃` and `e₂`. -/
noncomputable def c32 : PointedCone ℝ (NR 2) := latticeCone {e3, e2}

/-- The vectors of `r3` in coordinates. -/
theorem mem_r3 {x : NR 2} : x ∈ r3 ↔ 0 ≤ x 0 ∧ x 1 = x 0 := by
  rw [r3, mem_latticeCone_singleton]
  constructor
  · rintro ⟨r, hr, rfl⟩
    simpa using hr
  · rintro ⟨h0, h1⟩
    exact ⟨x 0, h0, ext (by simp) (by simp [h1])⟩

/-- The vectors of `c13` in coordinates. -/
theorem mem_c13 {x : NR 2} : x ∈ c13 ↔ 0 ≤ x 1 ∧ x 1 ≤ x 0 := by
  rw [c13, mem_latticeCone_pair]
  constructor
  · rintro ⟨r, s, hr, hs, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, toNR_apply, e1_zero, e1_one, e3_zero,
      e3_one, Int.cast_zero, Int.cast_one]
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    refine ⟨x 0 - x 1, x 1, by linarith, h0, ext ?_ ?_⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, toNR_apply, e1_zero, e1_one, e3_zero,
        e3_one, Int.cast_zero, Int.cast_one] <;> ring

/-- The vectors of `c32` in coordinates. -/
theorem mem_c32 {x : NR 2} : x ∈ c32 ↔ 0 ≤ x 0 ∧ x 0 ≤ x 1 := by
  rw [c32, mem_latticeCone_pair]
  constructor
  · rintro ⟨r, s, hr, hs, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, toNR_apply, e3_zero, e3_one, e2_zero,
      e2_one, Int.cast_zero, Int.cast_one]
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    refine ⟨x 0, x 1 - x 0, h0, by linarith, ext ?_ ?_⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, toNR_apply, e3_zero, e3_one, e2_zero,
        e2_one, Int.cast_zero, Int.cast_one] <;> ring

/-- The cone `c13` is strongly convex. -/
theorem isStronglyConvex_c13 : IsStronglyConvex c13 := by
  intro v hv hnv
  rw [mem_c13] at hv hnv
  simp only [Pi.neg_apply] at hnv
  obtain ⟨h0, h1⟩ := hv
  obtain ⟨h2, h3⟩ := hnv
  exact ext (by rw [Pi.zero_apply]; linarith) (by rw [Pi.zero_apply]; linarith)

/-- The cone `c32` is strongly convex. -/
theorem isStronglyConvex_c32 : IsStronglyConvex c32 := by
  intro v hv hnv
  rw [mem_c32] at hv hnv
  simp only [Pi.neg_apply] at hnv
  obtain ⟨h0, h1⟩ := hv
  obtain ⟨h2, h3⟩ := hnv
  exact ext (by rw [Pi.zero_apply]; linarith) (by rw [Pi.zero_apply]; linarith)

/-- The ray `r1` lies in the cone `c13`. -/
theorem r1_le_c13 : r1 ≤ c13 := fun x hx => by
  rw [mem_r1] at hx; rw [mem_c13]; constructor <;> linarith [hx.1, hx.2]
/-- The ray `r3` lies in the cone `c13`. -/
theorem r3_le_c13 : r3 ≤ c13 := fun x hx => by
  rw [mem_r3] at hx; rw [mem_c13]; constructor <;> linarith [hx.1, hx.2]
/-- The ray `r3` lies in the cone `c32`. -/
theorem r3_le_c32 : r3 ≤ c32 := fun x hx => by
  rw [mem_r3] at hx; rw [mem_c32]; constructor <;> linarith [hx.1, hx.2]
/-- The ray `r2` lies in the cone `c32`. -/
theorem r2_le_c32 : r2 ≤ c32 := fun x hx => by
  rw [mem_r2] at hx; rw [mem_c32]; constructor <;> linarith [hx.1, hx.2]

/-- The ray `r3` is strongly convex. -/
theorem isStronglyConvex_r3 : IsStronglyConvex r3 := isStronglyConvex_c13.mono r3_le_c13

/-- The ray `r1` is a face of the cone `c13`. -/
theorem r1_face_c13 : r1.IsFaceOf c13 := isFaceOf_of_form 0 1
  (fun x hx => by rw [mem_c13] at hx; linarith [hx.1, hx.2])
  fun x => by
    rw [mem_r1, mem_c13]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩
      exact ⟨by linarith, by linarith⟩

/-- The ray `r3` is a face of the cone `c13`. -/
theorem r3_face_c13 : r3.IsFaceOf c13 := isFaceOf_of_form 1 (-1)
  (fun x hx => by rw [mem_c13] at hx; linarith [hx.1, hx.2])
  fun x => by
    rw [mem_r3, mem_c13]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩
      exact ⟨by linarith, by linarith⟩

/-- The ray `r3` is a face of the cone `c32`. -/
theorem r3_face_c32 : r3.IsFaceOf c32 := isFaceOf_of_form (-1) 1
  (fun x hx => by rw [mem_c32] at hx; linarith [hx.1, hx.2])
  fun x => by
    rw [mem_r3, mem_c32]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩
      exact ⟨by linarith, by linarith⟩

/-- The ray `r2` is a face of the cone `c32`. -/
theorem r2_face_c32 : r2.IsFaceOf c32 := isFaceOf_of_form 1 0
  (fun x hx => by rw [mem_c32] at hx; linarith [hx.1, hx.2])
  fun x => by
    rw [mem_r2, mem_c32]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩
      exact ⟨by linarith, by linarith⟩

/-! ### Intersections of cones -/

/-- Two cones whose common vectors have zero coordinates meet in the zero cone. -/
theorem inf_eq_bot {σ τ : PointedCone ℝ (NR 2)}
    (h : ∀ x, x ∈ σ → x ∈ τ → x 0 = 0 ∧ x 1 = 0) : σ ⊓ τ = ⊥ := by
  ext x
  rw [Submodule.mem_inf, Submodule.mem_bot]
  constructor
  · rintro ⟨h1, h2⟩
    exact eq_zero (h x h1 h2).1 (h x h1 h2).2
  · rintro rfl
    exact ⟨zero_mem _, zero_mem _⟩

/-- The intersection of `r1` and `r3`. -/
theorem r1_inf_r3 : r1 ⊓ r3 = ⊥ := inf_eq_bot fun x h h' => by
  rw [mem_r1] at h; rw [mem_r3] at h'; constructor <;> linarith [h.1, h.2, h'.1, h'.2]
/-- The intersection of `r2` and `r3`. -/
theorem r2_inf_r3 : r2 ⊓ r3 = ⊥ := inf_eq_bot fun x h h' => by
  rw [mem_r2] at h; rw [mem_r3] at h'; constructor <;> linarith [h.1, h.2, h'.1, h'.2]
/-- The intersection of `r0` and `r3`. -/
theorem r0_inf_r3 : r0 ⊓ r3 = ⊥ := inf_eq_bot fun x h h' => by
  rw [mem_r0] at h; rw [mem_r3] at h'; constructor <;> linarith [h.1, h.2, h'.1, h'.2]
/-- The intersection of `r1` and `c32`. -/
theorem r1_inf_c32 : r1 ⊓ c32 = ⊥ := inf_eq_bot fun x h h' => by
  rw [mem_r1] at h; rw [mem_c32] at h'; constructor <;> linarith [h.1, h.2, h'.1, h'.2]
/-- The intersection of `r2` and `c13`. -/
theorem r2_inf_c13 : r2 ⊓ c13 = ⊥ := inf_eq_bot fun x h h' => by
  rw [mem_r2] at h; rw [mem_c13] at h'; constructor <;> linarith [h.1, h.2, h'.1, h'.2]
/-- The intersection of `r0` and `c13`. -/
theorem r0_inf_c13 : r0 ⊓ c13 = ⊥ := inf_eq_bot fun x h h' => by
  rw [mem_r0] at h; rw [mem_c13] at h'; constructor <;> linarith [h.1, h.2, h'.1, h'.2]
/-- The intersection of `r0` and `c32`. -/
theorem r0_inf_c32 : r0 ⊓ c32 = ⊥ := inf_eq_bot fun x h h' => by
  rw [mem_r0] at h; rw [mem_c32] at h'; constructor <;> linarith [h.1, h.2, h'.1, h'.2]
/-- The intersection of `r3` and `c20`. -/
theorem r3_inf_c20 : r3 ⊓ c20 = ⊥ := inf_eq_bot fun x h h' => by
  rw [mem_r3] at h; rw [mem_c20] at h'; constructor <;> linarith [h.1, h.2, h'.1, h'.2]
/-- The intersection of `r3` and `c01`. -/
theorem r3_inf_c01 : r3 ⊓ c01 = ⊥ := inf_eq_bot fun x h h' => by
  rw [mem_r3] at h; rw [mem_c01] at h'; constructor <;> linarith [h.1, h.2, h'.1, h'.2]
/-- The intersection of `c13` and `c20`. -/
theorem c13_inf_c20 : c13 ⊓ c20 = ⊥ := inf_eq_bot fun x h h' => by
  rw [mem_c13] at h; rw [mem_c20] at h'; constructor <;> linarith [h.1, h.2, h'.1, h'.2]
/-- The intersection of `c32` and `c01`. -/
theorem c32_inf_c01 : c32 ⊓ c01 = ⊥ := inf_eq_bot fun x h h' => by
  rw [mem_c32] at h; rw [mem_c01] at h'; constructor <;> linarith [h.1, h.2, h'.1, h'.2]

/-- The intersection of `c13` and `c32` is the ray `r3`. -/
theorem c13_inf_c32 : c13 ⊓ c32 = r3 := by
  ext x
  rw [Submodule.mem_inf, mem_c13, mem_c32, mem_r3]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2, h3⟩
    exact ⟨h2, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨⟨by linarith, by linarith⟩, h0, by linarith⟩

/-- The intersection of `c13` and `c01` is the ray `r1`. -/
theorem c13_inf_c01 : c13 ⊓ c01 = r1 := by
  ext x
  rw [Submodule.mem_inf, mem_c13, mem_c01, mem_r1]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2, h3⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The intersection of `c32` and `c20` is the ray `r2`. -/
theorem c32_inf_c20 : c32 ⊓ c20 = r2 := by
  ext x
  rw [Submodule.mem_inf, mem_c32, mem_c20, mem_r2]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2, h3⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The intersection of `r3` and `r1`. -/
theorem r3_inf_r1 : r3 ⊓ r1 = ⊥ := by rw [inf_comm, r1_inf_r3]
/-- The intersection of `r3` and `r2`. -/
theorem r3_inf_r2 : r3 ⊓ r2 = ⊥ := by rw [inf_comm, r2_inf_r3]
/-- The intersection of `r3` and `r0`. -/
theorem r3_inf_r0 : r3 ⊓ r0 = ⊥ := by rw [inf_comm, r0_inf_r3]
/-- The intersection of `c32` and `r1`. -/
theorem c32_inf_r1 : c32 ⊓ r1 = ⊥ := by rw [inf_comm, r1_inf_c32]
/-- The intersection of `c13` and `r2`. -/
theorem c13_inf_r2 : c13 ⊓ r2 = ⊥ := by rw [inf_comm, r2_inf_c13]
/-- The intersection of `c13` and `r0`. -/
theorem c13_inf_r0 : c13 ⊓ r0 = ⊥ := by rw [inf_comm, r0_inf_c13]
/-- The intersection of `c32` and `r0`. -/
theorem c32_inf_r0 : c32 ⊓ r0 = ⊥ := by rw [inf_comm, r0_inf_c32]
/-- The intersection of `c20` and `r3`. -/
theorem c20_inf_r3 : c20 ⊓ r3 = ⊥ := by rw [inf_comm, r3_inf_c20]
/-- The intersection of `c01` and `r3`. -/
theorem c01_inf_r3 : c01 ⊓ r3 = ⊥ := by rw [inf_comm, r3_inf_c01]
/-- The intersection of `c20` and `c13`. -/
theorem c20_inf_c13 : c20 ⊓ c13 = ⊥ := by rw [inf_comm, c13_inf_c20]
/-- The intersection of `c01` and `c32`. -/
theorem c01_inf_c32 : c01 ⊓ c32 = ⊥ := by rw [inf_comm, c32_inf_c01]
/-- The intersection of `c32` and `c13`. -/
theorem c32_inf_c13 : c32 ⊓ c13 = r3 := by rw [inf_comm, c13_inf_c32]
/-- The intersection of `c01` and `c13`. -/
theorem c01_inf_c13 : c01 ⊓ c13 = r1 := by rw [inf_comm, c13_inf_c01]
/-- The intersection of `c20` and `c32`. -/
theorem c20_inf_c32 : c20 ⊓ c32 = r2 := by rw [inf_comm, c32_inf_c20]

/-! ### The fan -/

/-- The cones of the fan of `F₁`: the zero cone, four rays and four 2-cones. -/
def cones : Set (PointedCone ℝ (NR 2)) := {⊥, r1, r2, r0, r3, c13, c32, c20, c01}

/-- The cones of the fan of `F₁`. -/
theorem mem_cones {σ : PointedCone ℝ (NR 2)} :
    σ ∈ cones ↔ σ = ⊥ ∨ σ = r1 ∨ σ = r2 ∨ σ = r0 ∨ σ = r3 ∨ σ = c13 ∨ σ = c32 ∨ σ = c20 ∨
      σ = c01 :=
  Iff.rfl

/-- The fan of `F₁`, the blow-up of `ℙ²` at a torus-fixed point. -/
noncomputable def fan : Fan 2 where
  cones := cones
  finite := (((((((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert
    _).insert _).insert _).insert _)
  rational σ hσ := by
    rcases mem_cones.mp hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isRationalPolyhedral_bot
    · exact ⟨{e1}, rfl⟩
    · exact ⟨{e2}, rfl⟩
    · exact ⟨{e0}, rfl⟩
    · exact ⟨{e3}, rfl⟩
    · exact ⟨{e1, e3}, rfl⟩
    · exact ⟨{e3, e2}, rfl⟩
    · exact ⟨{e2, e0}, rfl⟩
    · exact ⟨{e0, e1}, rfl⟩
  stronglyConvex σ hσ := by
    rcases mem_cones.mp hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isStronglyConvex_bot
    · exact isStronglyConvex_r1
    · exact isStronglyConvex_r2
    · exact isStronglyConvex_r0
    · exact isStronglyConvex_r3
    · exact isStronglyConvex_c13
    · exact isStronglyConvex_c32
    · exact isStronglyConvex_c20
    · exact isStronglyConvex_c01
  face_mem σ hσ τ hτ := by
    rw [mem_cones]
    rcases mem_cones.mp hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (le_bot_iff.mp hτ.le)
    · rcases eq_bot_or_eq_of_isFaceOf_latticeCone_singleton hτ with rfl | rfl <;> simp [r1]
    · rcases eq_bot_or_eq_of_isFaceOf_latticeCone_singleton hτ with rfl | rfl <;> simp [r2]
    · rcases eq_bot_or_eq_of_isFaceOf_latticeCone_singleton hτ with rfl | rfl <;> simp [r0]
    · rcases eq_bot_or_eq_of_isFaceOf_latticeCone_singleton hτ with rfl | rfl <;> simp [r3]
    · rcases eq_of_isFaceOf_latticeCone_pair hτ with rfl | rfl | rfl | rfl <;>
        simp [r1, r3, c13]
    · rcases eq_of_isFaceOf_latticeCone_pair hτ with rfl | rfl | rfl | rfl <;>
        simp [r3, r2, c32]
    · rcases eq_of_isFaceOf_latticeCone_pair hτ with rfl | rfl | rfl | rfl <;>
        simp [r2, r0, c20]
    · rcases eq_of_isFaceOf_latticeCone_pair hτ with rfl | rfl | rfl | rfl <;>
        simp [r0, r1, c01]
  inter_face σ hσ τ hτ := by
    rcases mem_cones.mp hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases mem_cones.mp hτ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [inf_idem, bot_inf_eq, inf_bot_eq, r1_inf_r2, r1_inf_r0, r2_inf_r0, r2_inf_r1,
        r0_inf_r1, r0_inf_r2, r1_inf_r3, r2_inf_r3, r0_inf_r3, r3_inf_r1, r3_inf_r2, r3_inf_r0,
        r1_inf_c32, c32_inf_r1, r1_inf_c20, c20_inf_r1, r2_inf_c13, c13_inf_r2, r2_inf_c01,
        c01_inf_r2, r0_inf_c13, c13_inf_r0, r0_inf_c32, c32_inf_r0, r3_inf_c20, c20_inf_r3,
        r3_inf_c01, c01_inf_r3, c13_inf_c32, c32_inf_c13, c13_inf_c20, c20_inf_c13, c13_inf_c01,
        c01_inf_c13, c32_inf_c20, c20_inf_c32, c32_inf_c01, c01_inf_c32, c20_inf_c01, c01_inf_c20,
        inf_of_le_left r1_le_c13, inf_of_le_right r1_le_c13, inf_of_le_left r3_le_c13,
        inf_of_le_right r3_le_c13, inf_of_le_left r3_le_c32, inf_of_le_right r3_le_c32,
        inf_of_le_left r2_le_c32, inf_of_le_right r2_le_c32, inf_of_le_left r2_le_c20,
        inf_of_le_right r2_le_c20, inf_of_le_left r0_le_c20, inf_of_le_right r0_le_c20,
        inf_of_le_left r0_le_c01, inf_of_le_right r0_le_c01, inf_of_le_left r1_le_c01,
        inf_of_le_right r1_le_c01] <;>
      first
      | exact PointedCone.IsFaceOf.refl _
      | exact bot_isFaceOf isStronglyConvex_r1
      | exact bot_isFaceOf isStronglyConvex_r2
      | exact bot_isFaceOf isStronglyConvex_r0
      | exact bot_isFaceOf isStronglyConvex_r3
      | exact bot_isFaceOf isStronglyConvex_c13
      | exact bot_isFaceOf isStronglyConvex_c32
      | exact bot_isFaceOf isStronglyConvex_c20
      | exact bot_isFaceOf isStronglyConvex_c01
      | exact r1_face_c13
      | exact r3_face_c13
      | exact r3_face_c32
      | exact r2_face_c32
      | exact r2_face_c20
      | exact r0_face_c20
      | exact r0_face_c01
      | exact r1_face_c01

/-- The ray `r1` is a cone of the fan of `F₁`. -/
theorem r1_mem : r1 ∈ fan.cones := Or.inr (Or.inl rfl)
/-- The ray `r2` is a cone of the fan of `F₁`. -/
theorem r2_mem : r2 ∈ fan.cones := Or.inr (Or.inr (Or.inl rfl))
/-- The ray `r0` is a cone of the fan of `F₁`. -/
theorem r0_mem : r0 ∈ fan.cones := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
/-- The ray `r3` is a cone of the fan of `F₁`. -/
theorem r3_mem : r3 ∈ fan.cones := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
/-- The cone `c13` is a cone of the fan of `F₁`. -/
theorem c13_mem : c13 ∈ fan.cones := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
/-- The cone `c32` is a cone of the fan of `F₁`. -/
theorem c32_mem : c32 ∈ fan.cones :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
/-- The cone `c20` is a cone of the fan of `F₁`. -/
theorem c20_mem : c20 ∈ fan.cones :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
/-- The cone `c01` is a cone of the fan of `F₁`. -/
theorem c01_mem : c01 ∈ fan.cones :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))

/-- The fan of `F₁` is complete: each vector of `ℝ²` is in one of the four 2-cones. -/
theorem isComplete : fan.IsComplete := by
  refine Set.eq_univ_of_forall fun x => (fan.mem_support).mpr ?_
  rcases le_total 0 (x 0) with h0 | h0 <;> rcases le_total 0 (x 1) with h1 | h1
  · rcases le_total (x 1) (x 0) with h | h
    · exact ⟨c13, c13_mem, mem_c13.mpr ⟨h1, h⟩⟩
    · exact ⟨c32, c32_mem, mem_c32.mpr ⟨h0, h⟩⟩
  · exact ⟨c01, c01_mem, mem_c01.mpr ⟨h1, by linarith⟩⟩
  · exact ⟨c20, c20_mem, mem_c20.mpr ⟨h0, by linarith⟩⟩
  · rcases le_total (x 0) (x 1) with h | h
    · exact ⟨c20, c20_mem, mem_c20.mpr ⟨h0, h⟩⟩
    · exact ⟨c01, c01_mem, mem_c01.mpr ⟨h1, h⟩⟩

/-- The fan of `F₁` is simplicial. -/
theorem isSimplicialFan : fan.IsSimplicialFan := by
  intro σ hσ
  rcases mem_cones.mp hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isSimplicial_bot
  · exact isSimplicial_latticeCone_singleton e1_ne_zero
  · exact isSimplicial_latticeCone_singleton e2_ne_zero
  · exact isSimplicial_latticeCone_singleton e0_ne_zero
  · exact isSimplicial_latticeCone_singleton e3_ne_zero
  · refine isSimplicial_pair (fun h => by simpa using congrFun h 1) fun c d h => ?_
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    constructor <;> linarith
  · refine isSimplicial_pair (fun h => by simpa using congrFun h 0) fun c d h => ?_
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    constructor <;> linarith
  · exact P2.isSimplicialFan c20 P2.c20_mem
  · exact P2.isSimplicialFan c01 P2.c01_mem

/-! ### The rays -/

/-- The vector of `e1` lies in `c13`. -/
theorem toNR_e1_mem_c13 : toNR e1 ∈ c13 := toNR_mem_latticeCone (by simp)
/-- The vector of `e3` lies in `c13`. -/
theorem toNR_e3_mem_c13 : toNR e3 ∈ c13 := toNR_mem_latticeCone (by simp)
/-- The vector of `e3` lies in `c32`. -/
theorem toNR_e3_mem_c32 : toNR e3 ∈ c32 := toNR_mem_latticeCone (by simp)
/-- The vector of `e2` lies in `c32`. -/
theorem toNR_e2_mem_c32 : toNR e2 ∈ c32 := toNR_mem_latticeCone (by simp)
/-- The vector of `e3` lies in `r3`. -/
theorem toNR_e3_mem_r3 : toNR e3 ∈ r3 := toNR_mem_latticeCone (Finset.mem_singleton_self _)

/-- The 2-cone `c13` is not a ray. -/
theorem not_isRay_c13 : ¬ IsRay c13 :=
  not_isRay_of_mem toNR_e1_mem_c13 toNR_e3_mem_c13 (toNR_ne_zero e1_ne_zero) fun a b h => by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    constructor <;> linarith

/-- The 2-cone `c32` is not a ray. -/
theorem not_isRay_c32 : ¬ IsRay c32 :=
  not_isRay_of_mem toNR_e3_mem_c32 toNR_e2_mem_c32 (toNR_ne_zero e3_ne_zero) fun a b h => by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    constructor <;> linarith

/-- The cone `r3` is a ray. -/
theorem isRay_r3 : IsRay r3 := ⟨e3, e3_ne_zero, rfl⟩

/-- The rays of the fan of `F₁` are `r1`, `r2`, `r0` and `r3`. -/
theorem rays_fan : fan.rays = {r1, r2, r0, r3} := by
  ext ρ
  rw [Fan.mem_rays]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hρ, hr⟩
    rcases mem_cones.mp hρ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hr.ne_bot
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact absurd hr not_isRay_c13
    · exact absurd hr not_isRay_c32
    · exact absurd hr not_isRay_c20
    · exact absurd hr not_isRay_c01
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨r1_mem, isRay_r1⟩
    · exact ⟨r2_mem, isRay_r2⟩
    · exact ⟨r0_mem, isRay_r0⟩
    · exact ⟨r3_mem, isRay_r3⟩

/-- The primitive generator of `r3` is `e₃`. -/
theorem rayGenerator_r3 : rayGenerator r3 = e3 := rayGenerator_latticeCone isPrimitive_e3

/-- The ray `r1` as a ray of the fan of `F₁`. -/
noncomputable def ray1 : fan.Ray := ⟨r1, r1_mem, isRay_r1⟩
/-- The ray `r2` as a ray of the fan of `F₁`. -/
noncomputable def ray2 : fan.Ray := ⟨r2, r2_mem, isRay_r2⟩
/-- The ray `r0` as a ray of the fan of `F₁`. -/
noncomputable def ray0 : fan.Ray := ⟨r0, r0_mem, isRay_r0⟩
/-- The ray `r3` as a ray of the fan of `F₁`: the exceptional curve `E`. -/
noncomputable def ray3 : fan.Ray := ⟨r3, r3_mem, isRay_r3⟩

/-- The generator of `ray1` is `e₁`. -/
theorem generator_ray1 : fan.generator ray1 = e1 := rayGenerator_r1
/-- The generator of `ray2` is `e₂`. -/
theorem generator_ray2 : fan.generator ray2 = e2 := rayGenerator_r2
/-- The generator of `ray0` is `e₀`. -/
theorem generator_ray0 : fan.generator ray0 = e0 := rayGenerator_r0
/-- The generator of `ray3` is `e₃`. -/
theorem generator_ray3 : fan.generator ray3 = e3 := rayGenerator_r3

/-- Each ray of the fan of `F₁` is `ray1`, `ray2`, `ray0` or `ray3`. -/
theorem ray_eq (ρ : fan.Ray) : ρ = ray1 ∨ ρ = ray2 ∨ ρ = ray0 ∨ ρ = ray3 := by
  have h : ρ.1 ∈ ({r1, r2, r0, r3} : Set (PointedCone ℝ (NR 2))) :=
    (Set.ext_iff.mp rays_fan ρ.1).mp ρ.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))

/-- The rays `ray1` and `ray3` are different. -/
theorem ray1_ne_ray3 : ray1 ≠ ray3 := fun h => by
  have h' : r1 = r3 := congrArg Subtype.val h
  have hm : toNR e1 ∈ r3 := by rw [← h']; exact toNR_e1_mem_r1
  have := (mem_r3.mp hm).2
  norm_num [toNR_apply] at this
/-- The rays `ray2` and `ray3` are different. -/
theorem ray2_ne_ray3 : ray2 ≠ ray3 := fun h => by
  have h' : r2 = r3 := congrArg Subtype.val h
  have hm : toNR e2 ∈ r3 := by rw [← h']; exact toNR_e2_mem_r2
  have := (mem_r3.mp hm).2
  norm_num [toNR_apply] at this

/-! ### Maximal cones and the wall of the exceptional curve -/

/-- A cone that contains a vector outside `σ` is not in `σ`. -/
theorem not_le_of_mem {σ τ : PointedCone ℝ (NR 2)} {x : NR 2} (hx : x ∈ τ) (hn : x ∉ σ) :
    ¬ τ ≤ σ := fun h => hn (h hx)

/-- The maximal cones of the fan of `F₁` are its four 2-cones. -/
theorem eq_of_isMaximalCone {σ : PointedCone ℝ (NR 2)} (h : fan.IsMaximalCone σ) :
    σ = c13 ∨ σ = c32 ∨ σ = c20 ∨ σ = c01 := by
  rcases mem_cones.mp h.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine absurd (h.2 c13_mem bot_le) (not_le_of_mem toNR_e1_mem_c13 fun h0 => ?_)
    exact toNR_ne_zero e1_ne_zero ((Submodule.mem_bot _).mp h0)
  · refine absurd (h.2 c13_mem r1_le_c13) (not_le_of_mem toNR_e3_mem_c13 fun h0 => ?_)
    have := (mem_r1.mp h0).2
    simp [toNR_apply] at this
  · refine absurd (h.2 c32_mem r2_le_c32) (not_le_of_mem toNR_e3_mem_c32 fun h0 => ?_)
    have := (mem_r2.mp h0).1
    simp [toNR_apply] at this
  · refine absurd (h.2 c20_mem r0_le_c20) (not_le_of_mem toNR_e2_mem_c20 fun h0 => ?_)
    have := (mem_r0.mp h0).2
    simp [toNR_apply] at this
  · refine absurd (h.2 c13_mem r3_le_c13) (not_le_of_mem toNR_e1_mem_c13 fun h0 => ?_)
    have := (mem_r3.mp h0).2
    simp [toNR_apply] at this
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- The point `(2, 1)` is in `c13`. -/
theorem two_one_mem_c13 : (![2, 1] : NR 2) ∈ c13 :=
  mem_c13.mpr (by norm_num)

/-- The point `(1, 2)` is in `c32`. -/
theorem one_two_mem_c32 : (![1, 2] : NR 2) ∈ c32 :=
  mem_c32.mpr (by norm_num)

/-- The only cone of `F₁` that has the point `(2, 1)` is `c13`. -/
theorem eq_c13_of_mem {σ : PointedCone ℝ (NR 2)} (hσ : σ ∈ fan.cones)
    (h : (![2, 1] : NR 2) ∈ σ) : σ = c13 := by
  rcases mem_cones.mp hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 := congrFun ((Submodule.mem_bot _).mp h) 0
    norm_num at h0
  · have := (mem_r1.mp h).2
    norm_num at this
  · have := (mem_r2.mp h).1
    norm_num at this
  · have := (mem_r0.mp h).1
    norm_num at this
  · have := (mem_r3.mp h).2
    norm_num at this
  · rfl
  · have := (mem_c32.mp h).2
    norm_num at this
  · have := (mem_c20.mp h).1
    norm_num at this
  · have := (mem_c01.mp h).1
    norm_num at this

/-- The only cone of `F₁` that has the point `(1, 2)` is `c32`. -/
theorem eq_c32_of_mem {σ : PointedCone ℝ (NR 2)} (hσ : σ ∈ fan.cones)
    (h : (![1, 2] : NR 2) ∈ σ) : σ = c32 := by
  rcases mem_cones.mp hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 := congrFun ((Submodule.mem_bot _).mp h) 0
    norm_num at h0
  · have := (mem_r1.mp h).2
    norm_num at this
  · have := (mem_r2.mp h).1
    norm_num at this
  · have := (mem_r0.mp h).1
    norm_num at this
  · have := (mem_r3.mp h).2
    norm_num at this
  · have := (mem_c13.mp h).2
    norm_num at this
  · rfl
  · have := (mem_c20.mp h).1
    norm_num at this
  · have := (mem_c01.mp h).1
    norm_num at this

/-- The cone `c13` is a maximal cone of `F₁`. -/
theorem isMaximalCone_c13 : fan.IsMaximalCone c13 :=
  ⟨c13_mem, fun _ hσ hle => (eq_c13_of_mem hσ (hle two_one_mem_c13)).le⟩

/-- The cone `c32` is a maximal cone of `F₁`. -/
theorem isMaximalCone_c32 : fan.IsMaximalCone c32 :=
  ⟨c32_mem, fun _ hσ hle => (eq_c32_of_mem hσ (hle one_two_mem_c32)).le⟩

/-- The cones `c13` and `c32` are different: the point `(2, 1)` is in `c13` and not in `c32`. -/
theorem c13_ne_c32 : c13 ≠ c32 := fun h => by
  have := (mem_c32.mp (h ▸ two_one_mem_c13)).2
  norm_num at this

/-- The real span of the ray `r3` is the line of `e₃`. -/
theorem span_r3 : Submodule.span ℝ (r3 : Set (NR 2)) = ℝ ∙ toNR e3 := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    obtain ⟨-, h1⟩ := mem_r3.mp hx
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨x 0, ext (by simp [toNR_apply]) (by simp [toNR_apply, h1])⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span toNR_e3_mem_r3

/-- The ray `r3` has dimension one. -/
theorem coneDim_r3 : coneDim r3 = 1 := by
  rw [coneDim, span_r3, finrank_span_singleton (toNR_ne_zero e3_ne_zero)]

/-- The cones `c13` and `c32` are a wall pair, with the wall `r3`. -/
theorem isWallPair_c13_c32 : fan.IsWallPair c13 c32 :=
  ⟨isMaximalCone_c13, isMaximalCone_c32, c13_ne_c32, by rw [c13_inf_c32, coneDim_r3]⟩

/-- The ray `r2` is not in the cone `c13`. -/
theorem not_r2_le_c13 : ¬ r2 ≤ c13 :=
  not_le_of_mem toNR_e2_mem_r2 fun h => by
    have := (mem_c13.mp h).2
    norm_num [toNR_apply] at this

open Classical in
/-- The wall between `c13` and `c32`. The ray of `c32` that is not in `c13` is `r2`, and `e₂ = -e₁ + e₃`. -/
noncomputable def wallData_c13_c32 : fan.WallData c13 c32 where
  ray := ray2
  ray_le := r2_le_c32
  ray_not_le := not_r2_le_c13
  eq_or_le ρ hρ := by
    rcases ray_eq ρ with rfl | rfl | rfl | rfl
    · refine absurd hρ (not_le_of_mem toNR_e1_mem_r1 fun h => ?_)
      have := (mem_c32.mp h).2
      norm_num [toNR_apply] at this
    · exact Or.inl rfl
    · refine absurd hρ (not_le_of_mem toNR_e0_mem_r0 fun h => ?_)
      have := (mem_c32.mp h).1
      norm_num [toNR_apply] at this
    · exact Or.inr r3_le_c13
  base := Finset.cons ray1 {ray3} (Finset.notMem_singleton.mpr ray1_ne_ray3)
  base_le ρ hρ := by
    rcases Finset.mem_cons.mp hρ with h | h
    · rw [h]
      exact r1_le_c13
    · rw [Finset.mem_singleton.mp h]
      exact r3_le_c13
  coeff ρ := if ρ = ray3 then 1 else -1
  relation := by
    rw [Finset.sum_cons, Finset.sum_singleton, generator_ray1, generator_ray2, generator_ray3]
    exact ext (by simp [ray1_ne_ray3, toNR_apply]) (by simp [ray1_ne_ray3, toNR_apply])

/-- The degree of a divisor on the wall between `c13` and `c32` is `a₂ + a₁ - a₃`. -/
theorem degree_c13_c32 (D : fan.TDivisor ℝ) :
    wallData_c13_c32.degree D = D ray2 + D ray1 - D ray3 := by
  simp only [Fan.WallData.degree, wallData_c13_c32, Finset.sum_cons, Finset.sum_singleton,
    ray1_ne_ray3, ↓reduceIte]
  ring

/-- The degree of the exceptional divisor `D₃ = E` on its own wall is `-1`. -/
theorem degree_single_ray3 : wallData_c13_c32.degree (Finsupp.single ray3 1) = -1 := by
  rw [degree_c13_c32]
  simp [ray2_ne_ray3.symm, ray1_ne_ray3.symm]

/-! ### The anticanonical divisor is ample -/

/-- The support function of `-K` on `F₁`: the minimum of the linear forms `(-1, 0)`, `(0, -1)`, `(2, -1)` and `(-1, 2)` of `-K` on the four 2-cones. -/
noncomputable def negKSupport (x : NR 2) : ℝ :=
  min (min (min (form (-1) 0 x) (form 0 (-1) x)) (form 2 (-1) x)) (form (-1) 2 x)

/-- The support function of `-K` is at most the form `(-1, 0)`. -/
theorem negKSupport_le_a (x : NR 2) : negKSupport x ≤ form (-1) 0 x :=
  (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
/-- The support function of `-K` is at most the form `(0, -1)`. -/
theorem negKSupport_le_b (x : NR 2) : negKSupport x ≤ form 0 (-1) x :=
  (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
/-- The support function of `-K` is at most the form `(2, -1)`. -/
theorem negKSupport_le_c (x : NR 2) : negKSupport x ≤ form 2 (-1) x :=
  (min_le_left _ _).trans (min_le_right _ _)
/-- The support function of `-K` is at most the form `(-1, 2)`. -/
theorem negKSupport_le_d (x : NR 2) : negKSupport x ≤ form (-1) 2 x :=
  min_le_right _ _

/-- The support function is the linear form `m` at `x` when `m` is one of the four forms and is the least of them at `x`. -/
theorem negKSupport_eq {x : NR 2} {m : NR 2 →ₗ[ℝ] ℝ} (hle : negKSupport x ≤ m x)
    (h1 : m x ≤ form (-1) 0 x) (h2 : m x ≤ form 0 (-1) x) (h3 : m x ≤ form 2 (-1) x)
    (h4 : m x ≤ form (-1) 2 x) : negKSupport x = m x :=
  le_antisymm hle (le_min (le_min (le_min h1 h2) h3) h4)

/-- On `c13` the support function of `-K` is `(-1, 0)`. -/
theorem negKSupport_c13 (x : NR 2) (hx : x ∈ c13) : negKSupport x = form (-1) 0 x := by
  obtain ⟨h0, h1⟩ := mem_c13.mp hx
  refine negKSupport_eq (negKSupport_le_a x) ?_ ?_ ?_ ?_ <;> simp only [form_apply] <;> linarith

/-- On `c32` the support function of `-K` is `(0, -1)`. -/
theorem negKSupport_c32 (x : NR 2) (hx : x ∈ c32) : negKSupport x = form 0 (-1) x := by
  obtain ⟨h0, h1⟩ := mem_c32.mp hx
  refine negKSupport_eq (negKSupport_le_b x) ?_ ?_ ?_ ?_ <;> simp only [form_apply] <;> linarith

/-- On `c20` the support function of `-K` is `(2, -1)`. -/
theorem negKSupport_c20 (x : NR 2) (hx : x ∈ c20) : negKSupport x = form 2 (-1) x := by
  obtain ⟨h0, h1⟩ := mem_c20.mp hx
  refine negKSupport_eq (negKSupport_le_c x) ?_ ?_ ?_ ?_ <;> simp only [form_apply] <;> linarith

/-- On `c01` the support function of `-K` is `(-1, 2)`. -/
theorem negKSupport_c01 (x : NR 2) (hx : x ∈ c01) : negKSupport x = form (-1) 2 x := by
  obtain ⟨h0, h1⟩ := mem_c01.mp hx
  refine negKSupport_eq (negKSupport_le_d x) ?_ ?_ ?_ ?_ <;> simp only [form_apply] <;> linarith

/-- `negKSupport` is the support function of the anticanonical divisor `-K` of `F₁`. -/
theorem isSupportFunctionOf_negKSupport :
    fan.IsSupportFunctionOf (-fan.canonicalReal) negKSupport := by
  refine ⟨fun σ hσ => ?_, fun ρ => ?_⟩
  · rcases mem_cones.mp hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, fun x hx =>
        negKSupport_c13 x ((bot_le : (⊥ : PointedCone ℝ (NR 2)) ≤ c13) hx)⟩
    · exact ⟨_, fun x hx => negKSupport_c13 x (r1_le_c13 hx)⟩
    · exact ⟨_, fun x hx => negKSupport_c32 x (r2_le_c32 hx)⟩
    · exact ⟨_, fun x hx => negKSupport_c20 x (r0_le_c20 hx)⟩
    · exact ⟨_, fun x hx => negKSupport_c13 x (r3_le_c13 hx)⟩
    · exact ⟨_, negKSupport_c13⟩
    · exact ⟨_, negKSupport_c32⟩
    · exact ⟨_, negKSupport_c20⟩
    · exact ⟨_, negKSupport_c01⟩
  · simp only [Finsupp.coe_neg, Pi.neg_apply, Fan.canonicalReal_apply, neg_neg]
    rcases ray_eq ρ with rfl | rfl | rfl | rfl
    · rw [generator_ray1, negKSupport_c13 _ toNR_e1_mem_c13, form_apply]
      simp [toNR_apply]
    · rw [generator_ray2, negKSupport_c32 _ toNR_e2_mem_c32, form_apply]
      simp [toNR_apply]
    · rw [generator_ray0, negKSupport_c20 _ toNR_e0_mem_c20, form_apply]
      norm_num [toNR_apply]
    · rw [generator_ray3, negKSupport_c13 _ toNR_e3_mem_c13, form_apply]
      simp [toNR_apply]

/-- The anticanonical divisor `-K` of `F₁` is ample: its support function is strictly convex at each maximal cone. -/
theorem isAmple_neg_canonical : fan.IsAmple (-fan.canonicalReal) := by
  refine ⟨negKSupport, isSupportFunctionOf_negKSupport, fun τ _ σ hσ _ => ?_⟩
  rcases eq_of_isMaximalCone hσ with rfl | rfl | rfl | rfl
  · refine ⟨form (-1) 0, negKSupport_c13, fun x _ hx => ?_⟩
    simp only [mem_c13, not_and_or, not_le] at hx
    rcases hx with h | h
    · exact (negKSupport_le_d x).trans_lt (by simp only [form_apply]; linarith)
    · exact (negKSupport_le_b x).trans_lt (by simp only [form_apply]; linarith)
  · refine ⟨form 0 (-1), negKSupport_c32, fun x _ hx => ?_⟩
    simp only [mem_c32, not_and_or, not_le] at hx
    rcases hx with h | h
    · exact (negKSupport_le_c x).trans_lt (by simp only [form_apply]; linarith)
    · exact (negKSupport_le_a x).trans_lt (by simp only [form_apply]; linarith)
  · refine ⟨form 2 (-1), negKSupport_c20, fun x _ hx => ?_⟩
    simp only [mem_c20, not_and_or, not_le] at hx
    rcases hx with h | h
    · exact (negKSupport_le_b x).trans_lt (by simp only [form_apply]; linarith)
    · exact (negKSupport_le_d x).trans_lt (by simp only [form_apply]; linarith)
  · refine ⟨form (-1) 2, negKSupport_c01, fun x _ hx => ?_⟩
    simp only [mem_c01, not_and_or, not_le] at hx
    rcases hx with h | h
    · exact (negKSupport_le_a x).trans_lt (by simp only [form_apply]; linarith)
    · exact (negKSupport_le_c x).trans_lt (by simp only [form_apply]; linarith)

/-- The fan of `F₁` is projective: it is complete, and `-K` is an ample R-Cartier divisor. -/
theorem isProjectiveFan : fan.IsProjectiveFan :=
  ⟨isComplete, _, isSupportFunctionOf_negKSupport.isRCartier, isAmple_neg_canonical⟩

end MinimalModel.Toric.BlowUpP2
