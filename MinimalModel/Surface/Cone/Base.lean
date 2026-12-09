/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.Cone.Finiteness
import MinimalModel.Surface.Cone.Minkowski

/-!
# The compact base of the cone of curves

This file applies the convex geometry of `MinimalModel/Surface/Cone/Minkowski.lean` (step R8 of the
plan `docs/reductions/S11-surface-cone.md`) to the cone of curves of a smooth projective surface
with an ample divisor `H`. The classes of `NE(X)` lie in the finite dimensional space `N₁(X)`,
and `H` is positive on each nonzero class of `NE(X)` by Kleiman's criterion, so the base
`NE(X) ∩ (H = 1)` is compact. Consequences:

* a divisor `D` positive on each nonzero class of `NE(X)` has `D ≥ δ H` on `NE(X)` for some
  `δ > 0` (`ConeSurface.exists_pos_mul_le`);
* each divisor `D` has `|D| ≤ κ H` on `NE(X)` for some `κ` (`ConeSurface.exists_abs_le`);
* so `L + s K` is nef for a small `s > 0` when `L` is positive on each nonzero class
  (`ConeSurface.exists_isNef_add_smul`);
* each class of a closed subcone of `NE(X)` is a finite sum of generators of extremal rays of
  the subcone (`ConeSurface.exists_sum_extremal`).
-/

universe u

open AlgebraicGeometry Order Filter Topology

namespace MinimalModel

namespace Surface

variable {k : Type u} [Field k]

namespace ConeSurface

variable {A : PairModel k} {H : Divisor ℤ A.X} (S : ConeSurface A H)
include S

/-- The value of the classes of `N₁(X)` on an `ℝ`-divisor, as a continuous linear map. -/
noncomputable def evalN₁ (D : Divisor ℝ A.X) : A.I.N₁ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : RCartier A.X => ℝ) (S.rc D)).comp
    A.I.N₁.subtypeL

omit S in
/-- `N₁(X)` is finite dimensional. -/
theorem finiteDimensional_N₁ : FiniteDimensional ℝ A.I.N₁ := A.I.finiteDim

/-- The cone of curves, as a set of `N₁(X)`. -/
def coneN₁ (_S : ConeSurface A H) : Set A.I.N₁ := Subtype.val ⁻¹' (A.I.coneOfCurves : Set _)

/-- A class of `NE(X)`, rescaled to `H`-degree `1`. -/
theorem smul_mem_base {z : CurveSpace A.X} (hz : z ∈ A.I.coneOfCurves) (h0 : z ≠ 0) :
    (z (S.rc H.toReal))⁻¹ • z ∈ A.I.coneOfCurves ∧
      ((z (S.rc H.toReal))⁻¹ • z) (S.rc H.toReal) = 1 := by
  have hh := S.apply_H_pos hz h0
  refine ⟨?_, ?_⟩
  · exact A.I.coneOfCurves.smul_mem (inv_nonneg.mpr hh.le) hz
  · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hh.ne']

/-- The base `NE(X) ∩ (H = 1)` is compact, by Kleiman's criterion. -/
theorem isCompact_base' :
    IsCompact (S.coneN₁ ∩ {x | S.evalN₁ H.toReal x = 1}) := by
  have := finiteDimensional_N₁ (A := A)
  refine isCompact_base (S.isClosed_coneOfCurves.preimage continuous_subtype_val)
    (fun t ht a ha => ?_) (S.evalN₁ H.toReal) fun x hx hx0 => ?_
  · exact A.I.coneOfCurves.smul_mem ht ha
  · exact S.apply_H_pos hx fun h => hx0 (Subtype.ext h)

/-- A class of `NE(X)` of `H`-degree `1`, as a point of the base. -/
theorem mem_base_of {z : CurveSpace A.X} (hz : z ∈ A.I.coneOfCurves)
    (h1 : z (S.rc H.toReal) = 1) :
    (⟨z, A.I.mem_N₁_of_mem_coneOfCurves hz⟩ : A.I.N₁) ∈
      S.coneN₁ ∩ {x | S.evalN₁ H.toReal x = 1} :=
  ⟨hz, h1⟩

/-- A divisor `D` positive on each nonzero class of `NE(X)` is at least `δ H` on `NE(X)`, for
some `δ > 0`: its minimum on the compact base is positive. -/
theorem exists_pos_mul_le {D : Divisor ℝ A.X}
    (hD : ∀ z ∈ A.I.coneOfCurves, z ≠ 0 → 0 < z (S.rc D)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ A.I.coneOfCurves, δ * z (S.rc H.toReal) ≤ z (S.rc D) := by
  by_cases hne : (S.coneN₁ ∩ {x | S.evalN₁ H.toReal x = 1}).Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := S.isCompact_base'.exists_isMinOn hne
      (S.evalN₁ D).continuous.continuousOn
    have hx₀0 : x₀.1 ≠ 0 := by
      intro h
      have h1 : x₀.1 (S.rc H.toReal) = 1 := hx₀.2
      rw [h] at h1
      exact zero_ne_one h1
    refine ⟨S.evalN₁ D x₀, hD _ hx₀.1 hx₀0, fun z hz => ?_⟩
    by_cases hz0 : z = 0
    · rw [hz0]
      simp
    obtain ⟨hm, h1⟩ := S.smul_mem_base hz hz0
    have hle := hmin (S.mem_base_of hm h1)
    have hh := S.apply_H_pos hz hz0
    change S.evalN₁ D x₀ ≤ ((z (S.rc H.toReal))⁻¹ • z) (S.rc D) at hle
    rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hh] at hle
    linarith
  · refine ⟨1, one_pos, fun z hz => ?_⟩
    by_cases hz0 : z = 0
    · rw [hz0]
      simp
    obtain ⟨hm, h1⟩ := S.smul_mem_base hz hz0
    exact absurd ⟨_, S.mem_base_of hm h1⟩ hne

/-- Each divisor `D` has `|D| ≤ κ H` on `NE(X)`, for some `κ ≥ 0`: `D` is bounded on the compact
base. -/
theorem exists_abs_le (D : Divisor ℝ A.X) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ z ∈ A.I.coneOfCurves, |z (S.rc D)| ≤ κ * z (S.rc H.toReal) := by
  obtain ⟨κ, hκ⟩ := S.isCompact_base'.exists_bound_of_continuousOn
    (S.evalN₁ D).continuous.continuousOn
  refine ⟨max κ 0, le_max_right _ _, fun z hz => ?_⟩
  by_cases hz0 : z = 0
  · rw [hz0]
    simp
  obtain ⟨hm, h1⟩ := S.smul_mem_base hz hz0
  have hle := hκ _ (S.mem_base_of hm h1)
  have hh := S.apply_H_pos hz hz0
  change ‖((z (S.rc H.toReal))⁻¹ • z) (S.rc D)‖ ≤ κ at hle
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hh,
    ← div_eq_inv_mul, div_le_iff₀ hh] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le)

/-- If `L` is positive on each nonzero class of `NE(X)`, then `L + s K` is nef for some `s > 0`,
for each divisor `K`. -/
theorem exists_isNef_add_smul {L : Divisor ℝ A.X}
    (hL : ∀ z ∈ A.I.coneOfCurves, z ≠ 0 → 0 < z (S.rc L)) (K : Divisor ℝ A.X) :
    ∃ s : ℝ, 0 < s ∧ IsNef A.I (L + s • K) := by
  obtain ⟨δ, hδ, hδL⟩ := S.exists_pos_mul_le hL
  obtain ⟨κ, hκ, hκK⟩ := S.exists_abs_le K
  refine ⟨δ / (κ + 1), by positivity, fun C => ?_⟩
  have h1 := hδL _ (S.curveClass_mem C)
  have h2 := hκK _ (S.curveClass_mem C)
  rw [S.curveClass_rc, S.curveClass_rc] at h1 h2
  rw [A.I.dot_add_smul (S.rCartier _) (S.rCartier _)]
  have hHC := S.dot_pos C
  have h3 : δ / (κ + 1) * |A.I.dot K C| ≤ δ / (κ + 1) * (κ * A.I.dot H.toReal C) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : δ / (κ + 1) * (κ * A.I.dot H.toReal C) ≤ δ * A.I.dot H.toReal C := by
    rw [← mul_assoc, div_mul_eq_mul_div]
    refine mul_le_mul_of_nonneg_right ?_ hHC.le
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h5 := neg_abs_le (A.I.dot K C)
  nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ δ / (κ + 1))]

/-- The decomposition into extremal rays. Let `F` be a closed subcone of `NE(X)`. Each class of
`F` is a finite sum of nonzero classes `v i` of `F` that span extremal rays of `F`: if `a` and `b`
lie in `F` and `a + b` lies on the ray of `v i`, then so do `a` and `b`. This is the
Minkowski-Carathéodory theorem `MinimalModel.exists_sum_isExtremalRayGen` in `N₁(X)`, with the
linear form `H`. -/
theorem exists_sum_extremal {F : Set (CurveSpace A.X)} (hF : IsClosed F)
    (hFNE : F ⊆ A.I.coneOfCurves) (hadd : ∀ a ∈ F, ∀ b ∈ F, a + b ∈ F)
    (hsmul : ∀ t : ℝ, 0 ≤ t → ∀ a ∈ F, t • a ∈ F) {z : CurveSpace A.X} (hz : z ∈ F) :
    ∃ (n : ℕ) (v : Fin n → CurveSpace A.X), (∀ i, v i ∈ F ∧ v i ≠ 0 ∧
      ∀ a ∈ F, ∀ b ∈ F, a + b ∈ ray (v i) → a ∈ ray (v i) ∧ b ∈ ray (v i)) ∧
      ∑ i, v i = z := by
  have := finiteDimensional_N₁ (A := A)
  have hN : ∀ a ∈ F, a ∈ A.I.N₁ := fun a ha => A.I.mem_N₁_of_mem_coneOfCurves (hFNE ha)
  obtain ⟨n, v, hv, hsum⟩ := exists_sum_isExtremalRayGen (C := Subtype.val ⁻¹' F)
    (hF.preimage continuous_subtype_val)
    (fun a ha b hb => by simpa using hadd _ ha _ hb)
    (fun t ht a ha => by simpa using hsmul t ht _ ha) (S.evalN₁ H.toReal)
    (fun x hx hx0 => S.apply_H_pos (hFNE hx) fun h => hx0 (Subtype.ext h))
    (z := ⟨z, hN z hz⟩) hz
  refine ⟨n, fun i => (v i).1, fun i => ⟨(hv i).1, fun h => (hv i).2.1 (Subtype.ext h),
    fun a ha b hb ⟨t, ht, hab⟩ => ?_⟩, ?_⟩
  · obtain ⟨⟨s, hs, hsa⟩, ⟨r, hr, hrb⟩⟩ := (hv i).2.2 ⟨a, hN a ha⟩ ha ⟨b, hN b hb⟩ hb
      ⟨t, ht, Subtype.ext (by simpa using hab)⟩
    exact ⟨⟨s, hs, by simpa using congrArg Subtype.val hsa⟩,
      ⟨r, hr, by simpa using congrArg Subtype.val hrb⟩⟩
  · have := congrArg Subtype.val hsum
    rwa [Submodule.coe_sum] at this

/-- An extremal generator of a face is an extremal generator of `NE(X)`. Let `L` be nef and `v`
a class of `NE(X)` with `L · v = 0` that spans an extremal ray of the face `L^⊥ ∩ NE(X)`. If
`a + b` lies on the ray of `v`, with `a` and `b` in `NE(X)`, then `L · a + L · b = 0` with both
terms nonnegative, so `a` and `b` lie in the face, and so on the ray. -/
theorem isExtremal_of_face {L : Divisor ℝ A.X} (hL : IsNef A.I L) {v : CurveSpace A.X}
    (hv : v (S.rc L) = 0)
    (hext : ∀ a ∈ {x | x ∈ A.I.coneOfCurves ∧ x (S.rc L) = 0},
      ∀ b ∈ {x | x ∈ A.I.coneOfCurves ∧ x (S.rc L) = 0}, a + b ∈ ray v → a ∈ ray v ∧ b ∈ ray v)
    {a b : CurveSpace A.X} (ha : a ∈ A.I.coneOfCurves) (hb : b ∈ A.I.coneOfCurves)
    (hab : a + b ∈ ray v) : a ∈ ray v ∧ b ∈ ray v := by
  obtain ⟨t, -, htab⟩ := id hab
  have h1 := S.apply_nonneg_of_isNef hL ha
  have h2 := S.apply_nonneg_of_isNef hL hb
  have h3 : a (S.rc L) + b (S.rc L) = 0 := by
    have := congrFun htab (S.rc L)
    rw [Pi.add_apply, Pi.smul_apply, hv, smul_zero] at this
    exact this
  exact hext a ⟨ha, by linarith⟩ b ⟨hb, by linarith⟩ hab

end ConeSurface

end Surface

end MinimalModel
