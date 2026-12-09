/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.HodgeIndex
import MinimalModel.Surface.NefCases

/-!
# The Hodge index theorem, from the named hypotheses

This file proves the statement `MinimalModel.HodgeIndexTheorem` of row T3-02 of spec 07.4 from the named hypotheses H1, H2, H3 and H6 (`MinimalModel.Surface.hodgeIndexTheorem`).

Step E1 of milestone S5 (`MinimalModel.Surface.hodge_index`) gives `D² ≤ 0` when `H · D = 0`. The strict inequality follows as in Hartshorne V.1.9. Suppose that `D² = 0` and `D · E ≠ 0` for a prime divisor `E`. Then `G = H² E - (H · E) H` has `H · G = 0` and `D · G = H² (D · E) ≠ 0`. For a suitable integer `x`, the divisor `x D + G` has `H · (x D + G) = 0` and `(x D + G)² = 2 x D · G + G² > 0`, which contradicts `D² ≤ 0` for `x D + G`.
-/

universe u

open AlgebraicGeometry

namespace MinimalModel

namespace Surface

variable {k : Type u} [Field k]

/-- The Hodge index theorem (Hartshorne V.1.9), the statement `MinimalModel.HodgeIndexTheorem` of row T3-02 of spec 07.4, from the named hypotheses H1, H2, H3 and H6. Let `H` be ample and `D` a divisor with `H · D = 0` that meets some curve. Then `D² < 0`. -/
theorem hodgeIndexTheorem [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k)
    (h6 : IntersectionNumberBasics k) : HodgeIndexTheorem k := by
  intro A hA H D hH hHD ⟨C₀, hC₀⟩
  have hS := hA.1
  have hd := hA.2.1
  have hX := A.projective
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hS
  have hsingle : ∀ P : PrimeDivisor A.X, IsCartier (Finsupp.single P (1 : ℤ)) := fun P => hcart _
  have hsymm := (h3 A hA).1
  refine lt_of_le_of_ne (hodge_index h1 h2 h3 h6 A hA hH hHD) fun hDD => ?_
  -- A prime divisor `E` with `D · E ≠ 0`, and the integers `H²`, `H · E` and `D · E`.
  obtain ⟨P, -, -, hP⟩ := exists_inter_single_eq_dot A.I hd C₀
  obtain ⟨E, hE⟩ : ∃ E : Divisor ℤ A.X, Finsupp.single P 1 = E := ⟨_, rfl⟩
  rw [hE] at hP
  have haP := inter_self_pos_of_isRelAmple A.I h6 hX hS hd hcart hsymm hH C₀
  obtain ⟨a, ha⟩ := exists_inter_eq_intCast A.I (hcart H) H
  obtain ⟨b, hb⟩ := exists_inter_eq_intCast A.I (hcart H) E
  obtain ⟨d, hdd⟩ := exists_inter_eq_intCast A.I (hcart D) E
  have ha0 : 0 < a := by
    rw [ha] at haP
    exact_mod_cast haP
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [← hP, hdd, Int.cast_zero] at hC₀
    exact hC₀ rfl
  -- The divisor `G = H² E - (H · E) H` has `H · G = 0` and `D · G = H² (D · E)`.
  obtain ⟨G, hG⟩ : ∃ G : Divisor ℤ A.X, a • E - b • H = G := ⟨_, rfl⟩
  have hGr : G.toReal = (a : ℝ) • E.toReal - (b : ℝ) • H.toReal := by
    rw [← hG, Divisor.toReal_sub, Divisor.toReal_zsmul, Divisor.toReal_zsmul]
  obtain ⟨g, hg⟩ := exists_inter_eq_intCast A.I (hcart G) G
  have hDH : inter A.I D.toReal H.toReal = 0 := by
    rw [inter_comm_of_single A.I hsingle hsymm]
    exact hHD
  have hHG : inter A.I H.toReal G.toReal = 0 := by
    rw [hGr, inter_sub_right, inter_smul_right, inter_smul_right, ha, hb]
    ring
  have hDG : inter A.I D.toReal G.toReal = a * d := by
    rw [hGr, inter_sub_right, inter_smul_right, inter_smul_right, hdd, hDH]
    ring
  -- With `x = H² (D · E) (|G²| + 1)`, the Hodge index theorem for `x D + G` fails.
  obtain ⟨x, hx⟩ : ∃ x : ℤ, a * d * (|g| + 1) = x := ⟨_, rfl⟩
  have hpair := hodge_index_pair h1 h2 h3 h6 A hA hH (F := D) (G := G) x 1
    (by rw [hHD, hHG]; ring)
  rw [hDD, hDG, hg] at hpair
  have hint : 2 * x * (a * d) + g ≤ 0 := by
    have h : ((2 * x * (a * d) + g : ℤ) : ℝ) ≤ 0 := by
      push_cast at hpair ⊢
      linarith
    exact_mod_cast h
  have hc : 1 ≤ (a * d) ^ 2 := by
    have h := Int.one_le_abs (mul_ne_zero ha0.ne' hd0)
    nlinarith [sq_abs (a * d)]
  have h5 : |g| + 1 ≤ (a * d) ^ 2 * (|g| + 1) := le_mul_of_one_le_left (by positivity) hc
  have hring : 2 * x * (a * d) + g = 2 * ((a * d) ^ 2 * (|g| + 1)) + g := by
    rw [← hx]
    ring
  rw [hring] at hint
  linarith [neg_abs_le g, abs_nonneg g]

end Surface

end MinimalModel
