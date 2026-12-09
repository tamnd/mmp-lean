/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.Rationality

/-!
# The cases on the nef threshold

Let `X` be a smooth projective surface over an algebraically closed field `k`, with canonical divisor `K`, and let `H` be an ample divisor. Suppose that `K` is not nef. By the rationality lemma the nef threshold is `t = u / v`, so `L = v H + u K` is a nef integral divisor. This file splits the proof of the minimal model program for surfaces into three cases (`MinimalModel.Surface.nefThreshold_cases`), as in Kollár and Mori, Theorem 1.28.

* If `L² > 0`, then `L · C = 0` for some curve `C`. The Hodge index theorem gives `C² < 0`, and `K · C < 0` since `H · C > 0`. By adjunction (H3) `C² + K · C ≥ -2`, so `C² = K · C = -1`: `C` is a `(-1)`-curve, which Castelnuovo's theorem contracts.
* If `L² = 0` and `H · L > 0`, then `K · L < 0`. This is the case of a conic bundle.
* If `L² = 0` and `H · L = 0`, then `L · C = 0` for each curve `C`, by the Hodge index theorem. This is the case of Picard number one.

This is step E3 of milestone S5.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

namespace MinimalModel

namespace Surface

variable {k : Type u} [Field k]

/-- On a surface each curve `C` is the curve of a prime divisor `P`, and `D · P = D · C` for each `ℝ`-divisor `D`. -/
theorem exists_inter_single_eq_dot {X : NormalVariety k} (I : IntersectionData X)
    (hd : X.dim = 2) (C : Curve X) :
    ∃ P : PrimeDivisor X, ∃ h : height P.1 = 1, (⟨P.1, h⟩ : Curve X) = C ∧
      ∀ D : Divisor ℝ X,
        inter I D (Divisor.toReal (Finsupp.single P 1 : Divisor ℤ X)) = I.dot D C := by
  refine ⟨(X.primeDivisorEquivCurve hd).symm C, C.2, rfl, fun D => ?_⟩
  rw [Divisor.toReal_single, Int.cast_one]
  exact inter_single_one_right I D (P := (X.primeDivisorEquivCurve hd).symm C) C.2

/-- The Hodge index theorem for a combination `x F + y G` of two divisors: if `H · (x F + y G) = 0` for an ample divisor `H`, then `x² F² + 2 x y F · G + y² G² ≤ 0`. From the named hypotheses H1, H2, H3 and H6. -/
theorem hodge_index_pair [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k) (h6 : IntersectionNumberBasics k)
    (A : PairModel k) (hA : A.IsSmoothSurface) {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str)
    {F G : Divisor ℤ A.X} (x y : ℤ)
    (h : (x : ℝ) * inter A.I H.toReal F.toReal + y * inter A.I H.toReal G.toReal = 0) :
    (x : ℝ) ^ 2 * inter A.I F.toReal F.toReal + 2 * x * y * inter A.I F.toReal G.toReal +
      (y : ℝ) ^ 2 * inter A.I G.toReal G.toReal ≤ 0 := by
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hA.2.1).1 hA.1
  have hsingle : ∀ P : PrimeDivisor A.X, IsCartier (Finsupp.single P (1 : ℤ)) := fun P => hcart _
  have hR := isRCartier_of_forall_isCartier_single hsingle
  have hDr : (x • F + y • G).toReal = (x : ℝ) • F.toReal + (y : ℝ) • G.toReal := by
    rw [Divisor.toReal_add, Divisor.toReal_zsmul, Divisor.toReal_zsmul]
  have hHD : inter A.I H.toReal (x • F + y • G).toReal = 0 := by
    rw [hDr, inter_add_right, inter_smul_right, inter_smul_right]
    exact h
  have hle := hodge_index h1 h2 h3 h6 A hA hH hHD
  rw [hDr, inter_smul_add_smul A.I hR (inter_comm_of_single A.I hsingle (h3 A hA).1 _ _)] at hle
  linarith

/-- The cases on the nef threshold (Kollár and Mori, Theorem 1.28). Let `H` be an ample divisor on a smooth projective surface whose canonical divisor `K` is not nef, and let `L = v H + u K` where `u / v` is the nef threshold. Then one of the following holds.

1. There is a `(-1)`-curve `E`: `E² = -1` and `(K + Δ) · E = -1`, the hypotheses of Castelnuovo's theorem. This is the case `L² > 0`.
2. `L` is nef with `L² = 0`, `H · L > 0` and `K · L < 0`, with `u, v > 0`. This is the case of a conic bundle.
3. `L · C = 0` for each curve `C`, with `u, v > 0`. This is the case of Picard number one.

From the named hypotheses H1, H2, H3 and H6. -/
theorem nefThreshold_cases [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k) (h6 : IntersectionNumberBasics k)
    (A : PairModel k) (hA : A.IsSmoothSurface) {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str)
    (hKn : ¬ IsNef A.I A.P.K.K.toReal) :
    (∃ (E : PrimeDivisor A.X) (hE : height E.1 = 1),
      A.I.dot (Divisor.toReal (Finsupp.single E 1)) ⟨E.1, hE⟩ = -1 ∧
        A.I.dot A.P.KΔ ⟨E.1, hE⟩ = -1) ∨
    (∃ u v : ℕ, 0 < u ∧ 0 < v ∧ IsNef A.I ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal ∧
      inter A.I ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal
        ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal = 0 ∧
      0 < inter A.I H.toReal ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal ∧
      inter A.I A.P.K.K.toReal ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal < 0) ∨
    (∃ u v : ℕ, 0 < u ∧ 0 < v ∧
      ∀ C : Curve A.X, A.I.dot ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal C = 0) := by
  have hS := hA.1
  have hd := hA.2.1
  have hX := A.projective
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hS
  have hsingle : ∀ P : PrimeDivisor A.X, IsCartier (Finsupp.single P (1 : ℤ)) := fun P => hcart _
  have hsymm := (h3 A hA).1
  have hR := isRCartier_of_forall_isCartier_single hsingle
  have hcomm : ∀ D E : Divisor ℝ A.X, inter A.I D E = inter A.I E D :=
    inter_comm_of_single A.I hsingle hsymm
  have hHn : IsNef A.I H.toReal := fun C => (hH.dot_pos h6 hX hS hd hcart A.I C).le
  have hKΔ : A.P.KΔ = A.P.K.K.toReal := by rw [Pair.KΔ, hA.2.2, add_zero]
  obtain ⟨u, v, hv, htuv⟩ := nefThreshold_eq_div h1 h2 h3 h6 A hA hH hKn
  have hLn := isNef_nefThreshold A.I (hR _) (hR _) hHn hKn
  have ht0 := nefThreshold_nonneg A.I (hR _) (hR _) hHn hKn
  have hfn := inter_self_nefThreshold_nonneg h1 h2 h3 h6 A hA hH hKn
  have hez := fun hf => exists_dot_eq_zero_of_inter_self_pos h1 h2 h3 h6 A hA hH hKn hf
  have hab0 := inter_nonneg_of_isRelAmple A.I h6 hX hS hd hcart hsymm hH hLn
  rw [inter_add_left A.I (hR _) (hR _), inter_smul_left A.I _ (hR _),
    hcomm A.P.K.K.toReal H.toReal] at hab0
  obtain ⟨C₀, -⟩ : ∃ C, A.I.dot A.P.K.K.toReal C < 0 := by
    simpa only [IsNef, not_forall, not_le] using hKn
  have haP := inter_self_pos_of_isRelAmple A.I h6 hX hS hd hcart hsymm hH C₀
  obtain ⟨t, ht⟩ : ∃ t, nefThreshold A.I H.toReal A.P.K.K.toReal = t := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, inter A.I H.toReal H.toReal = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, inter A.I H.toReal A.P.K.K.toReal = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, inter A.I A.P.K.K.toReal A.P.K.K.toReal = c := ⟨_, rfl⟩
  rw [ht] at hLn ht0 hab0 htuv
  rw [ha, hb] at hab0
  rw [ha] at haP
  simp only [ht, ha, hb, hc] at hfn hez
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hu : (u : ℝ) = v * t := by rw [htuv, mul_div_assoc', mul_div_cancel_left₀ _ hv'.ne']
  -- The divisor `L = v H + u K` and its intersection numbers.
  obtain ⟨L, hL⟩ : ∃ L : Divisor ℤ A.X, (v : ℤ) • H + (u : ℤ) • A.P.K.K = L := ⟨_, rfl⟩
  have hLr : L.toReal = (v : ℝ) • H.toReal + (u : ℝ) • A.P.K.K.toReal := by
    rw [← hL, Divisor.toReal_add, Divisor.toReal_zsmul, Divisor.toReal_zsmul, Int.cast_natCast,
      Int.cast_natCast]
  have hLL : inter A.I L.toReal L.toReal = v ^ 2 * (a + 2 * t * b + t ^ 2 * c) := by
    rw [hLr, inter_smul_add_smul A.I hR (hcomm _ _), ha, hb, hc, hu]
    ring
  have hHL : inter A.I H.toReal L.toReal = v * (a + t * b) := by
    rw [hLr, inter_add_right, inter_smul_right, inter_smul_right, ha, hb, hu]
    ring
  have hKL : inter A.I A.P.K.K.toReal L.toReal = v * (b + t * c) := by
    rw [hLr, inter_add_right, inter_smul_right, inter_smul_right,
      hcomm A.P.K.K.toReal H.toReal, hb, hc, hu]
    ring
  have hdotL : ∀ C, A.I.dot L.toReal C = v * A.I.dot (H.toReal + t • A.P.K.K.toReal) C := by
    intro C
    rw [hLr, A.I.dot_add _ _ (hR _) (hR _), A.I.dot_smul _ _ (hR _), A.I.dot_smul _ _ (hR _),
      A.I.dot_add_smul (hR _) (hR _), hu]
    ring
  have hLnef : IsNef A.I L.toReal := fun C => by
    rw [hdotL]
    exact mul_nonneg hv'.le (hLn C)
  rcases hfn.eq_or_lt with hf0 | hfpos
  swap
  · -- Case 1: `L² > 0` gives a `(-1)`-curve.
    left
    obtain ⟨C, hC⟩ := hez hfpos
    rw [A.I.dot_add_smul (hR _) (hR _)] at hC
    have hHC := hH.dot_pos h6 hX hS hd hcart A.I C
    have hKC : A.I.dot A.P.K.K.toReal C < 0 := by
      by_contra hle
      have := mul_nonneg ht0 (not_lt.mp hle)
      linarith
    obtain ⟨P, hP, hPC, hPd⟩ := exists_inter_single_eq_dot A.I hd C
    obtain ⟨zS, hzS⟩ := A.I.exists_dot_eq_intCast (hcart (Finsupp.single P 1)) C
    obtain ⟨zK, hzK⟩ := A.I.exists_dot_eq_intCast (hcart A.P.K.K) C
    obtain ⟨zH, hzH⟩ := exists_inter_eq_intCast A.I (hcart H) L
    obtain ⟨zHS, hzHS⟩ := exists_inter_eq_intCast A.I (hcart H) (Finsupp.single P 1)
    have hzHS' : (zHS : ℝ) = A.I.dot H.toReal C := by rw [← hzHS, hPd]
    -- The Hodge index theorem for `(H · L) C - (H · C) L` gives `C² < 0`.
    have hle := hodge_index_pair h1 h2 h3 h6 A hA hH (F := Finsupp.single P 1) (G := L) zH (-zHS)
      (by push_cast; rw [← hzH, ← hzHS]; ring)
    have hSS : inter A.I (Divisor.toReal (Finsupp.single P 1 : Divisor ℤ A.X))
        (Divisor.toReal (Finsupp.single P 1 : Divisor ℤ A.X)) = zS := by
      rw [hPd, hzS]
    have hSL : inter A.I (Divisor.toReal (Finsupp.single P 1 : Divisor ℤ A.X)) L.toReal = 0 := by
      rw [hcomm, hPd, hdotL, A.I.dot_add_smul (hR _) (hR _), hC, mul_zero]
    rw [hSS, hSL, hLL] at hle
    push_cast at hle
    have hpos := mul_pos (pow_pos (hzHS' ▸ hHC : (0 : ℝ) < zHS) 2)
      (mul_pos (pow_pos hv' 2) hfpos)
    have hzS0 : (zS : ℝ) < 0 := by
      by_contra hge
      have := mul_nonneg (sq_nonneg (zH : ℝ)) (not_lt.mp hge)
      linarith
    have hzS1 : zS < 0 := by exact_mod_cast hzS0
    have hzK1 : zK < 0 := by
      rw [hzK] at hKC
      exact_mod_cast hKC
    -- Adjunction gives `C² + K · C ≥ -2`.
    obtain ⟨hadj, -⟩ := (h3 A hA).2 P hP
    rw [hPC, hKΔ, hzS, hzK] at hadj
    have hadj' : -2 ≤ zS + zK := by exact_mod_cast hadj
    refine ⟨P, hP, ?_, ?_⟩
    · rw [hPC, hzS]
      exact_mod_cast (show zS = -1 by omega)
    · rw [hPC, hKΔ, hzK]
      exact_mod_cast (show zK = -1 by omega)
  · have htpos : 0 < t := by
      refine lt_of_le_of_ne ht0 fun h0 => ?_
      rw [← h0] at hf0
      linarith
    have hu0 : 0 < u := by
      have : (0 : ℝ) < u := by
        rw [hu]
        exact mul_pos hv' htpos
      exact_mod_cast this
    rcases hab0.eq_or_lt with hab | hab
    · -- Case 3: `L² = 0` and `H · L = 0`, so `L · C = 0` for each curve `C`.
      right
      right
      refine ⟨u, v, hu0, hv, ?_⟩
      rw [hL]
      intro C
      have hLC := hLnef C
      obtain ⟨P, hP, hPC, hPd⟩ := exists_inter_single_eq_dot A.I hd C
      obtain ⟨za, hza⟩ := exists_inter_eq_intCast A.I (hcart H) H
      obtain ⟨zHS, hzHS⟩ := exists_inter_eq_intCast A.I (hcart H) (Finsupp.single P 1)
      rw [ha] at hza
      obtain ⟨G, hG⟩ : ∃ G : Divisor ℤ A.X, za • Finsupp.single P 1 + (-zHS) • H = G :=
        ⟨_, rfl⟩
      have hGr : G.toReal = (za : ℝ) • (Divisor.toReal (Finsupp.single P 1 : Divisor ℤ A.X)) +
          (-(zHS : ℝ)) • H.toReal := by
        rw [← hG, Divisor.toReal_add, Divisor.toReal_zsmul, Divisor.toReal_zsmul, Int.cast_neg]
      have hHG : inter A.I H.toReal G.toReal = 0 := by
        rw [hGr, inter_add_right, inter_smul_right, inter_smul_right, hzHS, ha, hza]
        ring
      have hLG : inter A.I L.toReal G.toReal = za * A.I.dot L.toReal C := by
        rw [hGr, inter_add_right, inter_smul_right, inter_smul_right, hPd,
          hcomm L.toReal H.toReal, hHL, ← hab]
        ring
      obtain ⟨g, hg⟩ : ∃ g, inter A.I G.toReal G.toReal = g := ⟨_, rfl⟩
      -- The Hodge index theorem for `n L + G` gives `2 n (H · H) (L · C) + G² ≤ 0`.
      have key : ∀ n : ℕ, 2 * n * (za * A.I.dot L.toReal C) + g ≤ 0 := by
        intro n
        have hle := hodge_index_pair h1 h2 h3 h6 A hA hH (F := L) (G := G) (n : ℤ) 1
          (by rw [hHL, ← hab, hHG]; ring)
        rw [hLL, ← hf0, hLG, hg] at hle
        push_cast at hle
        linarith
      by_contra hne
      have hpos : 0 < A.I.dot L.toReal C := lt_of_le_of_ne hLC (Ne.symm hne)
      have hza0 : (0 : ℝ) < za := by
        rw [← hza]
        exact haP
      have hpos2 : 0 < 2 * (za * A.I.dot L.toReal C) := mul_pos two_pos (mul_pos hza0 hpos)
      obtain ⟨n, hn⟩ := exists_nat_gt (|g| / (2 * (za * A.I.dot L.toReal C)))
      rw [div_lt_iff₀ hpos2] at hn
      have := key n
      linarith [neg_abs_le g]
    · -- Case 2: `L² = 0` and `H · L > 0`, the case of a conic bundle.
      right
      left
      refine ⟨u, v, hu0, hv, ?_⟩
      rw [hL]
      refine ⟨hLnef, ?_, ?_, ?_⟩
      · rw [hLL, ← hf0, mul_zero]
      · rw [hHL]
        exact mul_pos hv' hab
      · rw [hKL]
        have hbc : b + t * c < 0 := by
          by_contra hle
          have := mul_nonneg ht0 (not_lt.mp hle)
          linarith
        exact mul_neg_of_pos_of_neg hv' hbc

end Surface

end MinimalModel
