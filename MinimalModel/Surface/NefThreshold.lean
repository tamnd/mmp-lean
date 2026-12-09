/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.HodgeIndex

/-!
# The nef threshold on a surface

Let `X` be a smooth projective surface over an algebraically closed field `k`, let `H` be an ample divisor, and let `D` be a divisor that is not nef. The nef threshold `t` is the largest `t ≥ 0` such that `L = H + t D` is nef. This file proves the facts about `t` and `L` that the rationality lemma (`MinimalModel.Surface.nefThreshold_eq_div`) and the cases on the nef threshold use.

* The set of `t ≥ 0` with `H + t D` nef is the closed interval `[0, t]` (`MinimalModel.isNef_nefThreshold`, `MinimalModel.isNef_of_le_nefThreshold`).
* A large multiple of a divisor `M` with `H · M > 0` and `M² > 0` has a section, by Riemann-Roch (`MinimalModel.Surface.exists_h0_nsmul_pos`). So a nef divisor has `M² ≥ 0` (`MinimalModel.Surface.inter_self_nonneg_of_isNef`), and `L² ≥ 0` (`MinimalModel.Surface.inter_self_nefThreshold_nonneg`).
* Suppose that `L` meets each curve positively. Then no effective divisor is numerically `q H + p D` with `q > 0` and `t q < p` (`MinimalModel.false_of_forall_dot_pos`). Only the finitely many curves in its support could meet `H + s D` negatively for `s` slightly above `t`, and `L` is positive on them.
* If `L² > 0`, then `L` meets some curve with intersection number `0` (`MinimalModel.Surface.exists_dot_eq_zero_of_inter_self_pos`). Otherwise a multiple of `H + s D` has a section for a rational `s` slightly above `t`, which contradicts the previous step.

This is the first part of step E2 of milestone S5.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

namespace IntersectionData

variable (I : IntersectionData X)

/-- The intersection number of `H + s K` with a curve, for `ℝ`-Cartier divisors `H` and `K`. -/
theorem dot_add_smul {H K : Divisor ℝ X} (hH : IsRCartier H) (hK : IsRCartier K) (s : ℝ)
    (C : Curve X) : I.dot (H + s • K) C = I.dot H C + s * I.dot K C := by
  rw [I.dot_add _ _ hH (IsRCartier.smul s hK), I.dot_smul _ _ hK]

/-- The intersection number of a Cartier divisor with a curve is an integer. -/
theorem exists_dot_eq_intCast {D : Divisor ℤ X} (hD : IsCartier D) (C : Curve X) :
    ∃ d : ℤ, I.dot D.toReal C = d := by
  obtain ⟨d, -, h⟩ := I.dot_cartier D hD C
  exact ⟨d, h⟩

end IntersectionData

/-! ## The nef threshold -/

section Threshold

variable (I : IntersectionData X) {H K : Divisor ℝ X}

/-- The set of `t ≥ 0` such that `H + t K` is nef is bounded above when `K` is not nef. -/
theorem bddAbove_nefThreshold (hH : IsRCartier H) (hK : IsRCartier K) (hKn : ¬ IsNef I K) :
    BddAbove {t : ℝ | 0 ≤ t ∧ IsNef I (H + t • K)} := by
  simp only [IsNef, not_forall, not_le] at hKn
  obtain ⟨C, hC⟩ := hKn
  refine ⟨I.dot H C / -I.dot K C, fun t ht => ?_⟩
  have h := (show 0 ≤ t ∧ IsNef I (H + t • K) from ht).2 C
  rw [I.dot_add_smul hH hK] at h
  rw [le_div_iff₀ (neg_pos.mpr hC)]
  linarith

/-- Let `H` be nef and `K · C < 0`. Then the nef threshold of `H` and `K` is at most `H · C / (-K · C)`. -/
theorem nefThreshold_le_of_dot_neg (hH : IsRCartier H) (hK : IsRCartier K) (hHn : IsNef I H)
    {C : Curve X} (hC : I.dot K C < 0) : nefThreshold I H K ≤ I.dot H C / -I.dot K C := by
  unfold nefThreshold
  refine csSup_le ⟨0, ?_⟩ fun t ht => ?_
  · rw [Set.mem_ofPred_eq, zero_smul, add_zero]
    exact ⟨le_rfl, hHn⟩
  · have h := (show 0 ≤ t ∧ IsNef I (H + t • K) from ht).2 C
    rw [I.dot_add_smul hH hK] at h
    rw [le_div_iff₀ (neg_pos.mpr hC)]
    linarith

/-- Each `s ≥ 0` such that `H + s K` is nef is at most the nef threshold, when `K` is not nef. -/
theorem le_nefThreshold (hH : IsRCartier H) (hK : IsRCartier K) (hKn : ¬ IsNef I K) {s : ℝ}
    (hs : 0 ≤ s) (hn : IsNef I (H + s • K)) : s ≤ nefThreshold I H K :=
  le_csSup (bddAbove_nefThreshold I hH hK hKn) (by rw [Set.mem_ofPred_eq]; exact ⟨hs, hn⟩)

/-- The nef threshold is nonnegative when `H` is nef and `K` is not nef. -/
theorem nefThreshold_nonneg (hH : IsRCartier H) (hK : IsRCartier K) (hHn : IsNef I H)
    (hKn : ¬ IsNef I K) : 0 ≤ nefThreshold I H K :=
  le_nefThreshold I hH hK hKn le_rfl (by rwa [zero_smul, add_zero])

/-- `H + t K` is nef at the nef threshold `t`, when `H` is nef and `K` is not nef. -/
theorem isNef_nefThreshold (hH : IsRCartier H) (hK : IsRCartier K) (hHn : IsNef I H)
    (hKn : ¬ IsNef I K) : IsNef I (H + nefThreshold I H K • K) := by
  intro C
  rw [I.dot_add_smul hH hK]
  rcases le_or_gt 0 (I.dot K C) with h | h
  · exact add_nonneg (hHn C) (mul_nonneg (nefThreshold_nonneg I hH hK hHn hKn) h)
  · have hle := nefThreshold_le_of_dot_neg I hH hK hHn h
    rw [le_div_iff₀ (neg_pos.mpr h)] at hle
    linarith

/-- `H + s K` is nef for `0 ≤ s ≤ t`, where `t` is the nef threshold, when `H` is nef and `K` is not nef. -/
theorem isNef_of_le_nefThreshold (hH : IsRCartier H) (hK : IsRCartier K) (hHn : IsNef I H)
    (hKn : ¬ IsNef I K) {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ nefThreshold I H K) :
    IsNef I (H + s • K) := by
  intro C
  have ht := isNef_nefThreshold I hH hK hHn hKn C
  rw [I.dot_add_smul hH hK] at ht ⊢
  rcases le_or_gt 0 (I.dot K C) with h | h
  · exact add_nonneg (hHn C) (mul_nonneg hs h)
  · have := mul_le_mul_of_nonpos_right hst h.le
    linarith

/-- `H + s K` is not nef for `s` above the nef threshold, when `K` is not nef. -/
theorem not_isNef_of_nefThreshold_lt (hH : IsRCartier H) (hK : IsRCartier K) (hHn : IsNef I H)
    (hKn : ¬ IsNef I K) {s : ℝ} (hs : nefThreshold I H K < s) : ¬ IsNef I (H + s • K) :=
  fun hn => absurd (le_nefThreshold I hH hK hKn
    ((nefThreshold_nonneg I hH hK hHn hKn).trans hs.le) hn) (not_le.mpr hs)

end Threshold

/-! ## Effective divisors above the nef threshold -/

/-- Let `H` be nef and `K` not nef on a smooth projective surface where each divisor is Cartier, and let `t` be their nef threshold. Suppose that `L = H + t K` meets each curve positively. Then no effective divisor `E` has `E · C = q H · C + p K · C` for each curve `C`, with `q > 0` and `t q < p`. With H6. Only the finitely many curves in the support of `E` could meet `H + s K` negatively for `s` slightly above `t`, and `L` is positive on them. So `H + s K` would be nef for some `s > t`. -/
theorem false_of_forall_dot_pos [IsAlgClosed k] (h6 : IntersectionNumberBasics k)
    (hX : IsProjective X) (hS : X.IsSmooth) (hd : X.dim = 2)
    (hcart : ∀ D : Divisor ℤ X, IsCartier D) (I : IntersectionData X) {H K : Divisor ℝ X}
    (hH : IsRCartier H) (hK : IsRCartier K) (hHn : IsNef I H) (hKn : ¬ IsNef I K)
    (hpos : ∀ C, 0 < I.dot (H + nefThreshold I H K • K) C) {E : Divisor ℤ X} (hE : 0 ≤ E)
    {q p : ℝ} (hq : 0 < q) (hqp : nefThreshold I H K * q < p)
    (hEC : ∀ C, I.dot E.toReal C = q * I.dot H C + p * I.dot K C) : False := by
  obtain ⟨t, ht⟩ : ∃ t, nefThreshold I H K = t := ⟨_, rfl⟩
  rw [ht] at hpos hqp
  let e := X.primeDivisorEquivCurve hd
  have hg : ∀ P, 0 ≤ |I.dot K (e P)| / I.dot (H + t • K) (e P) := fun P =>
    div_nonneg (abs_nonneg _) (hpos _).le
  obtain ⟨B, hB⟩ : ∃ B, ∑ P ∈ E.support, |I.dot K (e P)| / I.dot (H + t • K) (e P) = B :=
    ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ Finset.sum_nonneg fun P _ => hg P
  obtain ⟨ε, hε⟩ : ∃ ε, min ((p - t * q) / q) (1 / (B + 1)) = ε := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ lt_min (div_pos (by linarith) hq) (div_pos one_pos (by linarith))
  have hε1 : ε * (B + 1) ≤ 1 := by
    have h := min_le_right ((p - t * q) / q) (1 / (B + 1))
    rw [hε, le_div_iff₀ (by linarith)] at h
    exact h
  have hε2 : (t + ε) * q ≤ p := by
    have h := min_le_left ((p - t * q) / q) (1 / (B + 1))
    rw [hε, le_div_iff₀ hq] at h
    linarith
  refine not_isNef_of_nefThreshold_lt I hH hK hHn hKn (s := t + ε)
    (by rw [ht]; exact lt_add_of_pos_right t hε0) fun C => ?_
  obtain ⟨P, rfl⟩ := e.surjective C
  rw [I.dot_add_smul hH hK]
  have hLC := hpos (e P)
  rw [I.dot_add_smul hH hK] at hLC
  by_cases hmem : P ∈ E.support
  · -- On the curves in the support, `|K · C| ≤ B L · C`.
    have h1 : |I.dot K (e P)| / I.dot (H + t • K) (e P) ≤ B :=
      hB ▸ Finset.single_le_sum (fun Q _ => hg Q) hmem
    rw [div_le_iff₀ (hpos _), I.dot_add_smul hH hK] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hε0.le
    have h3 : ε * B * (I.dot H (e P) + t * I.dot K (e P)) ≤ I.dot H (e P) + t * I.dot K (e P) :=
      mul_le_of_le_one_left hLC.le (by linarith)
    have h4 := mul_le_mul_of_nonneg_left (neg_abs_le (I.dot K (e P))) hε0.le
    linarith
  · -- Off the support, `0 ≤ E · C = q H · C + p K · C`.
    have hEP : E P = 0 := Finsupp.notMem_support_iff.mp hmem
    have hCnot : (e P).1 ∉ E.supp := by
      rintro ⟨Q, hQ, hQC⟩
      have hQP : Q = P := Subtype.ext ((PrimeDivisor.eq_curve_of_specializes hd Q hQC).trans
        (X.primeDivisorEquivCurve_apply_coe hd P))
      subst hQP
      exact hQ hEP
    have hEn := I.dot_nonneg_of_nonneg h6 hX hS hd (hcart E) hE hCnot
    rw [hEC] at hEn
    rcases le_or_gt 0 (I.dot K (e P)) with h | h
    · have := mul_nonneg hε0.le h
      linarith
    · have h7 := mul_le_mul_of_nonpos_right hε2 h.le
      by_contra hneg
      have h8 := mul_neg_of_pos_of_neg hq (not_le.mp hneg)
      linarith

/-! ## Rational numbers between two reals -/

/-- Between a real number `x ≥ 0` and a larger real number lies a fraction `u / v` of natural numbers with `v > 0`. -/
theorem exists_nat_div_btwn {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ u v : ℕ, 0 < v ∧ x < (u : ℝ) / v ∧ (u : ℝ) / v < y := by
  obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
  have hq : 0 < q := by exact_mod_cast hx.trans_lt hxq
  have hnum : (0 : ℤ) ≤ q.num := (Rat.num_pos.mpr hq).le
  have hcast : ((q.num.toNat : ℕ) : ℝ) / (q.den : ℝ) = (q : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast Int.toNat_of_nonneg hnum
  refine ⟨q.num.toNat, q.den, q.pos, ?_, ?_⟩
  · rw [hcast]
    exact hxq
  · rw [hcast]
    exact hqy

/-- Let `d < 0`, `β ≥ 0` and `a > 0`. There are natural numbers `u, v > 0` with `u d + v β < 0` and `u² d + 2 u v β + v² a > 0`. -/
theorem exists_nat_pair_of_neg {d β a : ℝ} (hd : d < 0) (hβ : 0 ≤ β) (ha : 0 < a) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u * d + v * β < 0 ∧ 0 < u ^ 2 * d + 2 * u * v * β + v ^ 2 * a := by
  rcases hβ.eq_or_lt with h0 | hb
  · obtain ⟨v, hv1, hv⟩ := exists_nat_quadratic_pos ha 0 d 1
    refine ⟨1, v, one_pos, hv1, ?_, ?_⟩
    · rw [← h0]
      simpa using hd
    · rw [← h0]
      push_cast
      linarith
  · have hd' : 0 < -d := neg_pos.mpr hd
    obtain ⟨u, hu⟩ := exists_nat_gt (2 * β / -d)
    have hu' : 2 * β < u * -d := by rwa [div_lt_iff₀ hd'] at hu
    have hu0 : (0 : ℝ) < u := by
      rcases (Nat.cast_nonneg u : (0 : ℝ) ≤ u).eq_or_lt with h | h
      · rw [← h] at hu'
        linarith
      · exact h
    obtain ⟨y, hy⟩ : ∃ y : ℝ, u * -d / (2 * β) = y := ⟨_, rfl⟩
    have hyβ : 2 * β * y = u * -d := by
      rw [← hy, mul_div_assoc', mul_div_cancel_left₀ _ (mul_pos two_pos hb).ne']
    have hy1 : 1 < y := by
      rw [← hy, lt_div_iff₀ (mul_pos two_pos hb)]
      linarith
    have hv1 : y < ((⌊y⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one y
    have hv2 : ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ y + 1 := by
      push_cast
      linarith [Nat.floor_le (by linarith : 0 ≤ y)]
    refine ⟨u, ⌊y⌋₊ + 1, by exact_mod_cast hu0, Nat.succ_pos _, ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right hv2 hb.le
      have h2 := mul_lt_mul_of_pos_right hy1 hb
      linarith
    · have h1 := mul_lt_mul_of_pos_right hv1 (mul_pos (mul_pos two_pos hu0) hb)
      have h2 : (u : ℝ) * (2 * β * y) = u * (u * -d) := by rw [hyβ]
      have h3 : (0 : ℝ) ≤ ((⌊y⌋₊ + 1 : ℕ) : ℝ) ^ 2 * a := mul_nonneg (by positivity) ha.le
      linarith

namespace Surface

variable (I : IntersectionData X)

/-! ## Intersection numbers of integral divisors -/

/-- The intersection number of `x F + y G` and `x' F + y' G`, when each `ℝ`-divisor is `ℝ`-Cartier and `G · F = F · G`. -/
theorem inter_smul_add_smul (hR : ∀ D : Divisor ℝ X, IsRCartier D) {F G : Divisor ℝ X}
    (hFG : inter I G F = inter I F G) (x y x' y' : ℝ) :
    inter I (x • F + y • G) (x' • F + y' • G) =
      x * x' * inter I F F + (x * y' + y * x') * inter I F G + y * y' * inter I G G := by
  rw [inter_add_left I (hR _) (hR _), inter_smul_left I _ (hR _), inter_smul_left I _ (hR _)]
  simp only [inter_add_right, inter_smul_right, hFG]
  ring

/-- The intersection number of a Cartier divisor with an integral divisor is an integer. -/
theorem exists_inter_eq_intCast {D : Divisor ℤ X} (hD : IsCartier D) (E : Divisor ℤ X) :
    ∃ z : ℤ, inter I D.toReal E.toReal = z := by
  induction E using Finsupp.induction_linear with
  | zero => exact ⟨0, by rw [Divisor.toReal_zero, inter_zero_right, Int.cast_zero]⟩
  | add E E' hE hE' =>
    obtain ⟨z, hz⟩ := hE
    obtain ⟨z', hz'⟩ := hE'
    exact ⟨z + z', by rw [Divisor.toReal_add, inter_add_right, hz, hz', Int.cast_add]⟩
  | single P n =>
    rw [Divisor.toReal_single, inter_single_right]
    by_cases h : height P.1 = 1
    · obtain ⟨d, hd⟩ := I.exists_dot_eq_intCast hD ⟨P.1, h⟩
      exact ⟨n * d, by rw [dite_eq_left h, hd, Int.cast_mul]⟩
    · exact ⟨0, by rw [dite_eq_right h, mul_zero, Int.cast_zero]⟩

/-- A divisor `D` with `h⁰(D) > 0` is linearly equivalent to an effective divisor. -/
theorem exists_nonneg_isPrincipal_sub_of_h0_pos {D : Divisor ℤ X} (h : 0 < h0 D) :
    ∃ E : Divisor ℤ X, 0 ≤ E ∧ IsPrincipal (E - D) := by
  obtain ⟨φ, hφ, hE⟩ := exists_nonneg_add_divisorOf_of_h0_pos h
  refine ⟨D + divisorOf φ, hE, ?_⟩
  rw [add_sub_cancel_left]
  exact isPrincipal_divisorOf hφ

/-- With H6, a nef `ℝ`-divisor `L` meets an ample divisor `H` nonnegatively, on a smooth projective surface where each divisor is Cartier and the intersection number is symmetric on prime divisors. A multiple of `H` is linearly equivalent to an effective divisor. -/
theorem inter_nonneg_of_isRelAmple
    [IsAlgClosed k] (h6 : IntersectionNumberBasics k) (hX : IsProjective X) (hS : X.IsSmooth)
    (hd : X.dim = 2) (hcart : ∀ D : Divisor ℤ X, IsCartier D)
    (hsymm : ∀ P Q : PrimeDivisor X,
      inter I (Divisor.toReal (Finsupp.single P 1)) (Divisor.toReal (Finsupp.single Q 1)) =
        inter I (Divisor.toReal (Finsupp.single Q 1)) (Divisor.toReal (Finsupp.single P 1)))
    {H : Divisor ℤ X} (hA : IsRelAmple H X.str) {L : Divisor ℝ X} (hL : IsNef I L) :
    0 ≤ inter I L H.toReal := by
  obtain ⟨x⟩ : Nonempty X.toScheme := inferInstance
  obtain ⟨m, hm, φ, E, hdiv, hE0, -⟩ := (hA.2 ⊤ (isAffineOpen_top _)).2 x trivial
  have hEle : 0 ≤ E := Finsupp.le_def.mpr fun P => hE0 P trivial
  have hprin : IsPrincipal (E - (m : ℤ) • H) := ⟨φ, hdiv.1, fun P _ => hdiv.2 P trivial⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := inter_nonneg_of_isNef I hL (Divisor.toReal_nonneg hEle)
  rw [inter_eq_of_isPrincipal_sub I h6 hX hS hd (fun P => hcart _) hsymm _ hprin,
    Divisor.toReal_zsmul, inter_smul_right, Int.cast_natCast] at h1
  by_contra hneg
  have := mul_neg_of_pos_of_neg hm' (not_le.mp hneg)
  linarith

/-! ## Sections from Riemann-Roch -/

/-- Let `H` be ample and `M` a divisor with `H · M > 0` and `M² > 0` on a smooth projective surface. Then some multiple `n M` with `n > 0` has a section. For a large `n`, `H · (K - n M) < 0`, so `h⁰(K - n M) = 0`, and Riemann-Roch (part 1 of H2) gives `h⁰(n M) ≥ χ + ½ n M · (n M - K) > 0`. From the named hypotheses H1, H2, H3 and H6. -/
theorem exists_h0_nsmul_pos [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k) (h6 : IntersectionNumberBasics k)
    (A : PairModel k) (hA : A.IsSmoothSurface) {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str)
    {M : Divisor ℤ A.X} (hHM : 0 < inter A.I H.toReal M.toReal)
    (hMM : 0 < inter A.I M.toReal M.toReal) : ∃ n : ℕ, 0 < n ∧ 0 < h0 ((n : ℤ) • M) := by
  have hS := hA.1
  have hd := hA.2.1
  have hX := A.projective
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hS
  have hsingle : ∀ P : PrimeDivisor A.X, IsCartier (Finsupp.single P (1 : ℤ)) := fun P => hcart _
  have hsymm := (h3 A hA).1
  have hR := isRCartier_of_forall_isCartier_single hsingle
  have hsmul : ∀ (r : ℝ) (D E : Divisor ℝ A.X), inter A.I (r • D) E = r * inter A.I D E :=
    fun r D E => inter_smul_left A.I r (hR D) E
  obtain ⟨χ, hRR1, -⟩ := h2 A hA
  have hN : IsNef A.I H.toReal := fun C => (hH.dot_pos h6 hX hS hd hcart A.I C).le
  obtain ⟨j₀, hj₀⟩ := exists_nat_gt
    (inter A.I H.toReal A.P.K.K.toReal / inter A.I H.toReal M.toReal)
  obtain ⟨j, hj, hQj⟩ := exists_nat_quadratic_pos (half_pos hMM)
    (-inter A.I M.toReal A.P.K.K.toReal / 2) χ (max 1 j₀)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (le_max_left _ _).trans hj
  have hjj₀ : (j₀ : ℝ) ≤ j := by exact_mod_cast (le_max_right _ _).trans hj
  refine ⟨j, by exact_mod_cast (show (0 : ℝ) < j by linarith), ?_⟩
  have hKj : h0 (A.P.K.K - (j : ℤ) • M) = 0 := by
    refine h0_eq_zero_of_inter_neg A.I h6 hX hS hd hsingle hsymm hN ?_
    rw [Divisor.toReal_sub, Divisor.toReal_zsmul, inter_sub_right, inter_smul_right,
      Int.cast_natCast]
    rw [div_lt_iff₀ hHM] at hj₀
    have := mul_le_mul_of_nonneg_right hjj₀ hHM.le
    linarith
  have h := hRR1 ((j : ℤ) • M)
  have hexp : inter A.I ((j : ℤ) • M).toReal ((j : ℤ) • M - A.P.K.K).toReal =
      j ^ 2 * inter A.I M.toReal M.toReal - j * inter A.I M.toReal A.P.K.K.toReal := by
    simp only [Divisor.toReal_sub, Divisor.toReal_zsmul, Int.cast_natCast, inter_sub_right,
      inter_smul_right, hsmul]
    ring
  rw [hexp, hKj, Nat.cast_zero, add_zero] at h
  have h' : (0 : ℝ) < h0 ((j : ℤ) • M) := by linarith
  exact_mod_cast h'

/-- A nef divisor `D` on a smooth projective surface has `D² ≥ 0`. Suppose that `D² < 0`. Take `M = u D + v H` with `D · M < 0` and `M² > 0`, `H · M > 0`. A multiple of `M` is linearly equivalent to an effective divisor `E`, and `D · E ≥ 0` since `D` is nef, a contradiction. From the named hypotheses H1, H2, H3 and H6. -/
theorem inter_self_nonneg_of_isNef [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k) (h6 : IntersectionNumberBasics k)
    (A : PairModel k) (hA : A.IsSmoothSurface) {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str)
    {D : Divisor ℤ A.X} (hD : IsNef A.I D.toReal) : 0 ≤ inter A.I D.toReal D.toReal := by
  have hS := hA.1
  have hd := hA.2.1
  have hX := A.projective
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hS
  have hsingle : ∀ P : PrimeDivisor A.X, IsCartier (Finsupp.single P (1 : ℤ)) := fun P => hcart _
  have hsymm := (h3 A hA).1
  have hR := isRCartier_of_forall_isCartier_single hsingle
  by_contra hneg
  have hneg' := not_le.mp hneg
  have hD0 : D ≠ 0 := by
    rintro rfl
    rw [Divisor.toReal_zero, inter_zero_left] at hneg'
    exact lt_irrefl _ hneg'
  obtain ⟨P, -⟩ := Finsupp.support_nonempty_iff.mpr hD0
  have hHH := inter_self_pos_of_isRelAmple A.I h6 hX hS hd hcart hsymm hH
    (A.X.primeDivisorEquivCurve hd P)
  have hβ := inter_nonneg_of_isRelAmple A.I h6 hX hS hd hcart hsymm hH hD
  have hHD : inter A.I H.toReal D.toReal = inter A.I D.toReal H.toReal :=
    inter_comm_of_single A.I hsingle hsymm _ _
  obtain ⟨u, v, -, hv, huv1, huv2⟩ := exists_nat_pair_of_neg hneg' hβ hHH
  obtain ⟨M, hM⟩ : ∃ M : Divisor ℤ A.X, (u : ℤ) • D + (v : ℤ) • H = M := ⟨_, rfl⟩
  have hMr : M.toReal = (u : ℝ) • D.toReal + (v : ℝ) • H.toReal := by
    rw [← hM, Divisor.toReal_add, Divisor.toReal_zsmul, Divisor.toReal_zsmul, Int.cast_natCast,
      Int.cast_natCast]
  have hMM : 0 < inter A.I M.toReal M.toReal := by
    rw [hMr, inter_smul_add_smul A.I hR hHD]
    linarith
  have hHM : 0 < inter A.I H.toReal M.toReal := by
    rw [hMr, inter_add_right, inter_smul_right, inter_smul_right, hHD]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) hβ)
      (mul_pos (by exact_mod_cast hv) hHH)
  obtain ⟨n, hn, hnM⟩ := exists_h0_nsmul_pos h1 h2 h3 h6 A hA hH hHM hMM
  obtain ⟨E, hE, hprin⟩ := exists_nonneg_isPrincipal_sub_of_h0_pos hnM
  have h0E := inter_nonneg_of_isNef A.I hD (Divisor.toReal_nonneg hE)
  rw [inter_eq_of_isPrincipal_sub A.I h6 hX hS hd hsingle hsymm _ hprin, Divisor.toReal_zsmul,
    inter_smul_right, hMr, inter_add_right, inter_smul_right, inter_smul_right,
    Int.cast_natCast] at h0E
  have := mul_neg_of_pos_of_neg (by exact_mod_cast hn : (0 : ℝ) < n) huv1
  linarith

/-! ## The square of `H + t D` -/

/-- Let `H` be ample and `D` not nef on a smooth projective surface, with nef threshold `t`. For natural numbers `u` and `v > 0` with `s = u / v ≤ t`, the divisor `v H + u D` is nef, so `(H + s D)² ≥ 0`. From the named hypotheses H1, H2, H3 and H6. -/
theorem inter_self_add_smul_nonneg_of_le [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k) (h6 : IntersectionNumberBasics k)
    (A : PairModel k) (hA : A.IsSmoothSurface) {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str)
    {D : Divisor ℤ A.X} (hDn : ¬ IsNef A.I D.toReal) {u v : ℕ} (hv : 0 < v)
    (huv : (u : ℝ) / v ≤ nefThreshold A.I H.toReal D.toReal) :
    0 ≤ inter A.I H.toReal H.toReal + 2 * ((u : ℝ) / v) * inter A.I H.toReal D.toReal +
      ((u : ℝ) / v) ^ 2 * inter A.I D.toReal D.toReal := by
  have hS := hA.1
  have hd := hA.2.1
  have hX := A.projective
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hS
  have hsingle : ∀ P : PrimeDivisor A.X, IsCartier (Finsupp.single P (1 : ℤ)) := fun P => hcart _
  have hsymm := (h3 A hA).1
  have hR := isRCartier_of_forall_isCartier_single hsingle
  have hHn : IsNef A.I H.toReal := fun C => (hH.dot_pos h6 hX hS hd hcart A.I C).le
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  obtain ⟨s, hs⟩ : ∃ s : ℝ, (u : ℝ) / v = s := ⟨_, rfl⟩
  rw [hs] at huv ⊢
  have hs0 : 0 ≤ s := hs ▸ div_nonneg (Nat.cast_nonneg _) hv'.le
  have hus : (u : ℝ) = v * s := by rw [← hs, mul_div_assoc', mul_div_cancel_left₀ _ hv'.ne']
  have hNn := isNef_of_le_nefThreshold A.I (hR _) (hR _) hHn hDn hs0 huv
  obtain ⟨N, hN⟩ : ∃ N : Divisor ℤ A.X, (v : ℤ) • H + (u : ℤ) • D = N := ⟨_, rfl⟩
  have hNr : N.toReal = (v : ℝ) • H.toReal + (u : ℝ) • D.toReal := by
    rw [← hN, Divisor.toReal_add, Divisor.toReal_zsmul, Divisor.toReal_zsmul, Int.cast_natCast,
      Int.cast_natCast]
  have hNnef : IsNef A.I N.toReal := fun C => by
    have h := hNn C
    rw [A.I.dot_add_smul (hR _) (hR _)] at h
    rw [hNr, A.I.dot_add _ _ (hR _) (hR _), A.I.dot_smul _ _ (hR _), A.I.dot_smul _ _ (hR _), hus]
    have := mul_nonneg hv'.le h
    linarith
  have hNN := inter_self_nonneg_of_isNef h1 h2 h3 h6 A hA hH hNnef
  rw [hNr, inter_smul_add_smul A.I hR (inter_comm_of_single A.I hsingle hsymm _ _), hus] at hNN
  by_contra hneg
  have := mul_neg_of_pos_of_neg (pow_pos hv' 2) (not_le.mp hneg)
  linarith

/-- Let `H` be ample and `D` not nef on a smooth projective surface, with nef threshold `t`. Then `(H + t D)² ≥ 0`. The square is nonnegative at each rational point of `[0, t]`, and it depends continuously on `t`. From the named hypotheses H1, H2, H3 and H6. -/
theorem inter_self_nefThreshold_nonneg [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k) (h6 : IntersectionNumberBasics k)
    (A : PairModel k) (hA : A.IsSmoothSurface) {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str)
    {D : Divisor ℤ A.X} (hDn : ¬ IsNef A.I D.toReal) :
    0 ≤ inter A.I H.toReal H.toReal +
      2 * nefThreshold A.I H.toReal D.toReal * inter A.I H.toReal D.toReal +
      nefThreshold A.I H.toReal D.toReal ^ 2 * inter A.I D.toReal D.toReal := by
  have hS := hA.1
  have hd := hA.2.1
  have hX := A.projective
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hS
  have hR := isRCartier_of_forall_isCartier_single fun P => hcart (Finsupp.single P 1)
  have hHn : IsNef A.I H.toReal := fun C => (hH.dot_pos h6 hX hS hd hcart A.I C).le
  have ht0 := nefThreshold_nonneg A.I (hR _) (hR _) hHn hDn
  have key := fun (u v : ℕ) (hv : 0 < v)
    (huv : (u : ℝ) / v ≤ nefThreshold A.I H.toReal D.toReal) =>
    inter_self_add_smul_nonneg_of_le h1 h2 h3 h6 A hA hH hDn hv huv
  obtain ⟨t, ht⟩ : ∃ t, nefThreshold A.I H.toReal D.toReal = t := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, inter A.I H.toReal H.toReal = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, inter A.I H.toReal D.toReal = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, inter A.I D.toReal D.toReal = c := ⟨_, rfl⟩
  simp only [ht, ha, hb, hc] at key ht0 ⊢
  by_contra hneg
  have hf := not_le.mp hneg
  rcases ht0.eq_or_lt with h0 | h0
  · have h := key 0 1 one_pos (by rw [← h0]; simp)
    rw [← h0] at hf
    norm_num at h
    linarith
  · obtain ⟨B, hB⟩ : ∃ B, 2 * |b| + 2 * t * |c| = B := ⟨_, rfl⟩
    have hB0 : 0 ≤ B := hB ▸ add_nonneg (by positivity) (mul_nonneg (by linarith) (abs_nonneg c))
    obtain ⟨δ, hδ⟩ : ∃ δ, -(a + 2 * t * b + t ^ 2 * c) / (B + 1) = δ := ⟨_, rfl⟩
    have hδ0 : 0 < δ := hδ ▸ div_pos (by linarith) (by linarith)
    have hδB : δ * (B + 1) = -(a + 2 * t * b + t ^ 2 * c) := by
      rw [← hδ, div_mul_cancel₀ _ (by linarith : (0 : ℝ) < B + 1).ne']
    obtain ⟨u, v, hv, hlo, hhi⟩ :=
      exists_nat_div_btwn (le_max_left 0 (t - δ)) (max_lt h0 (by linarith))
    have hfs := key u v hv hhi.le
    obtain ⟨s, hs⟩ : ∃ s : ℝ, (u : ℝ) / v = s := ⟨_, rfl⟩
    rw [hs] at hfs hlo hhi
    have hs0 : 0 ≤ s := (le_max_left _ _).trans hlo.le
    have hts : t - s < δ := by linarith [le_max_right 0 (t - δ)]
    have h1' : |(s + t) * c| ≤ 2 * t * |c| := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg c)
    have h2' : -(2 * b + (s + t) * c) ≤ B := by
      linarith [neg_abs_le b, neg_abs_le ((s + t) * c)]
    have h3' := mul_le_mul_of_nonneg_left h2' (by linarith : 0 ≤ t - s)
    have h4' : (t - s) * B ≤ δ * B := mul_le_mul_of_nonneg_right hts.le hB0
    linarith

/-! ## A curve on which `H + t D` vanishes -/

/-- Let `H` be ample and `D` not nef on a smooth projective surface, with nef threshold `t`, and let `L = H + t D`. If `L² > 0`, then `L · C = 0` for some curve `C`. Otherwise `H · L > 0` by the Hodge index theorem, and a multiple of `v H + u D` has a section for a fraction `u / v` slightly above `t`, by Riemann-Roch. This contradicts `MinimalModel.false_of_forall_dot_pos`. From the named hypotheses H1, H2, H3 and H6. -/
theorem exists_dot_eq_zero_of_inter_self_pos [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k) (h6 : IntersectionNumberBasics k)
    (A : PairModel k) (hA : A.IsSmoothSurface) {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str)
    {D : Divisor ℤ A.X} (hDn : ¬ IsNef A.I D.toReal)
    (hf : 0 < inter A.I H.toReal H.toReal +
      2 * nefThreshold A.I H.toReal D.toReal * inter A.I H.toReal D.toReal +
      nefThreshold A.I H.toReal D.toReal ^ 2 * inter A.I D.toReal D.toReal) :
    ∃ C : Curve A.X,
      A.I.dot (H.toReal + nefThreshold A.I H.toReal D.toReal • D.toReal) C = 0 := by
  have hS := hA.1
  have hd := hA.2.1
  have hX := A.projective
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hS
  have hsingle : ∀ P : PrimeDivisor A.X, IsCartier (Finsupp.single P (1 : ℤ)) := fun P => hcart _
  have hsymm := (h3 A hA).1
  have hR := isRCartier_of_forall_isCartier_single hsingle
  have hHn : IsNef A.I H.toReal := fun C => (hH.dot_pos h6 hX hS hd hcart A.I C).le
  have hLn := isNef_nefThreshold A.I (hR _) (hR _) hHn hDn
  have ht0 := nefThreshold_nonneg A.I (hR _) (hR _) hHn hDn
  have hDH : inter A.I D.toReal H.toReal = inter A.I H.toReal D.toReal :=
    inter_comm_of_single A.I hsingle hsymm _ _
  obtain ⟨C₀, -⟩ : ∃ C, A.I.dot D.toReal C < 0 := by
    simpa only [IsNef, not_forall, not_le] using hDn
  have hab0 := inter_nonneg_of_isRelAmple A.I h6 hX hS hd hcart hsymm hH hLn
  rw [inter_add_left A.I (hR _) (hR _), inter_smul_left A.I _ (hR _), hDH] at hab0
  have haP := inter_self_pos_of_isRelAmple A.I h6 hX hS hd hcart hsymm hH C₀
  obtain ⟨za, hza⟩ := exists_inter_eq_intCast A.I (hcart H) H
  obtain ⟨zb, hzb⟩ := exists_inter_eq_intCast A.I (hcart H) D
  obtain ⟨t, ht⟩ : ∃ t, nefThreshold A.I H.toReal D.toReal = t := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, inter A.I H.toReal H.toReal = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, inter A.I H.toReal D.toReal = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, inter A.I D.toReal D.toReal = c := ⟨_, rfl⟩
  rw [ht] at hLn ht0 hab0 ⊢
  rw [ha, hb, hc, ht] at hf
  rw [ha, hb] at hab0
  rw [ha] at haP hza
  rw [hb] at hzb
  by_contra hne
  have hpos : ∀ C, 0 < A.I.dot (H.toReal + t • D.toReal) C := fun C =>
    lt_of_le_of_ne (hLn C) fun h => hne ⟨C, h.symm⟩
  -- Step 1: `H · L > 0`, by the Hodge index theorem.
  have hab : 0 < a + t * b := by
    refine lt_of_le_of_ne hab0 fun h0 => ?_
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [mul_zero, add_zero] at h0
      exact haP.ne h0
    obtain ⟨D', hD'⟩ : ∃ D' : Divisor ℤ A.X, (-zb) • H + za • D = D' := ⟨_, rfl⟩
    have hD'r : D'.toReal = (-(zb : ℝ)) • H.toReal + (za : ℝ) • D.toReal := by
      rw [← hD', Divisor.toReal_add, Divisor.toReal_zsmul, Divisor.toReal_zsmul, Int.cast_neg]
    have hHD' : inter A.I H.toReal D'.toReal = 0 := by
      rw [hD'r, inter_add_right, inter_smul_right, inter_smul_right, ha, hb, ← hza, ← hzb]
      ring
    have hle := hodge_index h1 h2 h3 h6 A hA hH hHD'
    rw [hD'r, inter_smul_add_smul A.I hR hDH, ha, hb, hc, ← hza, ← hzb] at hle
    have ha' : a = -(t * b) := by linarith
    have hkey : -b * -b * a + (-b * a + a * -b) * b + a * a * c =
        b ^ 2 * (a + 2 * t * b + t ^ 2 * c) := by
      rw [ha']
      ring
    have := mul_pos (sq_pos_iff.mpr hb0) hf
    linarith
  -- Step 2: a fraction `s = u / v` slightly above `t` with `(H + s D)² > 0` and `H · (H + s D) > 0`.
  obtain ⟨B, hB⟩ : ∃ B, 2 * |b| + (2 * t + 1) * |c| = B := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ add_nonneg (by positivity) (mul_nonneg (by linarith) (abs_nonneg c))
  obtain ⟨f, hfd⟩ : ∃ f, a + 2 * t * b + t ^ 2 * c = f := ⟨_, rfl⟩
  rw [hfd] at hf
  obtain ⟨δ, hδ⟩ : ∃ δ, min 1 (min (f / (B + 1)) ((a + t * b) / (|b| + 1))) = δ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ lt_min one_pos
    (lt_min (div_pos hf (by linarith)) (div_pos hab (by positivity)))
  have hδ1 : δ ≤ 1 := hδ ▸ min_le_left _ _
  have hδ2 : δ * (B + 1) ≤ f := by
    have h : δ ≤ f / (B + 1) := hδ ▸ (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by linarith)] at h
  have hδ3 : δ * (|b| + 1) ≤ a + t * b := by
    have h : δ ≤ (a + t * b) / (|b| + 1) := hδ ▸ (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at h
  obtain ⟨u, v, hv, hlo, hhi⟩ := exists_nat_div_btwn ht0 (by linarith : t < t + δ)
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  obtain ⟨s, hs⟩ : ∃ s : ℝ, (u : ℝ) / v = s := ⟨_, rfl⟩
  rw [hs] at hlo hhi
  have hus : (u : ℝ) = v * s := by rw [← hs, mul_div_assoc', mul_div_cancel_left₀ _ hv'.ne']
  have h1' : |(s + t) * c| ≤ (2 * t + 1) * |c| := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg c)
  have h2' : -(2 * b + (s + t) * c) ≤ B := by
    linarith [neg_abs_le b, neg_abs_le ((s + t) * c)]
  have h3' := mul_le_mul_of_nonneg_left h2' (by linarith : 0 ≤ s - t)
  have h4' : (s - t) * B ≤ δ * B := mul_le_mul_of_nonneg_right (by linarith) hB0
  have hfs : 0 < a + 2 * s * b + s ^ 2 * c := by linarith
  have h5' := mul_le_mul_of_nonneg_left (neg_abs_le b) (by linarith : 0 ≤ s - t)
  have h6' : (s - t) * |b| ≤ δ * |b| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg b)
  have habs : 0 < a + s * b := by linarith
  -- Step 3: a multiple of `M = v H + u D` has a section.
  obtain ⟨M, hM⟩ : ∃ M : Divisor ℤ A.X, (v : ℤ) • H + (u : ℤ) • D = M := ⟨_, rfl⟩
  have hMr : M.toReal = (v : ℝ) • H.toReal + (u : ℝ) • D.toReal := by
    rw [← hM, Divisor.toReal_add, Divisor.toReal_zsmul, Divisor.toReal_zsmul, Int.cast_natCast,
      Int.cast_natCast]
  have hMM : 0 < inter A.I M.toReal M.toReal := by
    rw [hMr, inter_smul_add_smul A.I hR hDH, ha, hb, hc, hus]
    have := mul_pos (pow_pos hv' 2) hfs
    linarith
  have hHM : 0 < inter A.I H.toReal M.toReal := by
    rw [hMr, inter_add_right, inter_smul_right, inter_smul_right, ha, hb, hus]
    have := mul_pos hv' habs
    linarith
  obtain ⟨n, hn, hnM⟩ := exists_h0_nsmul_pos h1 h2 h3 h6 A hA hH hHM hMM
  obtain ⟨E, hE, hprin⟩ := exists_nonneg_isPrincipal_sub_of_h0_pos hnM
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- Step 4: `E` contradicts `MinimalModel.false_of_forall_dot_pos`.
  refine false_of_forall_dot_pos h6 hX hS hd hcart A.I (hR _) (hR _) hHn hDn
    (by rw [ht]; exact hpos) hE (q := n * v) (p := n * u) (mul_pos hn' hv') ?_ fun C => ?_
  · rw [ht, hus]
    have := mul_lt_mul_of_pos_left hlo (mul_pos hn' hv')
    linarith
  · rw [A.I.dot_eq_of_isPrincipal_sub h6 hX hS hd (hcart _) hprin C, Divisor.toReal_zsmul,
      A.I.dot_smul _ _ (hR _), hMr, A.I.dot_add _ _ (hR _) (hR _), A.I.dot_smul _ _ (hR _),
      A.I.dot_smul _ _ (hR _), Int.cast_natCast]
    ring

end Surface

end MinimalModel
