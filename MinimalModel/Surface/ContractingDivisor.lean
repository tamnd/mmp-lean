/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.Hypotheses
import MinimalModel.Surface.AmplePositive
import MinimalModel.Surface.RiemannRochCount

/-!
# The free divisor that contracts a `(-1)`-curve

Let `X` be a smooth projective surface over an algebraically closed field `k` of characteristic zero, and let `E` be a curve on `X` with `E² = -1` and `K · E = -1`. This file finds a free divisor `M` with `M · E = 0` and `M · C > 0` for each curve `C ≠ E`. This is step 1 of the proof of Castelnuovo's theorem (Hartshorne, Algebraic Geometry, Theorem V.5.7).

* A large multiple `H` of an ample divisor is free and Riemann-Roch exact (`MinimalModel.Surface.exists_isFree_isRRExact`). It is free by `MinimalModel.IsRelAmple.exists_isFree`. Part 2 of H2 gives `h⁰(H) = χ + ½ H · (H - K)`. This is positive since `H² > 0`, so `H⁰(H)` has finite dimension. Since `H · (K - H) < 0`, `K - H` has no section.
* Then `d = H · E ≥ 1`, and `M = H + d E` is the divisor (`MinimalModel.Surface.exists_isFree_dot_eq_zero`), by step D2, part 1.
* The same for a pair model `A` that is a smooth surface, with the hypotheses H1, H2, H3 and H6 (`MinimalModel.PairModel.exists_isFree_dot_eq_zero`). H3 shows that `E` is rational.

This is step D2, part 2, of milestone S5.
-/

universe u

open AlgebraicGeometry Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

namespace Surface

variable (I : IntersectionData X)

/-- `(n B) · (n B - K) = n² B² - n B · K` when `B` is Cartier. -/
theorem inter_nsmul_nsmul_sub (hC : ∀ D : Divisor ℤ X, IsCartier D) (B K : Divisor ℤ X) (n : ℕ) :
    inter I ((n : ℤ) • B).toReal ((n : ℤ) • B - K).toReal =
      (n : ℝ) ^ 2 * inter I B.toReal B.toReal - n * inter I B.toReal K.toReal := by
  rw [Divisor.toReal_sub, Divisor.toReal_zsmul, inter_smul_left I _ (hC B).isRCartier_toReal,
    inter_sub_right, inter_smul_right, Int.cast_natCast]
  ring

/-- `B · (K - n B) = B · K - n B²`. -/
theorem inter_sub_nsmul (B K : Divisor ℤ X) (n : ℕ) :
    inter I B.toReal (K - (n : ℤ) • B).toReal =
      inter I B.toReal K.toReal - n * inter I B.toReal B.toReal := by
  rw [Divisor.toReal_sub, Divisor.toReal_zsmul, inter_sub_right, inter_smul_right, Int.cast_natCast]

section AlgClosed

variable [IsAlgClosed k]

/-- Let `X` be a smooth projective surface over an algebraically closed field on which each divisor is Cartier, with H6 and a symmetric intersection form. Assume part 2 of H2 for the canonical divisor `K` and the integer `χ`, and that `X` has a curve `E`. Then some ample divisor `H` is free and Riemann-Roch exact, with `H · E ≥ 2`. -/
theorem exists_isFree_isRRExact (hH6 : IntersectionNumberBasics k) (hXp : IsProjective X)
    (hS : X.IsSmooth) (hd : X.dim = 2) (hC : ∀ D : Divisor ℤ X, IsCartier D)
    (hsymm : ∀ P Q : PrimeDivisor X,
      inter I (Divisor.toReal (Finsupp.single P 1)) (Divisor.toReal (Finsupp.single Q 1)) =
        inter I (Divisor.toReal (Finsupp.single Q 1)) (Divisor.toReal (Finsupp.single P 1)))
    {K : Divisor ℤ X} {χ : ℤ}
    (hRR : ∀ H : Divisor ℤ X, IsRelAmple H X.str → ∀ D : Divisor ℤ X, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (h0 (D + (n : ℤ) • H) : ℝ) =
        χ + inter I (D + (n : ℤ) • H).toReal (D + (n : ℤ) • H - K).toReal / 2)
    (E : Curve X) :
    ∃ H : Divisor ℤ X, IsRelAmple H X.str ∧ IsFree H ∧ IsRRExact I K χ H ∧
      2 ≤ I.dot H.toReal E := by
  obtain ⟨A, hA⟩ := hXp.2
  obtain ⟨m, hm, hfree⟩ := hA.exists_isFree
  set B : Divisor ℤ X := (m : ℤ) • A with hBdef
  have hB : IsRelAmple B X.str := hA.natSMul hm
  have ha := inter_self_pos_of_isRelAmple I hH6 hXp hS hd hC hsymm hB E
  set a := inter I B.toReal B.toReal with hadef
  set b := inter I B.toReal K.toReal with hbdef
  obtain ⟨n₀, hn₀⟩ := hRR B hB 0
  obtain ⟨N, hN⟩ := exists_nat_gt ((|b| + 2 * |(χ : ℝ)| + 1) / a)
  set n := N + n₀ + 2 with hndef
  have hn1 : (1 : ℝ) ≤ n := by
    rw [hndef]
    push_cast
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N), (Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)]
  have hna : |b| + 2 * |(χ : ℝ)| + 1 < n * a := by
    have h1 : (N : ℝ) ≤ n := by
      rw [hndef]
      push_cast
      linarith [(Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)]
    rw [div_lt_iff₀ ha] at hN
    nlinarith
  have hRRn := hn₀ n (by rw [hndef]; omega)
  simp only [zero_add] at hRRn
  have hHeq : ((n * m : ℕ) : ℤ) • A = (n : ℤ) • B := by
    rw [hBdef, smul_smul, Nat.cast_mul]
  have hpos : (0 : ℝ) < h0 ((n : ℤ) • B) := by
    rw [hRRn, inter_nsmul_nsmul_sub I hC]
    have e : (n : ℝ) ^ 2 * a - n * b = n * (n * a - b) := by ring
    have h1 : (n : ℝ) * (2 * |(χ : ℝ)| + 1) ≤ n * (n * a - b) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self b]) (by linarith)
    have h2 : 2 * |(χ : ℝ)| + 1 ≤ n * (2 * |(χ : ℝ)| + 1) :=
      le_mul_of_one_le_left (by positivity) hn1
    rw [e]
    linarith [neg_abs_le (χ : ℝ)]
  have hfin : FiniteDimensional k (sections ((n : ℤ) • B)) :=
    Module.finite_of_finrank_pos (Nat.cast_pos.mp hpos)
  have hnef : IsNef I B.toReal := fun C => (I.dot_pos_of_isRelAmple hH6 hXp hS hd hC hB C).le
  have hbot : sections (K - (n : ℤ) • B) = ⊥ := by
    refine sections_eq_bot_of_inter_neg I hH6 hXp hS hd (fun P => hC _) hsymm hnef ?_
    rw [inter_sub_nsmul]
    linarith [le_abs_self b, abs_nonneg (χ : ℝ)]
  -- `H · E = n (B · E) ≥ 2`, since `B · E` is a positive integer.
  have hdotE : 2 ≤ I.dot ((n : ℤ) • B).toReal E := by
    obtain ⟨b', -, hb'⟩ := I.dot_cartier B (hC B) E
    have hBE := I.dot_pos_of_isRelAmple hH6 hXp hS hd hC hB E
    rw [hb'] at hBE
    have hb1 : (1 : ℝ) ≤ b' := by
      have : (0 : ℤ) < b' := by exact_mod_cast hBE
      exact_mod_cast this
    have hn2 : (2 : ℝ) ≤ n := by
      rw [hndef]
      push_cast
      linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N), (Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)]
    rw [Divisor.toReal_zsmul, I.dot_smul _ _ (hC B).isRCartier_toReal, Int.cast_natCast, hb']
    nlinarith
  refine ⟨(n : ℤ) • B, hB.natSMul (by omega), ?_, ⟨hfin, hRRn, hbot⟩, hdotE⟩
  rw [← hHeq]
  exact hfree n (by omega)

end AlgClosed

section CharZero

variable [IsAlgClosed k] [CharZero k]

/-- Let `X` be a smooth projective surface over an algebraically closed field `k` of characteristic zero, with canonical divisor `K`. Assume that each divisor is Cartier, that the intersection form is symmetric, H2 for `K` and an integer `χ`, and H6. Let `E` be a rational curve with `E² = -1` and `K · E = -1`. Then there is a free divisor `M` with `M · E = 0` and `M · C > 0` for each curve `C ≠ E`. It has the form `M = H + n E` with `H` free and `n ≥ 1`. This is step 1 of Hartshorne, Algebraic Geometry, proof of Theorem V.5.7. -/
theorem exists_isFree_dot_eq_zero (hH6 : IntersectionNumberBasics k) (hXp : IsProjective X)
    (hS : X.IsSmooth) (hd : X.dim = 2) (hC : ∀ D : Divisor ℤ X, IsCartier D)
    (hsymm : ∀ P Q : PrimeDivisor X,
      inter I (Divisor.toReal (Finsupp.single P 1)) (Divisor.toReal (Finsupp.single Q 1)) =
        inter I (Divisor.toReal (Finsupp.single Q 1)) (Divisor.toReal (Finsupp.single P 1)))
    {K : Divisor ℤ X} {χ : ℤ}
    (hRR1 : ∀ D : Divisor ℤ X,
      (χ : ℝ) + inter I D.toReal (D - K).toReal / 2 ≤ (h0 D : ℝ) + h0 (K - D))
    (hRR2 : ∀ H : Divisor ℤ X, IsRelAmple H X.str → ∀ D : Divisor ℤ X, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (h0 (D + (n : ℤ) • H) : ℝ) =
        χ + inter I (D + (n : ℤ) • H).toReal (D + (n : ℤ) • H - K).toReal / 2)
    {E : Curve X} (hE : E.IsRational)
    (hEE : I.dot (Divisor.toReal (Finsupp.single (E.toPrimeDivisor hd) 1)) E = -1)
    (hKE : I.dot K.toReal E = -1) :
    ∃ M : Divisor ℤ X, IsFree M ∧ I.dot M.toReal E = 0 ∧
      (∀ C : Curve X, C ≠ E → 0 < I.dot M.toReal C) ∧
      ∃ (H : Divisor ℤ X) (n : ℕ), IsFree H ∧ 1 ≤ n ∧
        M = H + (n : ℤ) • Finsupp.single (E.toPrimeDivisor hd) 1 := by
  obtain ⟨H, hHa, hHf, hH, -⟩ := exists_isFree_isRRExact I hH6 hXp hS hd hC hsymm hRR2 E
  obtain ⟨d', -, hdot⟩ := I.dot_cartier H (hC H) E
  have hpos := I.dot_pos_of_isRelAmple hH6 hXp hS hd hC hHa
  have hd'0 : (0 : ℤ) < d' := by
    have := hpos E
    rw [hdot] at this
    exact_mod_cast this
  have hdE : ((d'.toNat : ℕ) : ℝ) = I.dot H.toReal E := by
    rw [hdot, ← Int.cast_natCast, Int.toNat_of_nonneg hd'0.le]
  obtain ⟨hMf, hME, hMC⟩ :=
    exists_isFree_of_isRRExact I hH6 hXp hS hd hC hsymm hRR1 hE hEE hKE hHf hH hdE (by omega)
  exact ⟨_, hMf, hME, fun C hCE => lt_of_lt_of_le (hpos C) (hMC C hCE), H, _, hHf, by omega, rfl⟩

end CharZero

end Surface

/-- Let `A` be a pair model over an algebraically closed field `k` of characteristic zero that is a smooth surface, with the hypotheses H1, H2, H3 and H6. Let `E` be a curve on `A` with `E² = -1` and `K · E = -1`. Then there is a free divisor `M` with `M · E = 0` and `M · C > 0` for each curve `C ≠ E`. It has the form `M = H + n E` with `H` free and `n ≥ 1`. This is step 1 of Hartshorne, Algebraic Geometry, proof of Theorem V.5.7. -/
theorem PairModel.exists_isFree_dot_eq_zero [IsAlgClosed k] [CharZero k]
    (h1 : RegularSurfacePoints k) (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k)
    (h6 : IntersectionNumberBasics k) (A : PairModel k) (hA : A.IsSmoothSurface)
    (E : PrimeDivisor A.X) (hE : height E.1 = 1)
    (hEE : A.I.dot (Divisor.toReal (Finsupp.single E 1)) ⟨E.1, hE⟩ = -1)
    (hKE : A.I.dot A.P.KΔ ⟨E.1, hE⟩ = -1) :
    ∃ M : Divisor ℤ A.X, IsFree M ∧ A.I.dot M.toReal ⟨E.1, hE⟩ = 0 ∧
      (∀ C : Curve A.X, C ≠ ⟨E.1, hE⟩ → 0 < A.I.dot M.toReal C) ∧
      ∃ (H : Divisor ℤ A.X) (n : ℕ), IsFree H ∧ 1 ≤ n ∧ M = H + (n : ℤ) • Finsupp.single E 1 := by
  obtain ⟨hS, hd, hΔ⟩ := hA
  have hC := (h1 A.X hd).1 hS
  obtain ⟨χ, hRR1, hRR2⟩ := h2 A ⟨hS, hd, hΔ⟩
  obtain ⟨hsymm, hadj⟩ := h3 A ⟨hS, hd, hΔ⟩
  have hK : A.P.KΔ = A.P.K.K.toReal := by rw [Pair.KΔ, hΔ, add_zero]
  have hrat := ((hadj E hE).2 (by rw [hEE, hKE]; norm_num)).1
  rw [hK] at hKE
  exact Surface.exists_isFree_dot_eq_zero A.I h6 A.projective hS hd hC hsymm hRR1 hRR2 hrat hEE hKE

end MinimalModel
