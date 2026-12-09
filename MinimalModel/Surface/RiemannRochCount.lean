/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.FreeMultiple
import MinimalModel.Surface.IntersectionForm
import MinimalModel.Surface.Restriction

/-!
# The Riemann-Roch count, and the free multiple

Let `X` be a smooth projective surface over an algebraically closed field `k` of characteristic zero, with canonical divisor `K`. Let `E` be a rational curve on `X` with `E² = -1` and `K · E = -1`. This file proves the count of sections in step 1 of the proof of Castelnuovo's theorem (Hartshorne, Algebraic Geometry, Theorem V.5.7).

* A divisor `D` is Riemann-Roch exact (`MinimalModel.Surface.IsRRExact`) when `H⁰(D)` has finite dimension `h⁰(D) = χ + ½ D · (D - K)` and `K - D` has no nonzero section.
* Let `D` be Riemann-Roch exact with `D · E ≥ 0`. Then `D + E` is Riemann-Roch exact, and `h⁰(D + E) = h⁰(D) + D · E` (`MinimalModel.Surface.IsRRExact.add_single`). The upper bound is the restriction to `E` of step D1 (`MinimalModel.h0_le_h0_sub_add`). The lower bound is Riemann-Roch in the form of H2.
* Let `H` be Riemann-Roch exact with `d = H · E ≥ 1`. Then each `H + i E` with `i ≤ d` is Riemann-Roch exact (`MinimalModel.Surface.IsRRExact.add_nsmul_single`). The divisor `M = H + d E` has `M · E = 0`, and some section of `M` does not vanish along `E` (`MinimalModel.Surface.exists_mem_sections_not_mem_sub`).
* If `H` is free, then so is `M` (`MinimalModel.Surface.isFree_add_nsmul_single`). At a point of the closure of `E`, the section of `M` that does not vanish along `E` gives an effective divisor `M + div σ` that meets `E` with intersection number `0` and does not contain `E`. By H6 it misses the closure of `E`. At the other points, the sections of `H` plus `d E` do.

The main result is `MinimalModel.Surface.exists_isFree_of_isRRExact`. Hartshorne takes `H` very ample with `H¹(𝒪(H)) = 0`. Here `H` is free and Riemann-Roch exact instead. Step D2, part 2, finds such an `H`.

This is step D2, part 1, of milestone S5.
-/

universe u

open AlgebraicGeometry Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

attribute [local instance] NormalVariety.residueFieldAlgebra

/-! ## The restriction to a rational curve has a finite dimensional image -/

section AlgClosed

variable [IsAlgClosed k] [CharZero k]

/-- Let `X` be a surface over an algebraically closed field `k` of characteristic zero. Let `E` be a rational curve on `X`, and let `D` be a divisor with an intersection number with `E`. There is a `k`-linear map `ψ` from the sections of `D` to the function field of `E`. Its kernel is the space of sections of `D - E`, and its image has finite dimension. This is the proof of `MinimalModel.exists_restriction`, which also keeps the finite dimension. -/
theorem exists_restriction_finiteDimensional (hX : X.dim = 2) {E : Curve X} (hE : E.IsRational)
    {D : Divisor ℤ X} {d : ℤ} (hd : IsIntersectionNumber D E d) :
    ∃ ψ : sections D →ₗ[k] X.toScheme.residueField E.1,
      LinearMap.ker ψ =
          (sections (D - Finsupp.single (E.toPrimeDivisor hX) 1)).comap (sections D).subtype ∧
        FiniteDimensional k (LinearMap.range ψ) := by
  have hP : coheight E.1 = 1 := (NormalVariety.coheight_eq_one_iff_height_eq_one hX).mpr E.2
  obtain ⟨g, hg, e, hfin, -, hloc⟩ := hd
  obtain ⟨w₀⟩ := hE.nonempty_place
  -- The function `g` has order `-D(E)` along `E`, because the local equation is a unit at `E`.
  have hDg : D ⟨E.1, hP⟩ + ordAt g ⟨E.1, hP⟩ = 0 := by
    obtain ⟨p, h, -, U, hpU, s, hs, hD, -⟩ := hloc w₀
    rw [hD ⟨E.1, hP⟩ (h.mem_open U.isOpen hpU)]
    exact (isUnit_iff_ordAt_eq_zero hP hs.ne_zero).mp hs
  refine ⟨restrictSections E.1 hP D hg hDg, ker_restrictSections hP hg hDg, ?_⟩
  have hrange : LinearMap.range (restrictSections E.1 hP D hg hDg) ≤ E.rrSpace e := by
    intro y hy
    obtain ⟨φ, rfl⟩ := LinearMap.mem_range.mp hy
    exact restrictSections_mem_rrSpace hP hg hDg hloc φ
  obtain ⟨hfd, -⟩ := hE.finrank_rrSpace_le hfin
  exact Submodule.finiteDimensional_of_le hrange

/-- Let `X` be a surface over an algebraically closed field `k` of characteristic zero, and let `E` be a rational curve on `X`. Let `D` be a divisor such that `H⁰(D)` has finite dimension and `D + E` has an intersection number with `E`. Then `H⁰(D + E)` has finite dimension. -/
theorem finiteDimensional_sections_add_single (hX : X.dim = 2) {E : Curve X} (hE : E.IsRational)
    {D : Divisor ℤ X} {d : ℤ}
    (hd : IsIntersectionNumber (D + Finsupp.single (E.toPrimeDivisor hX) 1) E d)
    [FiniteDimensional k (sections D)] :
    FiniteDimensional k (sections (D + Finsupp.single (E.toPrimeDivisor hX) 1)) := by
  obtain ⟨ψ, hker, hfin⟩ := exists_restriction_finiteDimensional hX hE hd
  rw [add_sub_cancel_right] at hker
  have hle : sections D ≤ sections (D + Finsupp.single (E.toPrimeDivisor hX) 1) :=
    sections_mono (le_add_of_nonneg_right (Finsupp.single_nonneg.mpr zero_le_one))
  have hk : FiniteDimensional k (LinearMap.ker ψ) := by
    rw [hker]
    exact Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe hle).symm
  have hrank := LinearMap.rank_range_add_rank_ker ψ
  apply Module.rank_lt_aleph0_iff.mp
  rw [← hrank]
  exact Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 k _) (Module.rank_lt_aleph0 k _)

end AlgClosed

namespace Surface

/-! ## Riemann-Roch exact divisors -/

/-- The divisor `D` is Riemann-Roch exact for the canonical divisor `K` and the integer `χ`: `H⁰(D)` has finite dimension `h⁰(D) = χ + ½ D · (D - K)`, and `K - D` has no nonzero section. On a smooth projective surface with `χ = χ(𝒪_X)`, this holds when `h¹(𝒪(D)) = 0` and `h⁰(𝒪(K - D)) = 0`. -/
def IsRRExact (I : IntersectionData X) (K : Divisor ℤ X) (χ : ℤ) (D : Divisor ℤ X) : Prop :=
  FiniteDimensional k (sections D) ∧
    (h0 D : ℝ) = χ + inter I D.toReal (D - K).toReal / 2 ∧ sections (K - D) = ⊥

variable (I : IntersectionData X)

/-- The intersection number of an `ℝ`-divisor `D` with the prime divisor of a curve `E` is `D · E`. -/
theorem inter_toReal_single_curve (hX : X.dim = 2) (D : Divisor ℝ X) (E : Curve X) :
    inter I D (Divisor.toReal (Finsupp.single (E.toPrimeDivisor hX) 1)) = I.dot D E := by
  rw [Divisor.toReal_single, Int.cast_one]
  exact inter_single_one_right I D E.2

/-- When each divisor is Cartier, `(D + n P) · C = D · C + n (P · C)`. -/
theorem dot_add_nsmul_single (hC : ∀ D : Divisor ℤ X, IsCartier D) (D : Divisor ℤ X)
    (P : PrimeDivisor X) (n : ℕ) (C : Curve X) :
    I.dot (D + (n : ℤ) • Finsupp.single P 1).toReal C =
      I.dot D.toReal C + n * I.dot (Divisor.toReal (Finsupp.single P 1)) C := by
  rw [Divisor.toReal_add, I.dot_add _ _ (hC _).isRCartier_toReal (hC _).isRCartier_toReal,
    Divisor.toReal_zsmul, I.dot_smul _ _ (hC _).isRCartier_toReal, Int.cast_natCast]

section AlgClosed

variable [IsAlgClosed k] [CharZero k]

/-- Let `X` be a surface over an algebraically closed field of characteristic zero on which each divisor is Cartier and the intersection form is symmetric. Assume the inequality of Riemann-Roch `χ + ½ D · (D - K) ≤ h⁰(D) + h⁰(K - D)`. Let `E` be a rational curve with `E² = -1` and `K · E = -1`. Let `D` be Riemann-Roch exact with `D · E ≥ 0`. Then `D + E` is Riemann-Roch exact, and `h⁰(D + E) = h⁰(D) + D · E`. This is the induction step in Hartshorne, Algebraic Geometry, proof of Theorem V.5.7. -/
theorem IsRRExact.add_single (hX : X.dim = 2) (hC : ∀ D : Divisor ℤ X, IsCartier D)
    (hsymm : ∀ P Q : PrimeDivisor X,
      inter I (Divisor.toReal (Finsupp.single P 1)) (Divisor.toReal (Finsupp.single Q 1)) =
        inter I (Divisor.toReal (Finsupp.single Q 1)) (Divisor.toReal (Finsupp.single P 1)))
    {K : Divisor ℤ X} {χ : ℤ}
    (hRR : ∀ D : Divisor ℤ X,
      (χ : ℝ) + inter I D.toReal (D - K).toReal / 2 ≤ (h0 D : ℝ) + h0 (K - D))
    {E : Curve X} (hE : E.IsRational)
    (hEE : I.dot (Divisor.toReal (Finsupp.single (E.toPrimeDivisor hX) 1)) E = -1)
    (hKE : I.dot K.toReal E = -1) {D : Divisor ℤ X} (hD : IsRRExact I K χ D)
    (hDE : 0 ≤ I.dot D.toReal E) :
    IsRRExact I K χ (D + Finsupp.single (E.toPrimeDivisor hX) 1) ∧
      (h0 (D + Finsupp.single (E.toPrimeDivisor hX) 1) : ℝ) = h0 D + I.dot D.toReal E := by
  obtain ⟨hfin, hh0, hbot⟩ := hD
  have hR : ∀ D : Divisor ℤ X, IsRCartier D.toReal := fun D => (hC D).isRCartier_toReal
  have hcomm := inter_comm_of_single I (fun P => hC _) hsymm
  have hsingle := inter_toReal_single_curve I hX
  -- The intersection number of `D + E` with `E` is `D · E - 1`.
  obtain ⟨d, hd, hdd⟩ := I.dot_cartier (D + Finsupp.single (E.toPrimeDivisor hX) 1) (hC _) E
  have hdot : I.dot (D + Finsupp.single (E.toPrimeDivisor hX) 1).toReal E =
      I.dot D.toReal E - 1 := by
    rw [Divisor.toReal_add, I.dot_add _ _ (hR _) (hR _), hEE]
    ring
  have hfin' := finiteDimensional_sections_add_single hX hE hd
  have hup := h0_le_h0_sub_add hX hE hd
  rw [add_sub_cancel_right] at hup
  have hd1 : (((d + 1).toNat : ℕ) : ℝ) = I.dot D.toReal E := by
    have h0d : (0 : ℤ) ≤ d + 1 := by
      have : (0 : ℝ) ≤ (d : ℝ) + 1 := by linarith
      exact_mod_cast this
    have h' : ((d + 1).toNat : ℤ) = d + 1 := Int.toNat_of_nonneg h0d
    have h'' : (((d + 1).toNat : ℕ) : ℝ) = (d : ℝ) + 1 := by exact_mod_cast h'
    rw [h'']
    linarith
  have hupR : (h0 (D + Finsupp.single (E.toPrimeDivisor hX) 1) : ℝ) ≤
      h0 D + I.dot D.toReal E := by
    rw [← hd1]
    exact_mod_cast hup
  -- The divisor `K - D - E` has no nonzero section.
  have hle : K - (D + Finsupp.single (E.toPrimeDivisor hX) 1) ≤ K - D :=
    sub_le_sub_left (le_add_of_nonneg_right (Finsupp.single_nonneg.mpr zero_le_one)) K
  have hbot' : sections (K - (D + Finsupp.single (E.toPrimeDivisor hX) 1)) = ⊥ := by
    have h := sections_mono hle
    rw [hbot] at h
    exact le_bot_iff.mp h
  have hK0 : h0 (K - (D + Finsupp.single (E.toPrimeDivisor hX) 1)) = 0 := by
    unfold h0
    rw [hbot']
    exact finrank_bot k (FF X)
  -- The Riemann-Roch number grows by `D · E`.
  have hrr : inter I (D + Finsupp.single (E.toPrimeDivisor hX) 1).toReal
      (D + Finsupp.single (E.toPrimeDivisor hX) 1 - K).toReal =
      inter I D.toReal (D - K).toReal + 2 * I.dot D.toReal E := by
    have e1 : (D + Finsupp.single (E.toPrimeDivisor hX) 1 - K).toReal =
        (D - K).toReal + (Divisor.toReal (Finsupp.single (E.toPrimeDivisor hX) 1)) := by
      simp only [Divisor.toReal_sub, Divisor.toReal_add]
      abel
    have hdk : I.dot (D - K).toReal E = I.dot D.toReal E + 1 := by
      rw [Divisor.toReal_sub, sub_eq_add_neg, I.dot_add _ _ (hR _) (hR K).neg,
        ← neg_one_smul ℝ K.toReal, I.dot_smul _ _ (hR _), hKE]
      ring
    rw [e1, Divisor.toReal_add, inter_add_left I (hR _) (hR _), inter_add_right, inter_add_right,
      hsingle, hsingle, hcomm (Divisor.toReal (Finsupp.single (E.toPrimeDivisor hX) 1)),
      hsingle, hdk, hEE]
    ring
  have hlow := hRR (D + Finsupp.single (E.toPrimeDivisor hX) 1)
  rw [hK0, Nat.cast_zero, add_zero, hrr] at hlow
  have heq : (h0 (D + Finsupp.single (E.toPrimeDivisor hX) 1) : ℝ) =
      h0 D + I.dot D.toReal E := by
    linarith
  refine ⟨⟨hfin', ?_, hbot'⟩, heq⟩
  rw [heq, hh0, hrr]
  ring

/-- Under the assumptions of `MinimalModel.Surface.IsRRExact.add_single`, let `D` be Riemann-Roch exact, and let `n ≤ D · E`. Then `D + n E` is Riemann-Roch exact. -/
theorem IsRRExact.add_nsmul_single (hX : X.dim = 2) (hC : ∀ D : Divisor ℤ X, IsCartier D)
    (hsymm : ∀ P Q : PrimeDivisor X,
      inter I (Divisor.toReal (Finsupp.single P 1)) (Divisor.toReal (Finsupp.single Q 1)) =
        inter I (Divisor.toReal (Finsupp.single Q 1)) (Divisor.toReal (Finsupp.single P 1)))
    {K : Divisor ℤ X} {χ : ℤ}
    (hRR : ∀ D : Divisor ℤ X,
      (χ : ℝ) + inter I D.toReal (D - K).toReal / 2 ≤ (h0 D : ℝ) + h0 (K - D))
    {E : Curve X} (hE : E.IsRational)
    (hEE : I.dot (Divisor.toReal (Finsupp.single (E.toPrimeDivisor hX) 1)) E = -1)
    (hKE : I.dot K.toReal E = -1) {D : Divisor ℤ X} (hD : IsRRExact I K χ D) :
    ∀ n : ℕ, (n : ℝ) ≤ I.dot D.toReal E →
      IsRRExact I K χ (D + (n : ℤ) • Finsupp.single (E.toPrimeDivisor hX) 1) := by
  intro n
  induction n with
  | zero =>
    intro _
    rwa [Nat.cast_zero, zero_smul, add_zero]
  | succ n ih =>
    intro hn
    have h1 := ih (by push_cast at hn; linarith)
    have e : D + ((n + 1 : ℕ) : ℤ) • Finsupp.single (E.toPrimeDivisor hX) (1 : ℤ) =
        D + (n : ℤ) • Finsupp.single (E.toPrimeDivisor hX) 1 +
          Finsupp.single (E.toPrimeDivisor hX) 1 := by
      push_cast
      rw [add_smul, one_smul, add_assoc]
    rw [e]
    refine (h1.add_single I hX hC hsymm hRR hE hEE hKE ?_).1
    rw [dot_add_nsmul_single I hC, hEE]
    push_cast at hn
    linarith

/-- Under the assumptions of `MinimalModel.Surface.IsRRExact.add_single`, let `H` be Riemann-Roch exact with `H · E = d ≥ 1`, and let `M = H + d E`. Then some section of `M` is not a section of `M - E`: it does not vanish along `E`. -/
theorem exists_mem_sections_not_mem_sub (hX : X.dim = 2) (hC : ∀ D : Divisor ℤ X, IsCartier D)
    (hsymm : ∀ P Q : PrimeDivisor X,
      inter I (Divisor.toReal (Finsupp.single P 1)) (Divisor.toReal (Finsupp.single Q 1)) =
        inter I (Divisor.toReal (Finsupp.single Q 1)) (Divisor.toReal (Finsupp.single P 1)))
    {K : Divisor ℤ X} {χ : ℤ}
    (hRR : ∀ D : Divisor ℤ X,
      (χ : ℝ) + inter I D.toReal (D - K).toReal / 2 ≤ (h0 D : ℝ) + h0 (K - D))
    {E : Curve X} (hE : E.IsRational)
    (hEE : I.dot (Divisor.toReal (Finsupp.single (E.toPrimeDivisor hX) 1)) E = -1)
    (hKE : I.dot K.toReal E = -1) {H : Divisor ℤ X} (hH : IsRRExact I K χ H) {d : ℕ}
    (hd : (d : ℝ) = I.dot H.toReal E) (hd1 : 1 ≤ d) :
    ∃ σ ∈ sections (H + (d : ℤ) • Finsupp.single (E.toPrimeDivisor hX) 1),
      σ ∉ sections (H + (d : ℤ) • Finsupp.single (E.toPrimeDivisor hX) 1 -
        Finsupp.single (E.toPrimeDivisor hX) 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have h1 := hH.add_nsmul_single I hX hC hsymm hRR hE hEE hKE n (by push_cast at hd; linarith)
  have h2 := h1.add_single I hX hC hsymm hRR hE hEE hKE (by
    rw [dot_add_nsmul_single I hC, hEE]
    push_cast at hd
    linarith)
  have e : H + ((n + 1 : ℕ) : ℤ) • Finsupp.single (E.toPrimeDivisor hX) (1 : ℤ) =
      H + (n : ℤ) • Finsupp.single (E.toPrimeDivisor hX) 1 +
        Finsupp.single (E.toPrimeDivisor hX) 1 := by
    push_cast
    rw [add_smul, one_smul, add_assoc]
  rw [e, add_sub_cancel_right]
  have hfin1 := h1.1
  obtain ⟨-, hh0⟩ := h2
  rw [dot_add_nsmul_single I hC, hEE] at hh0
  have hlt : h0 (H + (n : ℤ) • Finsupp.single (E.toPrimeDivisor hX) 1) <
      h0 (H + (n : ℤ) • Finsupp.single (E.toPrimeDivisor hX) 1 +
        Finsupp.single (E.toPrimeDivisor hX) 1) := by
    have : (h0 (H + (n : ℤ) • Finsupp.single (E.toPrimeDivisor hX) 1) : ℝ) <
        h0 (H + (n : ℤ) • Finsupp.single (E.toPrimeDivisor hX) 1 +
          Finsupp.single (E.toPrimeDivisor hX) 1) := by
      rw [hh0]
      push_cast at hd
      linarith
    exact_mod_cast this
  by_contra hcon
  push Not at hcon
  have hle : sections (H + (n : ℤ) • Finsupp.single (E.toPrimeDivisor hX) 1 +
      Finsupp.single (E.toPrimeDivisor hX) 1) ≤
      sections (H + (n : ℤ) • Finsupp.single (E.toPrimeDivisor hX) 1) := hcon
  have := Submodule.finrank_mono hle
  unfold h0 at hlt
  omega

end AlgClosed

/-! ## The free multiple -/

/-- Let `X` be a smooth projective surface over an algebraically closed field with H6. Let `E` be a curve, and let `M` be a Cartier divisor with `M · E = 0`. Let `σ` be a section of `M` that is not a section of `M - E`. Then the effective divisor `M + div σ` is zero at each prime divisor through a point `x` of the closure of `E`. It meets `E` with intersection number `0` and does not contain `E`, so by H6 it misses the closure of `E`. -/
theorem add_divisorOf_eq_zero_of_specializes [IsAlgClosed k] (hH6 : IntersectionNumberBasics k)
    (hXp : IsProjective X) (hS : X.IsSmooth) (hX : X.dim = 2) {E : Curve X} {M : Divisor ℤ X}
    (hM : IsCartier M) (hME : I.dot M.toReal E = 0) {σ : FF X} (hσ : σ ∈ sections M)
    (hσ' : σ ∉ sections (M - Finsupp.single (E.toPrimeDivisor hX) 1)) {x : X.toScheme}
    (hx : E.1 ⤳ x) {Q : PrimeDivisor X} (hQ : Q.1 ⤳ x) : (M + divisorOf σ) Q = 0 := by
  classical
  set P := E.toPrimeDivisor hX with hPdef
  have hσ0 : σ ≠ 0 := fun h => hσ' (h ▸ zero_mem _)
  have hσM := (mem_sections_iff.mp hσ).resolve_left hσ0
  have hnn : 0 ≤ M + divisorOf σ := Finsupp.le_def.mpr fun Q => by
    rw [Finsupp.add_apply, divisorOf_apply, Finsupp.zero_apply]
    exact hσM Q
  -- The divisor `M + div σ` does not contain `E`.
  have hP0 : (M + divisorOf σ) P = 0 := by
    rw [mem_sections_iff] at hσ'
    push Not at hσ'
    obtain ⟨Q, hQ⟩ := hσ'.2
    have hQM := hσM Q
    rw [Finsupp.sub_apply, Finsupp.single_apply] at hQ
    split_ifs at hQ with hPQ
    · subst hPQ
      rw [Finsupp.add_apply, divisorOf_apply]
      omega
    · omega
  have hEsupp : E.1 ∉ (M + divisorOf σ).supp := by
    rintro ⟨Q, hQ, hQE⟩
    have hQP : Q = P := Subtype.ext (PrimeDivisor.eq_curve_of_specializes hX Q hQE)
    exact hQ (hQP ▸ hP0)
  by_contra hne
  have h1 := I.one_le_dot_of_nonneg hH6 hXp hS hX (hM.add_divisorOf hσ0) hnn hEsupp
    ⟨x, ⟨Q, hne, hQ⟩, hx⟩
  rw [I.dot_add_divisorOf hH6 hXp hS hX hM hσ0, hME] at h1
  linarith

/-- Let `X` be a smooth projective surface over an algebraically closed field on which each divisor is Cartier, with H6. Let `E` be a curve, let `H` be a free divisor, and let `M = H + n E` with `M · E = 0`. Assume that some section `σ` of `M` is not a section of `M - E`. Then `M` is free. This is step 1 of Hartshorne, Algebraic Geometry, proof of Theorem V.5.7, where the section `σ` comes from the surjection `H⁰(𝒪(M)) → H⁰(𝒪_E)`. -/
theorem isFree_add_nsmul_single [IsAlgClosed k] (hH6 : IntersectionNumberBasics k)
    (hXp : IsProjective X) (hS : X.IsSmooth) (hX : X.dim = 2) (hC : ∀ D : Divisor ℤ X, IsCartier D)
    {E : Curve X} {H : Divisor ℤ X} (hH : IsFree H) (n : ℕ)
    (hME : I.dot (H + (n : ℤ) • Finsupp.single (E.toPrimeDivisor hX) 1).toReal E = 0)
    {σ : FF X} (hσ : σ ∈ sections (H + (n : ℤ) • Finsupp.single (E.toPrimeDivisor hX) 1))
    (hσ' : σ ∉ sections (H + (n : ℤ) • Finsupp.single (E.toPrimeDivisor hX) 1 -
      Finsupp.single (E.toPrimeDivisor hX) 1)) :
    IsFree (H + (n : ℤ) • Finsupp.single (E.toPrimeDivisor hX) 1) := by
  classical
  set P := E.toPrimeDivisor hX with hPdef
  set M := H + (n : ℤ) • Finsupp.single P 1 with hMdef
  refine ⟨hC M, fun x => ?_⟩
  by_cases hx : E.1 ⤳ x
  · -- Near the closure of `E`, use the section `σ`.
    have hσ0 : σ ≠ 0 := fun h => hσ' (h ▸ zero_mem _)
    have hσM := (mem_sections_iff.mp hσ).resolve_left hσ0
    refine ⟨σ, M + divisorOf σ, ?_, Finsupp.le_def.mpr fun Q => ?_, trivial, fun Q hQ =>
      add_divisorOf_eq_zero_of_specializes I hH6 hXp hS hX (hC M) hME hσ hσ' hx hQ⟩
    · rw [add_sub_cancel_left]
      exact isDivOn_divisorOf hσ0
    · rw [Finsupp.add_apply, divisorOf_apply, Finsupp.zero_apply]
      exact hσM Q
  · -- Away from the closure of `E`, use a section of `H`.
    obtain ⟨φ, E₀, hdiv, hE₀, -, hxE₀⟩ := hH.2 x
    refine ⟨φ, E₀ + (n : ℤ) • Finsupp.single P 1, ?_, ?_, trivial, fun Q hQ => ?_⟩
    · have e : E₀ + (n : ℤ) • Finsupp.single P 1 - M = E₀ - H := by
        rw [hMdef]
        abel
      rw [e]
      exact hdiv
    · refine Finsupp.le_def.mpr fun Q => ?_
      have h1 := Finsupp.le_def.mp hE₀ Q
      have h2 : (0 : ℤ) ≤ Finsupp.single P 1 Q := by
        rw [Finsupp.single_apply]
        split_ifs <;> omega
      have h3 := mul_nonneg (Int.natCast_nonneg n) h2
      rw [Finsupp.zero_apply] at h1 ⊢
      rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      linarith
    · have hQP : Q ≠ P := by
        rintro rfl
        exact hx hQ
      rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne hQP, smul_zero,
        add_zero]
      exact hxE₀ Q hQ

section AlgClosed

variable [IsAlgClosed k] [CharZero k]

/-- Let `X` be a smooth projective surface over an algebraically closed field `k` of characteristic zero, with canonical divisor `K`. Assume that each divisor is Cartier, that the intersection form is symmetric, the inequality of Riemann-Roch, and H6. Let `E` be a rational curve with `E² = -1` and `K · E = -1`. Let `H` be a free Riemann-Roch exact divisor with `H · E = d ≥ 1`. Then `M = H + d E` is free, `M · E = 0`, and `M · C ≥ H · C` for each curve `C ≠ E`. This is step 1 of Hartshorne, Algebraic Geometry, proof of Theorem V.5.7. -/
theorem exists_isFree_of_isRRExact (hH6 : IntersectionNumberBasics k) (hXp : IsProjective X)
    (hS : X.IsSmooth) (hX : X.dim = 2) (hC : ∀ D : Divisor ℤ X, IsCartier D)
    (hsymm : ∀ P Q : PrimeDivisor X,
      inter I (Divisor.toReal (Finsupp.single P 1)) (Divisor.toReal (Finsupp.single Q 1)) =
        inter I (Divisor.toReal (Finsupp.single Q 1)) (Divisor.toReal (Finsupp.single P 1)))
    {K : Divisor ℤ X} {χ : ℤ}
    (hRR : ∀ D : Divisor ℤ X,
      (χ : ℝ) + inter I D.toReal (D - K).toReal / 2 ≤ (h0 D : ℝ) + h0 (K - D))
    {E : Curve X} (hE : E.IsRational)
    (hEE : I.dot (Divisor.toReal (Finsupp.single (E.toPrimeDivisor hX) 1)) E = -1)
    (hKE : I.dot K.toReal E = -1) {H : Divisor ℤ X} (hHf : IsFree H) (hH : IsRRExact I K χ H)
    {d : ℕ} (hd : (d : ℝ) = I.dot H.toReal E) (hd1 : 1 ≤ d) :
    IsFree (H + (d : ℤ) • Finsupp.single (E.toPrimeDivisor hX) 1) ∧
      I.dot (H + (d : ℤ) • Finsupp.single (E.toPrimeDivisor hX) 1).toReal E = 0 ∧
      ∀ C : Curve X, C ≠ E →
        I.dot H.toReal C ≤ I.dot (H + (d : ℤ) • Finsupp.single (E.toPrimeDivisor hX) 1).toReal C := by
  have hME : I.dot (H + (d : ℤ) • Finsupp.single (E.toPrimeDivisor hX) 1).toReal E = 0 := by
    rw [dot_add_nsmul_single I hC, hEE, ← hd]
    ring
  obtain ⟨σ, hσ, hσ'⟩ := exists_mem_sections_not_mem_sub I hX hC hsymm hRR hE hEE hKE hH hd hd1
  refine ⟨isFree_add_nsmul_single I hH6 hXp hS hX hC hHf d hME hσ hσ', hME, fun C hCE => ?_⟩
  rw [dot_add_nsmul_single I hC]
  have hne : (E.toPrimeDivisor hX).1 ≠ C.1 := fun h => hCE (Subtype.ext h.symm)
  have := I.dot_single_nonneg hH6 hXp hS hX (hC _) hne
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

end AlgClosed

end Surface

end MinimalModel
