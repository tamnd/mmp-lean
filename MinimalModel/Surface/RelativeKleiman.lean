/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.GenericAmple
import MinimalModel.Fidelity.FlopAmple
import MinimalModel.Fidelity.Places
import MinimalModel.Surface.FreeMultiple

/-!
# The relative Kleiman criterion for the contraction of a conic bundle

Let `X` be a smooth projective surface over an algebraically closed field `k`, with no `(-1)`-curve and an ample divisor `H`. Let `M` be a free nef divisor with `M² = 0` and `H · M > 0`, such that `K · C < 0` for each curve `C` with `M · C = 0`, and some curve `C₀` has `M · C₀ = 0`. Let `f : X → Y` be the contraction of `M` from the named hypothesis H4. Step E4, part 3, took the ampleness of `-K` over `Y` as the hypothesis `hRA`. This file proves it from the named hypotheses (`MinimalModel.PairModel.isRAmpleOver_neg_KΔ_of_isFree`).

* `-K` is numerically `α H + β M` with `α > 0` (`MinimalModel.PairModel.exists_dot_neg_KΔ_eq`). Let `a = H · M > 0` and `c = K · M`, which is negative since `K · C₀ < 0` and `[C₀]` is proportional to `M`. The divisor `D = c H - a K` has `M · D = 0`. By Riemann-Roch, `D + n M` has a member `E` for large `n`, since `K · M < 0` and `H · (K - D - n M) < 0`. Each component `P` of `E` has `M · P = 0`, so `P` is proportional to `M` and `E · P = 0`. So `E² = 0`, and the Hodge index theorem gives that `E` is numerically a multiple of `M`.
* So `-K + m M = α H + D₀` with `D₀` nef for large `m`, and `-K + m M` is ample by Kleiman's criterion H5 (`MinimalModel.PairModel.exists_isAmple_neg_KΔ_add`). No compactness of the cone of curves is needed.
* Write `-K + m M ∼ Σ rᵢ Bᵢ` with `Bᵢ` ample. Each `Bᵢ` is ample over `Y`. So is `B₀ - N M` for each `N`: by H4, `M` is principal on the preimage of a neighbourhood of each point of `Y`, so a section `φ` of `m B₀` gives the section `φ ψ^(m N)` of `m (B₀ - N M)` there (`MinimalModel.IsAmpleOn.sub_nsmul_of_isDivOn`), and the local criterion `MinimalModel.IsRelAmple.of_cover` concludes. Then `-K ∼ (r₀ - m / N) B₀ + Σ_{i>0} rᵢ Bᵢ + (m / N) (B₀ - N M)` is ample over `Y` for `N > m / r₀` (`MinimalModel.isRAmpleOver_of_isAmple_add_smul`).

The main theorem is `MinimalModel.Surface.surfaceMMP`: S12 from the named hypotheses H1 to H6 and Castelnuovo's theorem S10, with no further hypothesis.

This is step E4, part 5, of milestone S5.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## Twisting an ample divisor by a locally principal divisor -/

section Twist

variable {X : NormalVariety k}

/-- Let `B` be ample on an open set `W`, and let `M` be the divisor of a function `ψ` on `W`. Then `B - N M` is ample on `W` for each `N`, once it is Cartier. A section `φ` of `m B` gives the section `φ ψ^(m N)` of `m (B - N M)`, with the same divisor of zeros on `W`. -/
theorem IsAmpleOn.sub_nsmul_of_isDivOn {B M : Divisor ℤ X} {W : X.toScheme.Opens}
    (hB : IsAmpleOn B W) {ψ : FF X} (hψ : IsDivOn M ψ W) (N : ℕ)
    (hc : IsCartier (B - (N : ℤ) • M)) : IsAmpleOn (B - (N : ℤ) • M) W := by
  refine ⟨hc, fun x hx => ?_⟩
  obtain ⟨m, hm, φ, E, hdiv, hE, hxE, U, hU, hUE⟩ := hB.2 x hx
  refine ⟨m, hm, φ * ψ ^ (m * N), E, ?_, hE, hxE, U, hU, hUE⟩
  have heq : E - (m : ℤ) • (B - (N : ℤ) • M) = (E - (m : ℤ) • B) + ((m * N : ℕ) : ℤ) • M := by
    ext P
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [heq]
  exact IsDivOn.mul hdiv (IsDivOn.pow hψ (m * N))

/-- Let `f : X → Z` be a morphism of normal varieties, `B` an ample divisor of `X`, and `M` a divisor that is principal on the preimage of an open neighbourhood of each point of `Z`. Then `B - N M` is ample relative to `f` for each `N`, once it is Cartier. Over an affine open set `V` inside such a neighbourhood, `B` is ample on `f⁻¹ V` (`MinimalModel.IsRelAmple.of_str`), and so is `B - N M`. The local criterion `MinimalModel.IsRelAmple.of_cover` concludes. -/
theorem IsRelAmple.sub_nsmul_of_forall_isDivOn {Z : NormalVariety k}
    (f : X.toScheme ⟶ Z.toScheme) {B M : Divisor ℤ X} (hB : IsRelAmple B X.str)
    (hloc : ∀ z : Z.toScheme, ∃ V : Z.toScheme.Opens, z ∈ V ∧
      ∃ ψ : FF X, IsDivOn M ψ (f ⁻¹ᵁ V : Set X.toScheme))
    (N : ℕ) (hc : IsCartier (B - (N : ℤ) • M)) : IsRelAmple (B - (N : ℤ) • M) f := by
  refine IsRelAmple.of_cover f X.isHartogsAt hc fun z => ?_
  obtain ⟨V, hzV, ψ, hψ⟩ := hloc z
  obtain ⟨V', hV', hzV', hV'V⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.toScheme.isBasis_affineOpens hzV
  exact ⟨V', hzV', ((IsRelAmple.of_str f hB).2 V' hV').sub_nsmul_of_isDivOn
    (hψ.mono fun x hx => show f.base x ∈ V from hV'V hx) N hc⟩

/-- Let `D + m M` be ample for some `m > 0`, and let `B - N M` be ample relative to `f` for each ample divisor `B` and each `N`. Then `D` is ample relative to `f`. Write `D + m M ∼ Σ rᵢ Bᵢ` with `Bᵢ` ample and `rᵢ > 0`, and take `N > m / r₀`. Then `D ∼ (r₀ - m / N) B₀ + Σ_{i>0} rᵢ Bᵢ + (m / N) (B₀ - N M)`, a positive combination of divisors that are ample relative to `f`. -/
theorem isRAmpleOver_of_isAmple_add_smul {Z : NormalVariety k} (f : X.toScheme ⟶ Z.toScheme)
    {D : Divisor ℝ X} {M : Divisor ℤ X} {m : ℝ} (hm : 0 < m) (hD : IsAmple (D + m • M.toReal))
    (hB : ∀ B : Divisor ℤ X, IsRelAmple B X.str → ∀ N : ℕ, IsRelAmple (B - (N : ℤ) • M) f) :
    IsRAmpleOver D f := by
  classical
  obtain ⟨n, r, B, hn, hr, hBa, hlin⟩ := hD
  set i₀ : Fin n := ⟨0, hn⟩ with hi₀
  have hr₀ := hr i₀
  obtain ⟨N, hN⟩ := exists_nat_gt (m / r i₀)
  have hN0 : (0 : ℝ) < N := lt_trans (div_pos hm hr₀) hN
  set t := m / N with ht
  have ht0 : 0 < t := div_pos hm hN0
  have htr : t < r i₀ := by
    rw [ht, div_lt_iff₀ hN0]
    rw [div_lt_iff₀ hr₀] at hN
    linarith
  have htN : t * (N : ℝ) = m := div_mul_cancel₀ m hN0.ne'
  refine ⟨n + 1, Fin.cons t fun i => r i - if i = i₀ then t else 0,
    Fin.cons (B i₀ - (N : ℤ) • M) B, n.succ_pos, ?_, ?_, ?_⟩
  · refine Fin.forall_fin_succ.mpr ⟨?_, fun i => ?_⟩
    · rw [Fin.cons_zero]
      exact ht0
    · rw [Fin.cons_succ]
      split_ifs with h
      · rw [h]
        linarith
      · linarith [hr i]
  · refine Fin.forall_fin_succ.mpr ⟨?_, fun i => ?_⟩
    · rw [Fin.cons_zero]
      exact hB _ (hBa i₀) N
    · rw [Fin.cons_succ]
      exact IsRelAmple.of_str f (hBa i)
  · have hsplit : ∑ i, (r i - if i = i₀ then t else 0) • (B i).toReal =
        ∑ i, r i • (B i).toReal - t • (B i₀).toReal := by
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    unfold RLinEquiv at hlin ⊢
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hsplit, Divisor.toReal_sub, Divisor.toReal_zsmul, smul_sub, smul_smul, Int.cast_natCast,
      htN]
    convert hlin using 1
    abel

end Twist

open Surface

/-! ## `-K` is numerically a combination of `H` and `M` -/

/-- Let `X` be a smooth projective surface with no `(-1)`-curve and an ample divisor `H`. Let `M` be a nef divisor with `M² = 0` and `H · M > 0`, such that `K · C < 0` for each curve `C` with `M · C = 0`, and some curve `C₀` has `M · C₀ = 0`. Then `-K` is numerically `α H + β M` with `α > 0`. Let `a = H · M` and `c = K · M < 0`, and `D = c H - a K`, so that `M · D = 0`. By Riemann-Roch, `D + n M` has a member `E` for large `n`. Each component `P` of `E` has `M · P = 0`, so `E · P = 0` by step E4, part 1. So `E² = 0`, and `E` is numerically a multiple of `M` by the Hodge index theorem. From the named hypotheses H1, H2, H3 and H6. -/
theorem PairModel.exists_dot_neg_KΔ_eq [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k) (h6 : IntersectionNumberBasics k)
    (A : PairModel k) (hA : A.IsSmoothSurface) (hno : A.HasNoMinusOneCurve)
    {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str) {M : Divisor ℤ A.X}
    (hMM : inter A.I M.toReal M.toReal = 0) (hHM : 0 < inter A.I H.toReal M.toReal)
    (hK : ∀ C : Curve A.X, A.I.dot M.toReal C = 0 → A.I.dot A.P.KΔ C < 0)
    (hC₀ : ∃ C₀ : Curve A.X, A.I.dot M.toReal C₀ = 0) (hnef : IsNef A.I M.toReal) :
    ∃ α β : ℝ, 0 < α ∧ ∀ C : Curve A.X,
      -A.I.dot A.P.KΔ C = α * A.I.dot H.toReal C + β * A.I.dot M.toReal C := by
  classical
  have hS := hA.1
  have hd := hA.2.1
  have hX := A.projective
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hS
  have hsingle : ∀ P : PrimeDivisor A.X, IsCartier (Finsupp.single P (1 : ℤ)) := fun P => hcart _
  have hsymm := (h3 A hA).1
  have hR := isRCartier_of_forall_isCartier_single hsingle
  have hcomm : ∀ D E : Divisor ℝ A.X, inter A.I D E = inter A.I E D :=
    inter_comm_of_single A.I hsingle hsymm
  have hadd : ∀ D D' E : Divisor ℝ A.X, inter A.I (D + D') E = inter A.I D E + inter A.I D' E :=
    fun D D' E => inter_add_left A.I (hR D) (hR D') E
  have hsmul : ∀ (r : ℝ) (D E : Divisor ℝ A.X), inter A.I (r • D) E = r * inter A.I D E :=
    fun r D E => inter_smul_left A.I r (hR D) E
  have hKΔ : A.P.KΔ = A.P.K.K.toReal := by rw [Pair.KΔ, hA.2.2, add_zero]
  have hHn : IsNef A.I H.toReal := fun C => (hH.dot_pos h6 hX hS hd hcart A.I C).le
  set K := A.P.K.K with hKdef
  obtain ⟨a, ha⟩ := exists_inter_eq_intCast A.I (hcart H) M
  obtain ⟨c, hc⟩ := exists_inter_eq_intCast A.I (hcart K) M
  have ha0 : (0 : ℝ) < a := ha ▸ hHM
  -- `K · M < 0`, since `[C₀]` is proportional to `M`.
  obtain ⟨C₀, hC₀⟩ := hC₀
  have hc0 : (c : ℝ) < 0 := by
    have e := A.dot_mul_eq_of_isotropic h1 h2 h3 h6 hA hno hH hMM hHM hC₀ (hK C₀ hC₀) K.toReal
    have hKC₀ := hK C₀ hC₀
    rw [hKΔ] at hKC₀
    have hHC₀ := hH.dot_pos h6 hX hS hd hcart A.I C₀
    rw [ha, hc] at e
    refine lt_of_not_ge fun hcn => ?_
    have := mul_neg_of_neg_of_pos hKC₀ ha0
    have := mul_nonneg hHC₀.le hcn
    linarith
  -- The divisor `D = c H - a K` has `M · D = 0`.
  set D : Divisor ℤ A.X := c • H + (-a) • K with hD
  have hDr : D.toReal = (c : ℝ) • H.toReal + ((-a : ℤ) : ℝ) • K.toReal := by
    rw [hD, Divisor.toReal_add, Divisor.toReal_zsmul, Divisor.toReal_zsmul]
  have hMD : inter A.I M.toReal D.toReal = 0 := by
    rw [hDr, inter_add_right, inter_smul_right, inter_smul_right, hcomm M.toReal H.toReal,
      hcomm M.toReal K.toReal, ha, hc]
    push_cast
    ring
  have hDM : inter A.I D.toReal M.toReal = 0 := by rw [hcomm]; exact hMD
  have hMK : inter A.I M.toReal K.toReal = c := by rw [hcomm]; exact hc
  -- Riemann-Roch for `F = D + n M`.
  obtain ⟨χ, hRR, -⟩ := h2 A hA
  obtain ⟨n₁, hn₁⟩ :=
    exists_nat_gt ((inter A.I H.toReal K.toReal - inter A.I H.toReal D.toReal) / a)
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt ((-2 * χ - inter A.I D.toReal (D - K).toReal) / -c)
  set n := n₁ + n₂ with hn
  have hnn₁ : (n₁ : ℝ) ≤ n := by exact_mod_cast Nat.le_add_right n₁ n₂
  have hnn₂ : (n₂ : ℝ) ≤ n := by exact_mod_cast Nat.le_add_left n₂ n₁
  rw [div_lt_iff₀ ha0] at hn₁
  rw [div_lt_iff₀ (by linarith)] at hn₂
  set F : Divisor ℤ A.X := D + (n : ℤ) • M with hF
  have hFr : F.toReal = D.toReal + (n : ℝ) • M.toReal := by
    rw [hF, Divisor.toReal_add, Divisor.toReal_zsmul, Int.cast_natCast]
  have hneg : inter A.I H.toReal (K - F).toReal < 0 := by
    rw [Divisor.toReal_sub, hFr, inter_sub_right, inter_add_right, inter_smul_right, ha]
    have := mul_le_mul_of_nonneg_right hnn₁ ha0.le
    linarith
  have hK0 := h0_eq_zero_of_inter_neg A.I h6 hX hS hd hsingle hsymm hHn hneg
  have hRF := hRR F
  rw [hK0, Nat.cast_zero, add_zero] at hRF
  have hFF : inter A.I F.toReal (F - K).toReal =
      inter A.I D.toReal (D - K).toReal - n * c := by
    have e1 : (F - K).toReal = (D - K).toReal + (n : ℝ) • M.toReal := by
      rw [hF, Divisor.toReal_sub, Divisor.toReal_sub, Divisor.toReal_add, Divisor.toReal_zsmul,
        Int.cast_natCast]
      abel
    rw [e1, hFr]
    simp only [hadd, hsmul, inter_add_right, inter_smul_right, Divisor.toReal_sub,
      inter_sub_right, hDM, hMD, hMM, hMK]
    ring
  have hpos : (0 : ℝ) < h0 F := by
    rw [hFF] at hRF
    have := mul_le_mul_of_nonneg_right hnn₂ (by linarith : (0 : ℝ) ≤ -c)
    linarith
  have hF0 : 0 < h0 F := by exact_mod_cast hpos
  -- A member `E` of `|F|`.
  have : FiniteDimensional k (sections F) :=
    Module.finite_of_finrank_pos (by unfold h0 at hF0; omega)
  obtain ⟨φ, hφ0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp
    (show 0 < Module.finrank k (sections F) by unfold h0 at hF0; omega)
  have hφ0' : (φ : FF A.X) ≠ 0 := fun h => hφ0 (Subtype.ext h)
  set E := F + divisorOf (φ : FF A.X) with hE
  have hE0 : 0 ≤ E := nonneg_add_divisorOf φ.2 hφ0'
  have hEF : ∀ G : Divisor ℝ A.X, inter A.I G E.toReal = inter A.I G F.toReal := fun G =>
    inter_eq_of_isPrincipal_sub A.I h6 hX hS hd hsingle hsymm G
      ⟨φ, isDivOn_add_divisorOf_sub hφ0'⟩
  have hME : inter A.I M.toReal E.toReal = 0 := by
    rw [hEF, hFr, inter_add_right, inter_smul_right, hMD, hMM, mul_zero, add_zero]
  -- Each component `P` of `E` has `E · P = 0`.
  have hcomp : ∀ P : PrimeDivisor A.X, E P ≠ 0 → ∀ hP : height P.1 = 1,
      A.I.dot E.toReal ⟨P.1, hP⟩ = 0 := by
    intro P hEP hP
    have hle := mul_dot_le_inter A.I hnef hE0 hP
    rw [hME] at hle
    have hge := hnef ⟨P.1, hP⟩
    have h1P : (1 : ℝ) ≤ (E P : ℝ) := by
      have h := Finsupp.le_def.mp hE0 P
      rw [Finsupp.zero_apply] at h
      exact_mod_cast (by omega : 1 ≤ E P)
    have hMP : A.I.dot M.toReal ⟨P.1, hP⟩ = 0 := le_antisymm (by nlinarith) hge
    have e := A.dot_mul_eq_of_isotropic h1 h2 h3 h6 hA hno hH hMM hHM hMP (hK _ hMP) E.toReal
    rw [hcomm E.toReal M.toReal, hME, mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_right hHM.ne'
  -- So `E² = 0`.
  have hEE : inter A.I E.toReal E.toReal = 0 := by
    unfold Surface.inter Finsupp.sum
    refine Finset.sum_eq_zero fun P hP => ?_
    try dsimp only
    split_ifs with h
    · rw [hcomp P (fun hz => Finsupp.mem_support_iff.mp hP
        (by rw [Divisor.toReal_apply, hz, Int.cast_zero])) h, mul_zero]
    · rw [mul_zero]
  -- So `E` is numerically a multiple of `M`.
  have hnum := (inter_self_nonpos_of_isotropic h1 h2 h3 h6 A hA hH hMM hHM hME).2 hEE
  refine ⟨-c / a, inter A.I H.toReal E.toReal / a ^ 2 - n / a, div_pos (by linarith) ha0,
    fun C => ?_⟩
  have e := hnum (Divisor.toReal (Finsupp.single ((A.X.primeDivisorEquivCurve hd).symm C) 1))
  rw [← dot_eq_inter_single A.I hd hsingle hsymm, ← dot_eq_inter_single A.I hd hsingle hsymm,
    ha, hE, A.I.dot_add_divisorOf h6 hX hS hd (hcart F) hφ0' C, hFr,
    A.I.dot_add _ _ (hR _) (hR _), A.I.dot_smul _ _ (hR _), hDr, A.I.dot_add _ _ (hR _) (hR _),
    A.I.dot_smul _ _ (hR _), A.I.dot_smul _ _ (hR _)] at e
  rw [hKΔ]
  have ha' : (a : ℝ) ≠ 0 := ha0.ne'
  field_simp
  push_cast at e
  linear_combination e

/-! ## The ampleness of `-K + m M` -/

/-- Under the hypotheses of `MinimalModel.PairModel.exists_dot_neg_KΔ_eq`, the divisor `-K + m M` is ample for some `m > 0`. Write `-K ≡ α H + β M` with `α > 0`, and take `m > -β`. Then `-K + m M = α H + D₀` with `D₀ ≡ (β + m) M` nef, so it is positive on each nonzero class of the cone of curves, and Kleiman's criterion H5 applies. From the named hypotheses H1, H2, H3, H5 and H6. -/
theorem PairModel.exists_isAmple_neg_KΔ_add [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k) (h5 : KleimanCriterion k)
    (h6 : IntersectionNumberBasics k) (A : PairModel k) (hA : A.IsSmoothSurface)
    (hno : A.HasNoMinusOneCurve) {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str)
    {M : Divisor ℤ A.X} (hMM : inter A.I M.toReal M.toReal = 0)
    (hHM : 0 < inter A.I H.toReal M.toReal)
    (hK : ∀ C : Curve A.X, A.I.dot M.toReal C = 0 → A.I.dot A.P.KΔ C < 0)
    (hC₀ : ∃ C₀ : Curve A.X, A.I.dot M.toReal C₀ = 0) (hnef : IsNef A.I M.toReal) :
    ∃ m : ℕ, 0 < m ∧ IsAmple (-A.P.KΔ + (m : ℝ) • M.toReal) := by
  have hd := hA.2.1
  have hX := A.projective
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hA.1
  have hR := isRCartier_of_forall_isCartier_single (fun P => hcart (Finsupp.single P (1 : ℤ)))
  obtain ⟨α, β, hα, hdot⟩ := A.exists_dot_neg_KΔ_eq h1 h2 h3 h6 hA hno hH hMM hHM hK hC₀ hnef
  obtain ⟨m, hm⟩ := exists_nat_gt (-β)
  refine ⟨m + 1, m.succ_pos, ?_⟩
  set D₀ : Divisor ℝ A.X :=
    (-1 : ℝ) • A.P.KΔ + (((m + 1 : ℕ) : ℝ) • M.toReal + (-α) • H.toReal) with hD₀
  have hD₀n : IsNef A.I D₀ := fun C => by
    rw [hD₀, A.I.dot_add _ _ (hR _) (hR _), A.I.dot_add _ _ (hR _) (hR _),
      A.I.dot_smul _ _ (hR _), A.I.dot_smul _ _ (hR _), A.I.dot_smul _ _ (hR _), neg_one_mul,
      hdot C]
    have hMC := hnef C
    have hmβ : 0 ≤ β + ((m + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    nlinarith [mul_nonneg hmβ hMC]
  have hamp : IsAmple H.toReal := by
    refine ⟨1, fun _ => 1, fun _ => H, one_pos, fun _ => one_pos, fun _ => hH, ?_⟩
    rw [RLinEquiv, Fin.sum_univ_one, one_smul, sub_self]
    exact Submodule.zero_mem _
  have hHpos := (h5 A.X hX A.I _ (hR _)).mp hamp
  have heq : -A.P.KΔ + ((m + 1 : ℕ) : ℝ) • M.toReal = α • H.toReal + D₀ := by
    rw [hD₀, neg_one_smul, neg_smul]
    abel
  rw [heq]
  refine (h5 A.X hX A.I _ ((hR _).add (hR _))).mpr fun z hz hz0 => ?_
  have hN := A.I.mem_N₁_of_mem_coneOfCurves hz
  rw [A.I.apply_add_of_mem_N₁ hN (hR _) (hR _), A.I.apply_smul_of_mem_N₁ hN α (hR _)]
  have hzH := hHpos z hz hz0
  have hzD := A.I.nonneg_of_mem_coneOfCurves (D := ⟨D₀, hR _⟩) hD₀n hz
  have := mul_pos hα hzH
  linarith

/-! ## The relative Kleiman criterion for the contraction -/

/-- Under the hypotheses of `MinimalModel.PairModel.exists_dot_neg_KΔ_eq`, let `f : X → Y` be a morphism to a normal variety such that `M` is principal on the preimage of a neighbourhood of each point of `Y`, as for the contraction of `M` from H4. Then `-K` is ample relative to `f`. The divisor `-K + m M` is ample for some `m > 0`, and `B - N M` is ample relative to `f` for each ample `B`. From the named hypotheses H1, H2, H3, H5 and H6. -/
theorem PairModel.isRAmpleOver_neg_KΔ_of_isFree [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k) (h5 : KleimanCriterion k)
    (h6 : IntersectionNumberBasics k) (A : PairModel k) (hA : A.IsSmoothSurface)
    (hno : A.HasNoMinusOneCurve) {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str)
    {M : Divisor ℤ A.X} (hMM : inter A.I M.toReal M.toReal = 0)
    (hHM : 0 < inter A.I H.toReal M.toReal)
    (hK : ∀ C : Curve A.X, A.I.dot M.toReal C = 0 → A.I.dot A.P.KΔ C < 0)
    (hC₀ : ∃ C₀ : Curve A.X, A.I.dot M.toReal C₀ = 0) (hnef : IsNef A.I M.toReal)
    {Y : NormalVariety k} (f : A.X.toScheme ⟶ Y.toScheme)
    (hloc : ∀ y : Y.toScheme, ∃ V : Y.toScheme.Opens, y ∈ V ∧
      ∃ φ : FF A.X, IsDivOn M φ (f ⁻¹ᵁ V : Set A.X.toScheme)) :
    IsRAmpleOver (-A.P.KΔ) f := by
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hA.2.1).1 hA.1
  obtain ⟨m, hm, hamp⟩ :=
    A.exists_isAmple_neg_KΔ_add h1 h2 h3 h5 h6 hA hno hH hMM hHM hK hC₀ hnef
  exact isRAmpleOver_of_isAmple_add_smul f (by exact_mod_cast hm) hamp fun B hB N =>
    hB.sub_nsmul_of_forall_isDivOn f hloc N (hcart _)

/-! ## The Mori fibre space -/

/-- The contraction of a free divisor of self-intersection zero, with no hypothesis beyond the named ones. Let `X` be a smooth projective surface with an ample divisor `H` and no `(-1)`-curve. Let `M` be a free nef divisor with `M² = 0`, `H · M > 0` and `h⁰(M) ≥ 2`, such that some curve `C₀` has `M · C₀ = 0` and `K · C < 0` for each curve `C` with `M · C = 0`. Then the contraction of `M` from H4 makes `X` a Mori fibre space. Its base is a curve or a point (`MinimalModel.PairModel.dim_lt_of_isFree`), it is extremal by step E4, part 1, and `-K` is ample over it (`MinimalModel.PairModel.isRAmpleOver_neg_KΔ_of_isFree`). From the named hypotheses H1 to H6. -/
theorem PairModel.isMoriFibreSpace_of_isFree_of_kleiman [IsAlgClosed k]
    (h1 : RegularSurfacePoints k) (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k)
    (h4 : FreeContraction k) (h5 : KleimanCriterion k) (h6 : IntersectionNumberBasics k)
    (A : PairModel k) (hA : A.IsSmoothSurface) (hno : A.HasNoMinusOneCurve)
    {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str) {M : Divisor ℤ A.X} (hfree : IsFree M)
    (hMM : inter A.I M.toReal M.toReal = 0) (hHM : 0 < inter A.I H.toReal M.toReal)
    (hK : ∀ C : Curve A.X, A.I.dot M.toReal C = 0 → A.I.dot A.P.KΔ C < 0)
    (hC₀ : ∃ C₀ : Curve A.X, A.I.dot M.toReal C₀ = 0) (hnef : IsNef A.I M.toReal)
    (hM2 : 2 ≤ h0 M) : IsMoriFibreSpace A := by
  have hS := hA.1
  have hd := hA.2.1
  have hX := A.projective
  obtain ⟨Y, f, hcomp, hcon, -, hiff, hloc⟩ := h4 A.X hX M hfree
  have hc := Surface.isContracted_iff_dot_eq_zero h6 hX hS hd A.I hfree.1 hiff
  obtain ⟨C₀, hC₀'⟩ := hC₀
  have hext := A.isExtremalContraction_of_isotropic h1 h2 h3 h6 hA hno hH hMM hHM hK f
    (fun C h => (hc C).mp h) ((hc C₀).mpr hC₀')
  exact ⟨Y, f, hcomp, hcon, A.dim_lt_of_isFree h1 h3 h6 hA hMM hnef hM2 f hcon hc, hext,
    A.isRAmpleOver_neg_KΔ_of_isFree h1 h2 h3 h5 h6 hA hno hH hMM hHM hK ⟨C₀, hC₀'⟩ hnef f hloc⟩

/-- The conic bundle case of the nef threshold is a Mori fibre space, with no hypothesis beyond the named ones. Let `X` be a smooth projective surface with an ample divisor `H` and no `(-1)`-curve. Let `L = v H + u K` with `u, v > 0` be nef with `L² = 0`, `H · L > 0` and `K · L < 0`. Then `X` is a Mori fibre space. From the named hypotheses H1 to H6. -/
theorem PairModel.isMoriFibreSpace_of_conicBundle_of_kleiman [IsAlgClosed k]
    (h1 : RegularSurfacePoints k) (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k)
    (h4 : FreeContraction k) (h5 : KleimanCriterion k) (h6 : IntersectionNumberBasics k)
    (A : PairModel k) (hA : A.IsSmoothSurface) (hno : A.HasNoMinusOneCurve)
    {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hLn : IsNef A.I ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal)
    (hLL : inter A.I ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal
      ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal = 0)
    (hHL : 0 < inter A.I H.toReal ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal)
    (hKL : inter A.I A.P.K.K.toReal ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal < 0) :
    IsMoriFibreSpace A := by
  obtain ⟨M, hfree, hMM, hHM, hML, hC₀, hnef, hM2⟩ :=
    Surface.exists_isFree_of_conicBundle h1 h2 h3 h6 A hA hH hLn hLL hHL hKL
  exact A.isMoriFibreSpace_of_isFree_of_kleiman h1 h2 h3 h4 h5 h6 hA hno hH hfree hMM hHM
    (fun C hC => Surface.dot_KΔ_neg_of_dot_eq_zero h1 h6 A hA hH hu hv ((hML C).mp hC)) hC₀
    hnef hM2

/-- A smooth projective surface with no `(-1)`-curve, on which `K` is not nef, is a Mori fibre space, for each ample divisor `H` outside the third case of the nef threshold: no `v H + u K` with `u, v > 0` is zero on all curves. This needs no hypothesis beyond the named ones. From the named hypotheses H1 to H6. -/
theorem PairModel.isMoriFibreSpace_of_not_isMinimal_of_kleiman [IsAlgClosed k]
    (h1 : RegularSurfacePoints k) (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k)
    (h4 : FreeContraction k) (h5 : KleimanCriterion k) (h6 : IntersectionNumberBasics k)
    (A : PairModel k) (hA : A.IsSmoothSurface) (hno : A.HasNoMinusOneCurve)
    (hK : ¬ IsMinimal A) {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str)
    (hH3 : ∀ u v : ℕ, 0 < u → 0 < v →
      ∃ C : Curve A.X, A.I.dot ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal C ≠ 0) :
    IsMoriFibreSpace A := by
  have hKΔ : A.P.KΔ = A.P.K.K.toReal := by rw [Pair.KΔ, hA.2.2, add_zero]
  have hKn : ¬ IsNef A.I A.P.K.K.toReal := by
    rw [← hKΔ]
    exact hK
  rcases Surface.nefThreshold_cases h1 h2 h3 h6 A hA hH hKn with
    ⟨E, hE, hEE, hKE⟩ | ⟨u, v, hu, hv, hLn, hLL, hHL, hKL⟩ | ⟨u, v, hu, hv, hL⟩
  · exact absurd hKE (hno E hE hEE)
  · exact A.isMoriFibreSpace_of_conicBundle_of_kleiman h1 h2 h3 h4 h5 h6 hA hno hH hu hv hLn hLL
      hHL hKL
  · obtain ⟨C, hC⟩ := hH3 u v hu hv
    exact absurd (hL C) hC

namespace Surface

/-- The minimal model program for smooth projective surfaces S12, from the named hypotheses H1 to H6 and Castelnuovo's theorem S10. The relative Kleiman criterion for the contraction of a conic bundle is proved here (`MinimalModel.PairModel.isRAmpleOver_neg_KΔ_of_isFree`), so it is no longer a hypothesis. Castelnuovo's theorem stays a hypothesis until step D6 proves it. -/
theorem surfaceMMP [IsAlgClosed k] [CharZero k]
    (h1 : RegularSurfacePoints k) (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k)
    (h4 : FreeContraction k) (h5 : KleimanCriterion k) (h6 : IntersectionNumberBasics k)
    (hC : Castelnuovo k) : SurfaceMMP k :=
  minimalModel_of_conicBundle h1 h5 h6 hC fun B hB hno hK hρ => by
    obtain ⟨H, hH, hH3⟩ := B.exists_isRelAmple_forall_exists_dot_ne_zero h1 h3 h5 h6 hB hρ
    exact B.isMoriFibreSpace_of_not_isMinimal_of_kleiman h1 h2 h3 h4 h5 h6 hB hno hK hH hH3

end Surface

end MinimalModel
