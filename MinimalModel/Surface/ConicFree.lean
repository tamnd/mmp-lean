/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.FibreClass

/-!
# A free multiple in the conic bundle case

Let `X` be a smooth projective surface over an algebraically closed field `k`, with canonical divisor `K` and an ample divisor `H`. In the conic bundle case of the nef threshold (`MinimalModel.Surface.nefThreshold_cases`), the divisor `L = v H + u K` is nef with `L² = 0`, `H · L > 0` and `K · L < 0`. This file builds a free divisor `M` with `M² = 0` and `H · M > 0` whose curves `M · C = 0` are exactly the curves `L · C = 0`.

* The fixed part of a linear system (`MinimalModel.Surface.exists_fixedPart`). For a divisor `N` with finitely many independent sections, there is an effective divisor `F` such that `N - F` has the same sections as `N` and no fixed component: for each prime divisor `P` some member of `|N - F|` does not contain `P`. Take `F(P)` to be the least multiplicity of `P` in the members `N + div bᵢ` for a basis `(bᵢ)`.
* A divisor `M` with no fixed component is nef (`MinimalModel.Surface.isNef_of_forall_exists_section`).
* A divisor `M` with no fixed component and `M² = 0` is free (`MinimalModel.Surface.isFree_of_inter_self_eq_zero`). Let `E₁` be a member of `|M|` through a point `x`. Since `k` is infinite, a finite union of proper subspaces of the sections is not everything, so some member `E₂` shares no component with `E₁`. If `E₂` also passes through `x`, then a component `C` of `E₁` through `x` has `M · C = E₂ · C ≥ 1`, so `M² = M · E₁ ≥ M · C > 0`. This uses only H6, and no local intersection multiplicity.
* Riemann-Roch gives `h⁰(n L) ≥ 2` for large `n`, since `(n L) · (n L - K) = -n K · L` grows and `h⁰(K - n L) = 0` (`MinimalModel.Surface.exists_two_le_h0_nsmul`).
* Let `M = n L - F`. Then `L · M = 0`, so `M² ≤ 0` by the Hodge index theorem, and `M² ≥ 0` since `M` is nef. So `M² = 0`, `M` is free, and `M` is numerically a positive multiple of `L` (`MinimalModel.Surface.exists_isFree_of_conicBundle`).

This is step E4, part 2, of milestone S5.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

namespace MinimalModel

variable {k : Type u} [Field k]

namespace Surface

variable {X : NormalVariety k}

/-! ## The fixed part of a linear system -/

/-- The member `D + div φ` of a nonzero section `φ` of `D` is effective. -/
theorem nonneg_add_divisorOf {D : Divisor ℤ X} {φ : FF X} (hφ : φ ∈ sections D) (h0 : φ ≠ 0) :
    0 ≤ D + divisorOf φ :=
  Finsupp.le_def.mpr fun P => by
    rw [Finsupp.add_apply, divisorOf_apply, Finsupp.zero_apply]
    exact (mem_sections_iff.mp hφ).resolve_left h0 P

/-- The member `D + div φ` of a nonzero rational function `φ` differs from `D` by `div φ`. -/
theorem isDivOn_add_divisorOf_sub {D : Divisor ℤ X} {φ : FF X} (h0 : φ ≠ 0) :
    IsDivOn (D + divisorOf φ - D) φ Set.univ := by
  rw [add_sub_cancel_left]
  exact isDivOn_divisorOf h0

/-- The fixed part of a linear system. Let `N` be a divisor whose space of sections has finite positive dimension. Then there is an effective divisor `F` such that `N - F` has the same sections as `N`, and for each prime divisor `P` some nonzero section `φ` of `N - F` has `(N - F)(P) + ord_P φ = 0`: the linear system `|N - F|` has no fixed component. Take `F(P)` to be the least multiplicity of `P` in the members `N + div bᵢ` for a basis `(bᵢ)` of the sections. -/
theorem exists_fixedPart {N : Divisor ℤ X} [FiniteDimensional k (sections N)] (hN : 0 < h0 N) :
    ∃ F : Divisor ℤ X, 0 ≤ F ∧ sections (N - F) = sections N ∧
      ∀ P : PrimeDivisor X, ∃ φ ∈ sections (N - F), φ ≠ 0 ∧ (N - F) P + ordAt φ P = 0 := by
  classical
  have hr0 : 0 < Module.finrank k (sections N) := hN
  let b := Module.finBasis k (sections N)
  let i₀ : Fin (Module.finrank k (sections N)) := ⟨0, hr0⟩
  have hne : (Finset.univ : Finset (Fin (Module.finrank k (sections N)))).Nonempty :=
    ⟨i₀, Finset.mem_univ _⟩
  have hb0 : ∀ i, (b i : FF X) ≠ 0 := fun i h => b.ne_zero i (Subtype.ext h)
  have hbN : ∀ i P, 0 ≤ N P + ordAt (b i : FF X) P := fun i =>
    (mem_sections_iff.mp (b i).2).resolve_left (hb0 i)
  let e : PrimeDivisor X → ℤ := fun P =>
    Finset.univ.inf' hne fun i => N P + ordAt (b i : FF X) P
  have he0 : ∀ P, 0 ≤ e P := fun P => Finset.le_inf' _ _ fun i _ => hbN i P
  have hle : ∀ i P, e P ≤ N P + ordAt (b i : FF X) P := fun i _ =>
    Finset.inf'_le _ (Finset.mem_univ i)
  let F : Divisor ℤ X := Finsupp.onFinset (N + divisorOf (b i₀ : FF X)).support e fun P hP => by
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, divisorOf_apply]
    have h1 := hle i₀ P
    have h2 := he0 P
    omega
  have hF : ∀ P, F P = e P := fun P => Finsupp.onFinset_apply
  have hF0 : 0 ≤ F := Finsupp.le_def.mpr fun P => by
    rw [hF, Finsupp.zero_apply]
    exact he0 P
  have hmem : ∀ i, (b i : FF X) ∈ sections (N - F) := fun i =>
    mem_sections_iff.mpr (Or.inr fun P => by
      rw [Finsupp.sub_apply, hF]
      have := hle i P
      omega)
  have hsec : sections (N - F) = sections N := by
    refine le_antisymm (sections_mono (Finsupp.le_def.mpr fun P => ?_)) fun φ hφ => ?_
    · rw [Finsupp.sub_apply, hF]
      have := he0 P
      omega
    · have h : ∑ i, b.repr ⟨φ, hφ⟩ i • (b i : FF X) = φ := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using
          congrArg Subtype.val (b.sum_repr ⟨φ, hφ⟩)
      rw [← h]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i)
  refine ⟨F, hF0, hsec, fun P => ?_⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' hne fun i => N P + ordAt (b i : FF X) P
  have hi' : e P = N P + ordAt (b i : FF X) P := hi
  refine ⟨b i, hmem i, hb0 i, ?_⟩
  rw [Finsupp.sub_apply, hF, hi']
  ring

/-! ## Freeness -/

variable (I : IntersectionData X)

/-- Let `D` be nef and `E` effective on a surface. Then `E(P) (D · P) ≤ D · E` for each prime divisor `P`. -/
theorem mul_dot_le_inter {D : Divisor ℝ X} (hD : IsNef I D) {E : Divisor ℤ X}
    (hE : 0 ≤ E) {P : PrimeDivisor X} (hP : height P.1 = 1) :
    (E P : ℝ) * I.dot D ⟨P.1, hP⟩ ≤ inter I D E.toReal := by
  classical
  have hsplit : E.toReal = Finsupp.single P (E P : ℝ) + (E - Finsupp.single P (E P)).toReal := by
    rw [Divisor.toReal_sub, Divisor.toReal_single, add_sub_cancel]
  have hrest : 0 ≤ E - Finsupp.single P (E P) := Finsupp.le_def.mpr fun Q => by
    rw [Finsupp.sub_apply, Finsupp.single_apply, Finsupp.zero_apply]
    split_ifs with h
    · rw [h, sub_self]
    · simpa using Finsupp.le_def.mp hE Q
  rw [hsplit, inter_add_right, ← Finsupp.smul_single_one, inter_smul_right,
    inter_single_one_right I _ hP]
  have := inter_nonneg_of_isNef I hD (Divisor.toReal_nonneg hrest)
  linarith

/-- A divisor `M` with no fixed component is nef: for each curve `C`, some member of `|M|` does not contain `C`, and so meets `C` nonnegatively. From the named hypothesis H6. -/
theorem isNef_of_forall_exists_section [IsAlgClosed k] (hH : IntersectionNumberBasics k)
    (hX : IsProjective X) (hS : X.IsSmooth) (hd : X.dim = 2) {M : Divisor ℤ X} (hM : IsCartier M)
    (hfix : ∀ P : PrimeDivisor X, ∃ φ ∈ sections M, φ ≠ 0 ∧ M P + ordAt φ P = 0) :
    IsNef I M.toReal := fun C => by
  obtain ⟨φ, hφ, h0, hP⟩ := hfix ((X.primeDivisorEquivCurve hd).symm C)
  have hC : C.1 ∉ (M + divisorOf φ).supp := by
    rintro ⟨Q, hQ, hQC⟩
    have hQ' : Q = (X.primeDivisorEquivCurve hd).symm C :=
      Subtype.ext (PrimeDivisor.eq_curve_of_specializes hd Q hQC)
    rw [hQ', Finsupp.add_apply, divisorOf_apply] at hQ
    exact hQ hP
  have h := I.dot_nonneg_of_nonneg hH hX hS hd (hM.add_divisorOf h0) (nonneg_add_divisorOf hφ h0)
    hC
  rwa [I.dot_add_divisorOf hH hX hS hd hM h0] at h

/-- A divisor `M` with no fixed component, a nonzero section and `M² = 0` is free. Let `E₁` be a member of `|M|` through a point `x`. Over the infinite field `k`, the sections of `M` are not the union of the finitely many proper subspaces `H⁰(M - P)` for the components `P` of `E₁`, so some member `E₂` shares no component with `E₁`. If `E₂` also passes through `x`, then a component `C` of `E₁` through `x` has `M · C = E₂ · C ≥ 1` by H6, so `0 = M² = M · E₁ ≥ E₁(C) (M · C) > 0`. From the named hypothesis H6, once the intersection number is symmetric on prime divisors. -/
theorem isFree_of_inter_self_eq_zero [IsAlgClosed k] (hH : IntersectionNumberBasics k)
    (hX : IsProjective X) (hS : X.IsSmooth) (hd : X.dim = 2)
    (hcart : ∀ D : Divisor ℤ X, IsCartier D) (hsymm : ∀ P Q : PrimeDivisor X,
      inter I (Divisor.toReal (Finsupp.single P 1)) (Divisor.toReal (Finsupp.single Q 1)) =
        inter I (Divisor.toReal (Finsupp.single Q 1)) (Divisor.toReal (Finsupp.single P 1)))
    {M : Divisor ℤ X}
    (hfix : ∀ P : PrimeDivisor X, ∃ φ ∈ sections M, φ ≠ 0 ∧ M P + ordAt φ P = 0)
    (hMM : inter I M.toReal M.toReal = 0) {φ₁ : FF X} (hφ₁ : φ₁ ∈ sections M) (hφ₁0 : φ₁ ≠ 0) :
    IsFree M := by
  classical
  have hnef := isNef_of_forall_exists_section I hH hX hS hd (hcart M) hfix
  refine ⟨hcart M, fun x => ?_⟩
  by_cases hx : x ∈ nonvanishing (M + divisorOf φ₁) Set.univ
  · exact ⟨φ₁, _, isDivOn_add_divisorOf_sub hφ₁0, nonneg_add_divisorOf hφ₁ hφ₁0, hx⟩
  obtain ⟨P, hPx, hP⟩ : ∃ P : PrimeDivisor X, P.1 ⤳ x ∧ (M + divisorOf φ₁) P ≠ 0 := by
    simpa [nonvanishing] using hx
  -- A section outside the subspaces `H⁰(M - Q)` for the components `Q` of `E₁`.
  let p : PrimeDivisor X → Submodule k (sections M) := fun Q =>
    (sections (M - Finsupp.single Q 1)).comap (sections M).subtype
  have hp : ∀ Q, p Q ≠ ⊤ := by
    intro Q hQ
    obtain ⟨φ, hφ, hφ0, hφQ⟩ := hfix Q
    have hmem : (⟨φ, hφ⟩ : sections M) ∈ p Q := by
      rw [hQ]
      exact Submodule.mem_top
    have hmem' : φ ∈ sections (M - Finsupp.single Q 1) := Submodule.mem_comap.mp hmem
    have h := (mem_sections_iff.mp hmem').resolve_left hφ0 Q
    rw [Finsupp.sub_apply, Finsupp.single_eq_same] at h
    omega
  have hcard : ((M + divisorOf φ₁).support.card : ℕ∞) < ENat.card k := by
    rw [ENat.card_eq_top_of_infinite]
    exact ENat.natCast_lt_top _
  obtain ⟨ψ, -, hψ⟩ := Set.exists_of_ssubset
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt _ p (fun Q => hp Q) hcard)
  simp only [Set.mem_iUnion, SetLike.mem_coe, not_exists] at hψ
  have hψ0 : (ψ : FF X) ≠ 0 := by
    intro h
    refine hψ P (Finsupp.mem_support_iff.mpr hP) ?_
    rw [show ψ = 0 from Subtype.ext h]
    exact zero_mem _
  -- The member `E₂` of `ψ` shares no component with `E₁`.
  have hE₂ : ∀ Q, (M + divisorOf φ₁) Q ≠ 0 → (M + divisorOf (ψ : FF X)) Q = 0 := by
    intro Q hQ
    have h := hψ Q (Finsupp.mem_support_iff.mpr hQ)
    change (ψ : FF X) ∉ sections (M - Finsupp.single Q 1) at h
    rw [mem_sections_iff] at h
    push Not at h
    obtain ⟨Q', hQ'⟩ := h.2
    have hM' := (mem_sections_iff.mp ψ.2).resolve_left hψ0 Q'
    rw [Finsupp.sub_apply, Finsupp.single_apply] at hQ'
    split_ifs at hQ' with hQQ
    · subst hQQ
      rw [Finsupp.add_apply, divisorOf_apply]
      omega
    · omega
  by_cases hx₂ : x ∈ nonvanishing (M + divisorOf (ψ : FF X)) Set.univ
  · exact ⟨ψ, _, isDivOn_add_divisorOf_sub hψ0, nonneg_add_divisorOf ψ.2 hψ0, hx₂⟩
  obtain ⟨Q, hQx, hQ⟩ : ∃ Q : PrimeDivisor X, Q.1 ⤳ x ∧ (M + divisorOf (ψ : FF X)) Q ≠ 0 := by
    simpa [nonvanishing] using hx₂
  -- The curve `P` meets `E₂` at `x`, and is not a component of `E₂`.
  have hP1 : height P.1 = 1 := (NormalVariety.coheight_eq_one_iff_height_eq_one hd).mp P.2
  have hCsupp : (⟨P.1, hP1⟩ : Curve X).1 ∉ (M + divisorOf (ψ : FF X)).supp := by
    rintro ⟨Q', hQ', hQ'C⟩
    have hQ'P : Q' = P := Subtype.ext (PrimeDivisor.eq_curve_of_specializes hd Q' hQ'C)
    exact hQ' (by rw [hQ'P]; exact hE₂ P hP)
  have h1 := I.one_le_dot_of_nonneg hH hX hS hd ((hcart M).add_divisorOf hψ0)
    (nonneg_add_divisorOf ψ.2 hψ0) hCsupp ⟨x, ⟨Q, hQ, hQx⟩, hPx⟩
  replace h1 := h1.trans_eq (I.dot_add_divisorOf hH hX hS hd (hcart M) hψ0 ⟨P.1, hP1⟩)
  have h2 := mul_dot_le_inter I hnef (nonneg_add_divisorOf hφ₁ hφ₁0) hP1
  rw [inter_eq_of_isPrincipal_sub I hH hX hS hd (fun _ => hcart _) hsymm _ (D' := M)
    ⟨φ₁, isDivOn_add_divisorOf_sub hφ₁0⟩, hMM] at h2
  have hE1 : (1 : ℝ) ≤ ((M + divisorOf φ₁) P : ℤ) := by
    have := Finsupp.le_def.mp (nonneg_add_divisorOf hφ₁ hφ₁0) P
    rw [Finsupp.zero_apply] at this
    exact_mod_cast (by omega : 1 ≤ (M + divisorOf φ₁) P)
  nlinarith

/-! ## The conic bundle case -/

/-- Let `L` be a divisor on a smooth projective surface with `L² = 0`, `H · L > 0` for an ample divisor `H`, and `K · L < 0`. Then `h⁰(n L) ≥ 2` for some `n`. Riemann-Roch gives `h⁰(n L) + h⁰(K - n L) ≥ χ - n (K · L) / 2`, and `h⁰(K - n L) = 0` once `H · (K - n L) < 0`. From the named hypotheses H1, H2, H3 and H6. -/
theorem exists_two_le_h0_nsmul [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k) (h6 : IntersectionNumberBasics k)
    (A : PairModel k) (hA : A.IsSmoothSurface) {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str)
    {L : Divisor ℤ A.X} (hLL : inter A.I L.toReal L.toReal = 0)
    (hHL : 0 < inter A.I H.toReal L.toReal)
    (hKL : inter A.I A.P.K.K.toReal L.toReal < 0) :
    ∃ n : ℕ, 2 ≤ h0 ((n : ℤ) • L) := by
  have hS := hA.1
  have hd := hA.2.1
  have hX := A.projective
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hS
  have hsingle : ∀ P : PrimeDivisor A.X, IsCartier (Finsupp.single P (1 : ℤ)) := fun P => hcart _
  have hsymm := (h3 A hA).1
  have hcomm : ∀ D E : Divisor ℝ A.X, inter A.I D E = inter A.I E D :=
    inter_comm_of_single A.I hsingle hsymm
  have hHn : IsNef A.I H.toReal := fun C => (hH.dot_pos h6 hX hS hd hcart A.I C).le
  obtain ⟨χ, hRR, -⟩ := h2 A hA
  set K := A.P.K.K with hK
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (inter A.I H.toReal K.toReal / inter A.I H.toReal L.toReal)
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt ((4 - 2 * χ) / -inter A.I K.toReal L.toReal)
  refine ⟨n₁ + n₂, ?_⟩
  set n := n₁ + n₂ with hn
  have hnn₁ : (n₁ : ℝ) ≤ n := by exact_mod_cast Nat.le_add_right n₁ n₂
  have hnn₂ : (n₂ : ℝ) ≤ n := by exact_mod_cast Nat.le_add_left n₂ n₁
  rw [div_lt_iff₀ hHL] at hn₁
  rw [div_lt_iff₀ (by linarith)] at hn₂
  have hneg : inter A.I H.toReal (K - (n : ℤ) • L).toReal < 0 := by
    rw [Divisor.toReal_sub, Divisor.toReal_zsmul, inter_sub_right, inter_smul_right,
      Int.cast_natCast]
    nlinarith
  have hK0 := h0_eq_zero_of_inter_neg A.I h6 hX hS hd hsingle hsymm hHn hneg
  have hR := hRR ((n : ℤ) • L)
  rw [hK0, Nat.cast_zero, add_zero, Divisor.toReal_sub, Divisor.toReal_zsmul, inter_sub_right,
    inter_smul_right, inter_smul_left A.I _ (hcart L).isRCartier_toReal,
    inter_smul_left A.I _ (hcart L).isRCartier_toReal, hLL, hcomm L.toReal K.toReal,
    Int.cast_natCast] at hR
  have : (2 : ℝ) < h0 ((n : ℤ) • L) := by nlinarith
  exact_mod_cast this.le

/-- The free divisor of the conic bundle case. Let `H` be an ample divisor on a smooth projective surface, and let `L` be a nef divisor with `L² = 0`, `H · L > 0` and `K · L < 0`. Then there is a free divisor `M` with `M² = 0` and `H · M > 0`, such that `M · C = 0` exactly when `L · C = 0`, and some curve `C₀` has `M · C₀ = 0`. Also `M` is nef and `h⁰(M) ≥ 2`. Take `M = n L - F`, where `h⁰(n L) ≥ 2` and `F` is the fixed part of `|n L|`. Then `L · M = 0`, so `M² ≤ 0` by the Hodge index theorem, and `M² ≥ 0` since `M` is nef. So `M² = 0`, `M` is free, and `M` is numerically a positive multiple of `L`. The curve `C₀` is a component of a nonzero member of `|M|`. From the named hypotheses H1, H2, H3 and H6. -/
theorem exists_isFree_of_conicBundle [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k) (h6 : IntersectionNumberBasics k)
    (A : PairModel k) (hA : A.IsSmoothSurface) {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str)
    {L : Divisor ℤ A.X} (hLn : IsNef A.I L.toReal) (hLL : inter A.I L.toReal L.toReal = 0)
    (hHL : 0 < inter A.I H.toReal L.toReal)
    (hKL : inter A.I A.P.K.K.toReal L.toReal < 0) :
    ∃ M : Divisor ℤ A.X, IsFree M ∧ inter A.I M.toReal M.toReal = 0 ∧
      0 < inter A.I H.toReal M.toReal ∧
      (∀ C : Curve A.X, A.I.dot M.toReal C = 0 ↔ A.I.dot L.toReal C = 0) ∧
      (∃ C₀ : Curve A.X, A.I.dot M.toReal C₀ = 0) ∧ IsNef A.I M.toReal ∧ 2 ≤ h0 M := by
  have hS := hA.1
  have hd := hA.2.1
  have hX := A.projective
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hS
  have hsingle : ∀ P : PrimeDivisor A.X, IsCartier (Finsupp.single P (1 : ℤ)) := fun P => hcart _
  have hsymm := (h3 A hA).1
  have hcomm : ∀ D E : Divisor ℝ A.X, inter A.I D E = inter A.I E D :=
    inter_comm_of_single A.I hsingle hsymm
  -- The fixed part of `|n L|`.
  obtain ⟨n, hn⟩ := exists_two_le_h0_nsmul h1 h2 h3 h6 A hA hH hLL hHL hKL
  have : FiniteDimensional k (sections ((n : ℤ) • L)) :=
    Module.finite_of_finrank_pos (by unfold h0 at hn; omega)
  obtain ⟨F, hF0, hsec, hfix⟩ := exists_fixedPart (N := (n : ℤ) • L) (by omega)
  set M := (n : ℤ) • L - F with hM
  have hM2 : 2 ≤ h0 M := by
    unfold h0
    rw [hsec]
    exact hn
  have : FiniteDimensional k (sections M) :=
    Module.finite_of_finrank_pos (by unfold h0 at hM2; omega)
  obtain ⟨φ, hφ0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp
    (show 0 < Module.finrank k (sections M) by unfold h0 at hM2; omega)
  have hφ0' : (φ : FF A.X) ≠ 0 := fun h => hφ0 (Subtype.ext h)
  set E := M + divisorOf (φ : FF A.X) with hE
  have hE0 : 0 ≤ E := nonneg_add_divisorOf φ.2 hφ0'
  have hEM : ∀ G : Divisor ℝ A.X, inter A.I G E.toReal = inter A.I G M.toReal := fun G =>
    inter_eq_of_isPrincipal_sub A.I h6 hX hS hd hsingle hsymm G
      ⟨φ, isDivOn_add_divisorOf_sub hφ0'⟩
  have hnef := isNef_of_forall_exists_section A.I h6 hX hS hd (hcart M) hfix
  -- `L · M = 0`.
  have hLM : inter A.I L.toReal M.toReal = 0 := by
    have hLF := inter_nonneg_of_isNef A.I hLn (Divisor.toReal_nonneg hF0)
    have hLE := inter_nonneg_of_isNef A.I hLn (Divisor.toReal_nonneg hE0)
    have hLM' : inter A.I L.toReal M.toReal = -inter A.I L.toReal F.toReal := by
      rw [hM, Divisor.toReal_sub, Divisor.toReal_zsmul, inter_sub_right, inter_smul_right, hLL]
      ring
    rw [hEM] at hLE
    linarith
  -- `M² = 0`.
  obtain ⟨hMM0, hprop⟩ := inter_self_nonpos_of_isotropic h1 h2 h3 h6 A hA hH hLL hHL hLM
  have hMM : inter A.I M.toReal M.toReal = 0 := by
    have := inter_nonneg_of_isNef A.I hnef (Divisor.toReal_nonneg hE0)
    rw [hEM] at this
    linarith
  -- The member `E` is not zero, since `h⁰(M) ≥ 2`.
  have hEne : E ≠ 0 := by
    intro hE0'
    have hP : IsPrincipal (E - M) := ⟨φ, isDivOn_add_divisorOf_sub hφ0'⟩
    rw [hE0'] at hP
    have := h0_eq_of_isPrincipal_sub hP
    rw [h0_zero_eq_one hX.1] at this
    omega
  have hEne' : E.toReal ≠ 0 := by
    intro h
    refine hEne (Finsupp.ext fun P => ?_)
    have := congrArg (· P) h
    simpa [Divisor.toReal_apply] using this
  have hHM : 0 < inter A.I H.toReal M.toReal := by
    rw [← hEM]
    exact inter_pos_of_dot_pos A.I hd (fun C => hH.dot_pos h6 hX hS hd hcart A.I C)
      (Divisor.toReal_nonneg hE0) hEne'
  refine ⟨M, isFree_of_inter_self_eq_zero A.I h6 hX hS hd hcart hsymm hfix hMM φ.2 hφ0', hMM, hHM,
    fun C => ?_, ?_, hnef, hM2⟩
  · -- `M` is numerically `(H · M / H · L) L`.
    have hPC := hprop hMM
      (Divisor.toReal (Finsupp.single ((A.X.primeDivisorEquivCurve hd).symm C) 1))
    have hdot : ∀ D : Divisor ℤ A.X, inter A.I
        (Divisor.toReal (Finsupp.single ((A.X.primeDivisorEquivCurve hd).symm C) 1)) D.toReal =
        A.I.dot D.toReal C := fun D => by
      rw [hcomm, Divisor.toReal_single, Int.cast_one,
        inter_single_one_right A.I _ (P := (A.X.primeDivisorEquivCurve hd).symm C) C.2]
      rfl
    rw [hdot, hdot] at hPC
    constructor
    · intro h
      rw [h, zero_mul] at hPC
      exact (mul_eq_zero.mp hPC.symm).resolve_left hHM.ne'
    · intro h
      rw [h, mul_zero] at hPC
      exact (mul_eq_zero.mp hPC).resolve_right hHL.ne'
  · -- A component of `E`.
    obtain ⟨P, hP⟩ := Finsupp.support_nonempty_iff.mpr hEne
    have hP1 : height P.1 = 1 := (NormalVariety.coheight_eq_one_iff_height_eq_one hd).mp P.2
    refine ⟨⟨P.1, hP1⟩, ?_⟩
    have hle := mul_dot_le_inter A.I hnef hE0 hP1
    rw [hEM, hMM] at hle
    have hge := hnef ⟨P.1, hP1⟩
    have hEP : (1 : ℝ) ≤ (E P : ℤ) := by
      have h0 := Finsupp.le_def.mp hE0 P
      rw [Finsupp.zero_apply] at h0
      have := Finsupp.mem_support_iff.mp hP
      exact_mod_cast (by omega : 1 ≤ E P)
    exact le_antisymm (by nlinarith) hge

end Surface

end MinimalModel
