/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Valuation.LocalSubring
import MinimalModel.ForMathlib.ValuativeCentre
import MinimalModel.Surface.IntersectionForm

/-!
# The Hodge index theorem

Let `X` be a smooth projective surface over an algebraically closed field `k`, and let `H` be an ample divisor of `X`. The Hodge index theorem (Hartshorne V.1.9) says that each divisor `D` with `H · D = 0` has `D² ≤ 0`. This file proves it from the named hypotheses H1, H2, H3 and H6 (`MinimalModel.Surface.hodge_index`).

The proof has four steps.

* No curve of a proper variety lies in an affine open set together with all its closed points (`MinimalModel.isClosed_singleton_of_forall_specializes_mem`). Let `c` be a point that is not closed and whose closure lies in the affine open set `U`. Take a closed point `q` in the closure of `c`, and a function `g` on `U` that does not vanish at `c` but vanishes at `q`. Its value at `c` is not a constant of `k`, so it is not integral over `k`. A valuation ring of `κ(c)` that contains `k` but not this value has a centre on the closure of `c`, by the valuative criterion. The centre lies in `U`, where `g` is regular, a contradiction.
* An ample divisor `H` meets each curve `C` positively (`MinimalModel.IsRelAmple.dot_pos`). A multiple `m H` is linearly equivalent to an effective divisor `E` whose complement of the support is an affine open set that contains `C`. If the closure of `C` meets the support of `E`, then `m H · C = E · C ≥ 1` by H6. Otherwise the closure of `C` lies in the affine open set, which contradicts the first step. So `H · E > 0` for each nonzero effective divisor `E` (`MinimalModel.Surface.inter_pos_of_dot_pos`), and `H² > 0` (`MinimalModel.Surface.inter_self_pos_of_isRelAmple`).
* An effective divisor `E` becomes nef after adding a multiple of `H` (`MinimalModel.Surface.exists_isNef_add_nsmul`). The curves outside the support of `E` meet `E` nonnegatively by H6, and only finitely many curves lie in the support.
* The proof of Hartshorne V.1.9. Let `H · D = 0` and `D² > 0`. Riemann-Roch with Serre vanishing (part 2 of H2) shows that `D + n H` has a section for a large `n`, so by the third step `L = D + n H` is nef for a large `n`, with `L · D = D²`. For a large `j`, `L · (K - j D) < 0`, so `h⁰(K - j D) = 0`, and Riemann-Roch (part 1 of H2) shows that `j D` has a section. It gives an effective divisor `E ∼ j D`. Then `H · E = j H · D = 0`, so `E = 0` by the second step, and `j D` is principal. So `D² = 0`, a contradiction.

This is step E1 of milestone S5.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

/-! ## Closed curves in affine open sets -/

/-- Over an algebraically closed field `k`, an element of a field extension that is integral over `k` is in `k`. -/
theorem exists_algebraMap_eq_of_isIntegral {K : Type*} [IsAlgClosed k] [Field K] [Algebra k K]
    {x : K} (hx : IsIntegral k x) : ∃ a : k, algebraMap k K a = x := by
  have hq : (minpoly k x).leadingCoeff = 1 := minpoly.monic hx
  have h : (minpoly k x).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx)
  have h2 : Polynomial.aeval x (minpoly k x) = 0 := minpoly.aeval k x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one h, hq, Polynomial.C_1, one_mul,
    Polynomial.aeval_add, Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at h2
  exact ⟨-(minpoly k x).coeff 0, by rw [map_neg]; exact h2.symm⟩

/-- Let `X` be universally closed over an algebraically closed field `k`, for example proper. Let `U` be an affine open set and `c` a point such that each point of the closure of `c` lies in `U`. Then `c` is a closed point. So no curve of a proper variety lies in an affine open set together with all its closed points. -/
theorem isClosed_singleton_of_forall_specializes_mem [IsAlgClosed k] [UniversallyClosed X.str]
    {U : X.toScheme.Opens} (hU : IsAffineOpen U) {c : X.toScheme}
    (hc : ∀ p : X.toScheme, c ⤳ p → p ∈ U) : IsClosed ({c} : Set X.toScheme) := by
  by_contra hnc
  obtain ⟨q, hqc, hq⟩ := isClosed_closure.exists_closed_singleton
    (⟨c, subset_closure rfl⟩ : (closure ({c} : Set X.toScheme)).Nonempty)
  have hcq : c ⤳ q := specializes_iff_mem_closure.mpr hqc
  have hne : c ≠ q := fun h => hnc (h ▸ hq)
  let V : X.toScheme.Opens := ⟨{q}ᶜ, hq.isOpen_compl⟩
  have hcU : c ∈ U := hc c specializes_rfl
  have hqU : q ∈ U := hc q hcq
  obtain ⟨g, hgV, hcg⟩ := hU.exists_basicOpen_le (V := V) ⟨c, hne⟩ hcU
  have hqg : q ∉ X.toScheme.basicOpen g := fun h => hgV h rfl
  rw [Scheme.mem_basicOpen _ _ c hcU] at hcg
  let : Algebra k (X.toScheme.residueField c) := (X.toResidueField c).toAlgebra
  -- The value of `g` at `c` is not a constant.
  have hnot : X.toScheme.residue c (X.toScheme.presheaf.germ U c hcU g) ∉
      (integralClosure k (X.toScheme.residueField c)).toSubring := by
    intro hint
    obtain ⟨a, ha⟩ := exists_algebraMap_eq_of_isIntegral (k := k) hint
    let s : Γ(X.toScheme, U) := X.toScheme.presheaf.map (homOfLE le_top).op (X.toΓ a)
    have hs : ∀ p (hp : p ∈ U), X.toScheme.presheaf.germ U p hp s =
        X.toScheme.presheaf.germ ⊤ p trivial (X.toΓ a) := fun p hp =>
      X.toScheme.presheaf.germ_res_apply _ _ _ _
    have h1 : q ∉ X.toScheme.basicOpen (g - s) := by
      intro hq'
      have hc' : c ∈ X.toScheme.basicOpen (g - s) :=
        hcq.mem_open (X.toScheme.basicOpen (g - s)).isOpen hq'
      rw [Scheme.mem_basicOpen _ _ c hcU] at hc'
      refine (hc'.map (X.toScheme.residue c).hom).ne_zero ?_
      change X.toScheme.residue c (X.toScheme.presheaf.germ U c hcU (g - s)) = 0
      rw [map_sub, map_sub, hs c hcU, ← ha, sub_eq_zero]
      rfl
    rw [Scheme.mem_basicOpen _ _ q hqU] at h1 hqg
    have hsq : ¬ IsUnit (X.toScheme.presheaf.germ U q hqU s) := by
      have m1 := (IsLocalRing.mem_maximalIdeal _).mpr hqg
      have m2 := (IsLocalRing.mem_maximalIdeal _).mpr h1
      have m3 := sub_mem m1 m2
      rw [← map_sub, sub_sub_cancel] at m3
      exact m3
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at ha
      exact (hcg.map (X.toScheme.residue c).hom).ne_zero ha.symm
    exact hsq (by rw [hs q hqU]; exact ((Ne.isUnit ha0).map X.toΓ).map _)
  obtain ⟨W, hRW, hgW⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hnot
  have hf : ValuativeCriterion.Existence X.str := by
    have h : UniversallyClosed X.str := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  obtain ⟨p, hp, hv, -⟩ := Scheme.exists_specializes_valuation_le_one X.str hf c W.valuation
    fun r => by
      change W.valuation (algebraMap k (X.toScheme.residueField c) r) ≤ 1
      rw [ValuationSubring.valuation_le_one_iff]
      exact hRW (show algebraMap k _ r ∈ integralClosure k _ from isIntegral_algebraMap)
  have hle := hv (X.toScheme.presheaf.germ U p (hc p hp) g)
  rw [CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes_apply,
    ValuationSubring.valuation_le_one_iff] at hle
  exact hgW hle

/-! ## Ample divisors are positive on curves -/

/-- With H6, an ample divisor `H` on a smooth projective surface over an algebraically closed field meets each curve positively, once each divisor is Cartier. -/
theorem IsRelAmple.dot_pos [IsAlgClosed k] (hH : IntersectionNumberBasics k) (hX : IsProjective X)
    (hS : X.IsSmooth) (hd : X.dim = 2) (hcart : ∀ D : Divisor ℤ X, IsCartier D)
    (I : IntersectionData X) {H : Divisor ℤ X} (hA : IsRelAmple H X.str) (C : Curve X) :
    0 < I.dot H.toReal C := by
  have := hX.1
  obtain ⟨m, hm, φ, E, hdiv, hE0, hCE, U, hU, hUE⟩ := (hA.2 ⊤ (isAffineOpen_top _)).2 C.1 trivial
  have hEle : 0 ≤ E := Finsupp.le_def.mpr fun P => hE0 P trivial
  have hprin : IsPrincipal (E - (m : ℤ) • H) := ⟨φ, hdiv.1, fun P _ => hdiv.2 P trivial⟩
  have hdot : I.dot E.toReal C = m * I.dot H.toReal C := by
    rw [I.dot_eq_of_isPrincipal_sub hH hX hS hd (hcart _) hprin, Divisor.toReal_zsmul,
      I.dot_smul _ _ (hcart H).isRCartier_toReal, Int.cast_natCast]
  have hCnot : C.1 ∉ E.supp := by
    rintro ⟨P, hP, hPC⟩
    exact hP (hCE.2 P hPC)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases hp : ∃ p ∈ E.supp, C.1 ⤳ p
  · have h1 := I.one_le_dot_of_nonneg hH hX hS hd (hcart E) hEle hCnot hp
    rw [hdot] at h1
    by_contra hneg
    push Not at hneg
    nlinarith
  · exfalso
    push Not at hp
    have hcl := isClosed_singleton_of_forall_specializes_mem hU (c := C.1) fun p hp' => by
      change p ∈ (U : Set X.toScheme)
      rw [hUE]
      exact ⟨trivial, fun P hP => by
        by_contra h
        exact hp p ⟨P, h, hP⟩ hp'⟩
    rw [Scheme.isClosed_singleton_iff_height_eq_zero, C.2] at hcl
    exact one_ne_zero hcl

/-! ## Sections and effective divisors -/

/-- The map from integral divisors to `ℝ`-divisors is injective. -/
theorem Divisor.toReal_injective :
    Function.Injective (Divisor.toReal : Divisor ℤ X → Divisor ℝ X) := fun D D' h =>
  Finsupp.ext fun P => by
    have := congrArg (fun F : Divisor ℝ X => F P) h
    simpa [Divisor.toReal_apply] using this

/-- A divisor `D` with `h⁰(D) > 0` has a nonzero section `φ`, so `D + div φ` is effective. -/
theorem exists_nonneg_add_divisorOf_of_h0_pos {D : Divisor ℤ X} (h : 0 < h0 D) :
    ∃ φ : FF X, φ ≠ 0 ∧ 0 ≤ D + divisorOf φ := by
  by_contra hne
  push Not at hne
  have hbot : sections D = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro φ hφ
    by_contra h0
    rcases mem_sections_iff.mp hφ with h' | h'
    · exact h0 h'
    · refine hne φ h0 (Finsupp.le_def.mpr fun P => ?_)
      simpa using h' P
  unfold h0 at h
  rw [hbot, finrank_bot] at h
  exact lt_irrefl _ h

namespace Surface

variable (I : IntersectionData X)

/-- Let `H` meet each curve positively on a surface. Then `H · E > 0` for each nonzero effective `ℝ`-divisor `E`. -/
theorem inter_pos_of_dot_pos (hd : X.dim = 2) {H : Divisor ℝ X} (hH : ∀ C, 0 < I.dot H C)
    {E : Divisor ℝ X} (hE : 0 ≤ E) (hne : E ≠ 0) : 0 < inter I H E := by
  unfold inter Finsupp.sum
  refine Finset.sum_pos (fun P hP => ?_) (Finsupp.support_nonempty_iff.mpr hne)
  have hP1 : height P.1 = 1 := (NormalVariety.coheight_eq_one_iff_height_eq_one hd).mp P.2
  have hEP : 0 ≤ E P := by simpa using Finsupp.le_def.mp hE P
  dsimp only
  split_ifs
  exact mul_pos (lt_of_le_of_ne hEP (Finsupp.mem_support_iff.mp hP).symm) (hH _)

/-- Linearly equivalent divisors have the same intersection number with each `ℝ`-divisor, once the intersection number is symmetric on prime divisors and each prime divisor is Cartier. -/
theorem inter_eq_of_isPrincipal_sub
    [IsAlgClosed k] (hH : IntersectionNumberBasics k) (hX : IsProjective X) (hS : X.IsSmooth)
    (hd : X.dim = 2)
    (h : ∀ P : PrimeDivisor X, IsCartier (Finsupp.single P (1 : ℤ)))
    (hsymm : ∀ P Q : PrimeDivisor X,
      inter I (Divisor.toReal (Finsupp.single P 1)) (Divisor.toReal (Finsupp.single Q 1)) =
        inter I (Divisor.toReal (Finsupp.single Q 1)) (Divisor.toReal (Finsupp.single P 1)))
    (F : Divisor ℝ X) {D D' : Divisor ℤ X} (hP : IsPrincipal (D - D')) :
    inter I F D.toReal = inter I F D'.toReal := by
  obtain ⟨f, hf⟩ := hP
  obtain ⟨hf0, hDf⟩ := isDivOn_univ_iff.mp hf
  rw [show D = D' + divisorOf f by rw [← hDf, add_sub_cancel], Divisor.toReal_add,
    inter_add_right, inter_divisorOf_right I hH hX hS hd h hsymm F hf0, add_zero]

/-- With H6, an ample divisor `H` on a smooth projective surface has `H² > 0`, once each divisor is Cartier, the intersection number is symmetric on prime divisors, and the surface has a curve. -/
theorem inter_self_pos_of_isRelAmple
    [IsAlgClosed k] (hH : IntersectionNumberBasics k) (hX : IsProjective X) (hS : X.IsSmooth)
    (hd : X.dim = 2) (hcart : ∀ D : Divisor ℤ X, IsCartier D)
    (hsymm : ∀ P Q : PrimeDivisor X,
      inter I (Divisor.toReal (Finsupp.single P 1)) (Divisor.toReal (Finsupp.single Q 1)) =
        inter I (Divisor.toReal (Finsupp.single Q 1)) (Divisor.toReal (Finsupp.single P 1)))
    {H : Divisor ℤ X} (hA : IsRelAmple H X.str) (C : Curve X) :
    0 < inter I H.toReal H.toReal := by
  obtain ⟨m, hm, φ, E, hdiv, hE0, -⟩ := (hA.2 ⊤ (isAffineOpen_top _)).2 C.1 trivial
  have hEle : 0 ≤ E := Finsupp.le_def.mpr fun P => hE0 P trivial
  have hprin : IsPrincipal (E - (m : ℤ) • H) := ⟨φ, hdiv.1, fun P _ => hdiv.2 P trivial⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos := hA.dot_pos hH hX hS hd hcart I
  by_cases hE : E = 0
  · exfalso
    have h1 := I.dot_eq_of_isPrincipal_sub hH hX hS hd (hcart _) hprin C
    rw [hE, Divisor.toReal_zero, dot_zero, Divisor.toReal_zsmul,
      I.dot_smul _ _ (hcart H).isRCartier_toReal, Int.cast_natCast] at h1
    have := hpos C
    nlinarith
  · have h1 := inter_pos_of_dot_pos I hd hpos (Divisor.toReal_nonneg hEle)
      (fun h => hE (Divisor.toReal_injective (h.trans Divisor.toReal_zero.symm)))
    rw [inter_eq_of_isPrincipal_sub I hH hX hS hd (fun P => hcart _) hsymm _ hprin,
      Divisor.toReal_zsmul, inter_smul_right, Int.cast_natCast] at h1
    exact pos_of_mul_pos_right h1 hm'.le

/-- With H6, adding a large multiple of an ample divisor `H` to an effective divisor `E` gives a nef divisor, on a smooth projective surface where each divisor is Cartier. The curves outside the support of `E` meet `E` nonnegatively, and only finitely many curves lie in the support. -/
theorem exists_isNef_add_nsmul
    [IsAlgClosed k] (hH : IntersectionNumberBasics k) (hX : IsProjective X) (hS : X.IsSmooth)
    (hd : X.dim = 2) (hcart : ∀ D : Divisor ℤ X, IsCartier D)
    {H : Divisor ℤ X} (hA : IsRelAmple H X.str) {E : Divisor ℤ X} (hE : 0 ≤ E) :
    ∃ N : ℕ, IsNef I (E + (N : ℤ) • H).toReal := by
  have hpos := hA.dot_pos hH hX hS hd hcart I
  let e := X.primeDivisorEquivCurve hd
  let f : PrimeDivisor X → ℝ := fun P => |I.dot E.toReal (e P) / I.dot H.toReal (e P)|
  obtain ⟨N, hN⟩ := exists_nat_ge (∑ P ∈ E.support, f P)
  refine ⟨N, fun C => ?_⟩
  have hdot : I.dot (E + (N : ℤ) • H).toReal C = I.dot E.toReal C + N * I.dot H.toReal C := by
    rw [Divisor.toReal_add, I.dot_add _ _ (hcart E).isRCartier_toReal
      ((hcart _).isRCartier_toReal) C, Divisor.toReal_zsmul,
      I.dot_smul _ _ (hcart H).isRCartier_toReal, Int.cast_natCast]
  rw [hdot]
  have hHC := hpos C
  set P := e.symm C with hP
  have hPC : e P = C := e.apply_symm_apply C
  by_cases hmem : P ∈ E.support
  · have h1 : f P ≤ N :=
      (Finset.single_le_sum (fun Q _ => abs_nonneg _) hmem).trans hN
    have h2 : -I.dot E.toReal C / I.dot H.toReal C ≤ N := by
      refine le_trans ?_ h1
      show _ ≤ |I.dot E.toReal (e P) / I.dot H.toReal (e P)|
      rw [hPC, neg_div]
      exact neg_le_abs _
    rw [div_le_iff₀ hHC] at h2
    linarith
  · have hEP : E P = 0 := Finsupp.notMem_support_iff.mp hmem
    have hCnot : C.1 ∉ E.supp := by
      rintro ⟨Q, hQ, hQC⟩
      have hQP : Q = P := Subtype.ext ((PrimeDivisor.eq_curve_of_specializes hd Q hQC).trans
        (congrArg Subtype.val hPC).symm)
      exact hQ (hQP ▸ hEP)
    have h1 := I.dot_nonneg_of_nonneg hH hX hS hd (hcart E) hE hCnot
    have h2 : (0 : ℝ) ≤ N := N.cast_nonneg
    nlinarith

/-- With H6, a divisor `D` with a nonzero section becomes nef after adding a large multiple of an ample divisor `H`, on a smooth projective surface where each divisor is Cartier. -/
theorem exists_isNef_add_nsmul_of_h0_pos
    [IsAlgClosed k] (hH : IntersectionNumberBasics k) (hX : IsProjective X) (hS : X.IsSmooth)
    (hd : X.dim = 2) (hcart : ∀ D : Divisor ℤ X, IsCartier D)
    {H : Divisor ℤ X} (hA : IsRelAmple H X.str) {D : Divisor ℤ X} (hD : 0 < h0 D) :
    ∃ N : ℕ, IsNef I (D + (N : ℤ) • H).toReal := by
  obtain ⟨φ, hφ, hE⟩ := exists_nonneg_add_divisorOf_of_h0_pos hD
  obtain ⟨N, hN⟩ := exists_isNef_add_nsmul I hH hX hS hd hcart hA hE
  refine ⟨N, fun C => ?_⟩
  have hprin : IsPrincipal (D + divisorOf φ + (N : ℤ) • H - (D + (N : ℤ) • H)) := by
    rw [show D + divisorOf φ + (N : ℤ) • H - (D + (N : ℤ) • H) = divisorOf φ by abel]
    exact isPrincipal_divisorOf hφ
  rw [← I.dot_eq_of_isPrincipal_sub hH hX hS hd (hcart _) hprin C]
  exact hN C

end Surface

/-! ## The Hodge index theorem -/

/-- Let `a > 0`. Then `a n² + b n + c > 0` for some natural number `n ≥ n₀`. -/
theorem exists_nat_quadratic_pos {a : ℝ} (ha : 0 < a) (b c : ℝ) (n₀ : ℕ) :
    ∃ n : ℕ, n₀ ≤ n ∧ 0 < a * n ^ 2 + b * n + c := by
  obtain ⟨m, hm⟩ := exists_nat_ge ((|b| + |c| + 1) / a)
  refine ⟨max n₀ m + 1, Nat.le_succ_of_le (le_max_left _ _), ?_⟩
  have hn1 : (1 : ℝ) ≤ ((max n₀ m + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hnm : (m : ℝ) ≤ ((max n₀ m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (le_max_right n₀ m).trans (Nat.le_succ _)
  set n : ℝ := ((max n₀ m + 1 : ℕ) : ℝ)
  rw [div_le_iff₀ ha] at hm
  have h1 : |b| + |c| + 1 ≤ a * n := by nlinarith
  have h2 : n * (|b| + |c| + 1) ≤ a * n ^ 2 := by nlinarith
  have h3 : 0 ≤ n * (b + |b|) := mul_nonneg (by linarith) (by linarith [neg_abs_le b])
  have h4 : 0 ≤ (n - 1) * |c| := mul_nonneg (by linarith) (abs_nonneg c)
  nlinarith [neg_abs_le c]

namespace Surface

/-- The Hodge index theorem (Hartshorne V.1.9), from the named hypotheses H1, H2, H3 and H6. Let `X` be a smooth projective surface over an algebraically closed field, `H` an ample divisor and `D` a divisor with `H · D = 0`. Then `D² ≤ 0`. -/
theorem hodge_index [IsAlgClosed k] (h1 : RegularSurfacePoints k) (h2 : SurfaceRiemannRoch k)
    (h3 : SurfaceIntersectionForm k) (h6 : IntersectionNumberBasics k) (A : PairModel k)
    (hA : A.IsSmoothSurface) {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str) {D : Divisor ℤ A.X}
    (hHD : inter A.I H.toReal D.toReal = 0) : inter A.I D.toReal D.toReal ≤ 0 := by
  have hS := hA.1
  have hd := hA.2.1
  have hX := A.projective
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hS
  have hsingle : ∀ P : PrimeDivisor A.X, IsCartier (Finsupp.single P (1 : ℤ)) := fun P => hcart _
  have hsymm := (h3 A hA).1
  have hR := isRCartier_of_forall_isCartier_single hsingle
  have hadd : ∀ D D' E : Divisor ℝ A.X, inter A.I (D + D') E = inter A.I D E + inter A.I D' E :=
    fun D D' E => inter_add_left A.I (hR D) (hR D') E
  have hsmul : ∀ (r : ℝ) (D E : Divisor ℝ A.X), inter A.I (r • D) E = r * inter A.I D E :=
    fun r D E => inter_smul_left A.I r (hR D) E
  have hDH : inter A.I D.toReal H.toReal = 0 := by
    rw [inter_comm_of_single A.I hsingle hsymm]
    exact hHD
  obtain ⟨χ, hRR1, hRR2⟩ := h2 A hA
  by_contra hneg
  push Not at hneg
  -- `D ≠ 0`, so the surface has a curve, and `H² > 0`.
  have hD0 : D ≠ 0 := by
    rintro rfl
    rw [Divisor.toReal_zero, inter_zero_left] at hneg
    exact lt_irrefl _ hneg
  obtain ⟨P, -⟩ := Finsupp.support_nonempty_iff.mpr hD0
  have hHH := inter_self_pos_of_isRelAmple A.I h6 hX hS hd hcart hsymm hH
    (A.X.primeDivisorEquivCurve hd P)
  -- Step 1: `D + n H` has a section for a large `n`.
  obtain ⟨n₀, hn₀⟩ := hRR2 H hH D
  obtain ⟨n, hn, hQ⟩ := exists_nat_quadratic_pos (half_pos hHH)
    (-inter A.I H.toReal A.P.K.K.toReal / 2)
    (χ + (inter A.I D.toReal D.toReal - inter A.I D.toReal A.P.K.K.toReal) / 2) n₀
  have hexp : inter A.I (D + (n : ℤ) • H).toReal (D + (n : ℤ) • H - A.P.K.K).toReal =
      inter A.I D.toReal D.toReal - inter A.I D.toReal A.P.K.K.toReal +
        n ^ 2 * inter A.I H.toReal H.toReal - n * inter A.I H.toReal A.P.K.K.toReal := by
    simp only [Divisor.toReal_add, Divisor.toReal_sub, Divisor.toReal_zsmul, Int.cast_natCast,
      inter_add_right, inter_sub_right, inter_smul_right, hadd, hsmul, hHD, hDH]
    ring
  have hpos1 : 0 < h0 (D + (n : ℤ) • H) := by
    have h := hn₀ n hn
    rw [hexp] at h
    have h' : (0 : ℝ) < h0 (D + (n : ℤ) • H) := by
      rw [h]
      linarith
    exact_mod_cast h'
  -- `L = D + n H + N H` is nef, and `L · D = D²`.
  obtain ⟨N, hN⟩ := exists_isNef_add_nsmul_of_h0_pos A.I h6 hX hS hd hcart hH hpos1
  have hLD : inter A.I (D + (n : ℤ) • H + (N : ℤ) • H).toReal D.toReal =
      inter A.I D.toReal D.toReal := by
    simp only [Divisor.toReal_add, Divisor.toReal_zsmul, hadd, hsmul, hHD]
    ring
  -- Step 2: for a large `j`, `h⁰(K - j D) = 0` and `j D` has a section.
  obtain ⟨j₀, hj₀⟩ := exists_nat_gt
    (inter A.I (D + (n : ℤ) • H + (N : ℤ) • H).toReal A.P.K.K.toReal /
      inter A.I D.toReal D.toReal)
  obtain ⟨j, hj, hQj⟩ := exists_nat_quadratic_pos (half_pos hneg)
    (-inter A.I D.toReal A.P.K.K.toReal / 2) χ (max 1 j₀)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (le_max_left _ _).trans hj
  have hjj₀ : (j₀ : ℝ) ≤ j := by exact_mod_cast (le_max_right _ _).trans hj
  have hKj : h0 (A.P.K.K - (j : ℤ) • D) = 0 := by
    refine h0_eq_zero_of_inter_neg A.I h6 hX hS hd hsingle hsymm hN ?_
    rw [Divisor.toReal_sub, Divisor.toReal_zsmul, inter_sub_right, inter_smul_right, hLD,
      Int.cast_natCast]
    rw [div_lt_iff₀ hneg] at hj₀
    nlinarith [mul_le_mul_of_nonneg_right hjj₀ hneg.le]
  have hjD : 0 < h0 ((j : ℤ) • D) := by
    have h := hRR1 ((j : ℤ) • D)
    have hexp2 : inter A.I ((j : ℤ) • D).toReal ((j : ℤ) • D - A.P.K.K).toReal =
        j ^ 2 * inter A.I D.toReal D.toReal - j * inter A.I D.toReal A.P.K.K.toReal := by
      simp only [Divisor.toReal_sub, Divisor.toReal_zsmul, Int.cast_natCast, inter_sub_right,
        inter_smul_right, hsmul]
      ring
    rw [hexp2, hKj, Nat.cast_zero, add_zero] at h
    have h' : (0 : ℝ) < h0 ((j : ℤ) • D) := by linarith
    exact_mod_cast h'
  -- Step 3: the effective divisor `E ∼ j D` meets `H` with `H · E = 0`, so `E = 0`.
  obtain ⟨φ, hφ, hE⟩ := exists_nonneg_add_divisorOf_of_h0_pos hjD
  have hHE : inter A.I H.toReal ((j : ℤ) • D + divisorOf φ).toReal = 0 := by
    rw [Divisor.toReal_add, inter_add_right,
      inter_divisorOf_right A.I h6 hX hS hd hsingle hsymm _ hφ, Divisor.toReal_zsmul,
      inter_smul_right, hHD, mul_zero, add_zero]
  by_cases hE0 : (j : ℤ) • D + divisorOf φ = 0
  · -- Then `j D` is principal, so `j² D² = 0`.
    have hjDeq : (j : ℤ) • D - 0 = -divisorOf φ := by
      rw [sub_zero]
      exact eq_neg_of_add_eq_zero_left hE0
    have hprin : IsPrincipal ((j : ℤ) • D - 0) := by
      rw [hjDeq]
      exact ⟨φ⁻¹, inv_ne_zero hφ, fun Q _ => by
        rw [Finsupp.neg_apply, divisorOf_apply, ordAt_inv hφ]⟩
    have h' := inter_eq_of_isPrincipal_sub A.I h6 hX hS hd hsingle hsymm
      ((j : ℤ) • D).toReal hprin
    rw [Divisor.toReal_zero, inter_zero_right, Divisor.toReal_zsmul, inter_smul_right, hsmul,
      Int.cast_natCast] at h'
    have : (0 : ℝ) < j * (j * inter A.I D.toReal D.toReal) :=
      mul_pos (by linarith) (mul_pos (by linarith) hneg)
    linarith
  · have hpos := inter_pos_of_dot_pos A.I hd (hH.dot_pos h6 hX hS hd hcart A.I)
      (Divisor.toReal_nonneg hE)
      (fun h => hE0 (Divisor.toReal_injective (h.trans Divisor.toReal_zero.symm)))
    linarith

end Surface

end MinimalModel
