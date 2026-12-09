/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.ValuativeCentre
import MinimalModel.Surface.IntersectionForm
import MinimalModel.Surface.RationalCurve

/-!
# An ample divisor meets each curve positively

Let `X` be a projective normal variety over an algebraically closed field `k`. This file proves that an ample divisor has positive intersection number with each curve. This is used in step 1 of the proof of Castelnuovo's theorem (Hartshorne, Algebraic Geometry, Theorem V.5.7).

* The closure of a curve of `X` is not contained in an affine open set (`MinimalModel.Curve.not_closure_subset_affine`). Let `c` be the point of the curve and `p ≠ c` a point of its closure. Pick a function `r` on the affine open set that vanishes at `p` and not at `c`. Its value `t` at `c` is not a constant, since a constant that vanishes at `p` is zero. So `t` is not integral over `k`, and some valuation ring of `κ(c)` that contains `k` does not contain `t`. Since `X` is proper, this valuation has a centre on the closure of `c` (`AlgebraicGeometry.Scheme.exists_specializes_valuation_le_one`). The function `r` is regular at the centre, a contradiction.
* An ample divisor `A` has `A · C > 0` for each curve `C` (`MinimalModel.IntersectionData.dot_pos_of_isRelAmple`). Some multiple `m A` is linearly equivalent to an effective divisor `E` whose support misses the point of `C` and whose complement is affine. By the first point, the closure of `C` meets the support of `E`, so `m (A · C) = E · C ≥ 1` by H6.
* An ample divisor `A` has `A · A > 0` (`MinimalModel.Surface.inter_self_pos_of_isRelAmple`).

This is step D2, part 2, of milestone S5.
-/

universe u

open AlgebraicGeometry CategoryTheory Order Polynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

attribute [local instance] NormalVariety.residueFieldAlgebra

/-! ## No complete curve in an affine open set -/

/-- The closure of the point of a curve contains a point other than the curve. -/
theorem Curve.exists_specializes_ne (C : Curve X) : ∃ p : X.toScheme, C.1 ⤳ p ∧ p ≠ C.1 := by
  obtain ⟨p, hp, hcl⟩ := (isClosed_closure (s := ({C.1} : Set X.toScheme))).exists_closed_singleton
    ⟨C.1, subset_closure rfl⟩
  refine ⟨p, specializes_iff_mem_closure.mpr hp, fun h => ?_⟩
  rw [h, Scheme.isClosed_singleton_iff_height_eq_zero, C.2] at hcl
  exact one_ne_zero hcl

/-- Let `x ⤳ y`, and let `s` be a section on an open set that contains `y`. The value at `x` of the germ of `s` at `y` is the value of `s` at `x`. -/
theorem residue_stalkSpecializes_germ {x y : X.toScheme} (h : x ⤳ y) {U : X.toScheme.Opens}
    (hy : y ∈ U) (s : Γ(X.toScheme, U)) :
    (X.toScheme.presheaf.stalkSpecializes h ≫ X.toScheme.residue x)
        (X.toScheme.presheaf.germ U y hy s) =
      X.toScheme.residue x (X.toScheme.presheaf.germ U x (h.mem_open U.isOpen hy) s) := by
  have e : X.toScheme.presheaf.germ U y hy ≫ X.toScheme.presheaf.stalkSpecializes h ≫
      X.toScheme.residue x = X.toScheme.presheaf.germ U x (h.mem_open U.isOpen hy) ≫
      X.toScheme.residue x := by
    rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes]
  have e' := congrArg (fun g => g.hom s) e
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using e'

/-- Over an algebraically closed field `k`, an element of a field extension of `k` that is integral over `k` lies in `k`. -/
theorem mem_range_algebraMap_of_isIntegral [IsAlgClosed k] {K : Type*} [Field K] [Algebra k K]
    {t : K} (ht : IsIntegral k t) : t ∈ (algebraMap k K).range := by
  have hq : (minpoly k t).leadingCoeff = 1 := minpoly.monic ht
  have h : (minpoly k t).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ht)
  have h0 : aeval t (minpoly k t) = 0 := minpoly.aeval k t
  rw [eq_X_add_C_of_degree_eq_one h, hq, C_1, one_mul, aeval_add, aeval_X, aeval_C,
    add_eq_zero_iff_eq_neg] at h0
  exact ⟨-(minpoly k t).coeff 0, by rw [map_neg]; exact h0.symm⟩

/-- Let `X` be proper over an algebraically closed field `k`. The closure of the point of a curve `C` of `X` is not contained in an affine open set. -/
theorem Curve.not_closure_subset_affine [IsAlgClosed k] (hX : IsProper X.str) (C : Curve X)
    {U : X.toScheme.Opens} (hU : IsAffineOpen U)
    (h : closure {C.1} ⊆ (U : Set X.toScheme)) : False := by
  set c := C.1 with hcdef
  obtain ⟨p, hcp, hpc⟩ := C.exists_specializes_ne
  have hcU : c ∈ U := h (subset_closure rfl)
  have hpU : p ∈ U := h (specializes_iff_mem_closure.mp hcp)
  -- An open set that contains `c` and not `p`.
  let W : X.toScheme.Opens := U ⊓ ⟨(closure {p})ᶜ, isClosed_closure.isOpen_compl⟩
  have hcW : c ∈ W := ⟨hcU, fun hc => hpc (hcp.antisymm (specializes_iff_mem_closure.mpr hc)).eq.symm⟩
  obtain ⟨r, hrW, hcr⟩ := hU.exists_basicOpen_le ⟨c, hcW⟩ hcU
  have hpr : p ∉ X.toScheme.basicOpen r := fun hp => (hrW hp).2 (subset_closure rfl)
  set t : X.toScheme.residueField c := X.toScheme.residue c (X.toScheme.presheaf.germ U c hcU r)
    with htdef
  by_cases hint : IsIntegral k t
  · -- The value `t` is a constant `λ`, and `r - λ` vanishes at `c`, so also at `p`.
    obtain ⟨l, hl⟩ := mem_range_algebraMap_of_isIntegral hint
    have hunit : IsUnit (X.toScheme.presheaf.germ U c hcU r) :=
      (X.toScheme.mem_basicOpen r c hcU).mp hcr
    have ht0 : t ≠ 0 := (hunit.map (X.toScheme.residue c).hom).ne_zero
    have hl0 : l ≠ 0 := by
      rintro rfl
      rw [map_zero] at hl
      exact ht0 hl.symm
    set gp := X.toScheme.presheaf.germ U p hpU r
    set ap := X.toScheme.presheaf.germ ⊤ p trivial (X.toΓ l)
    have hgp : gp ∈ IsLocalRing.maximalIdeal (X.toScheme.presheaf.stalk p) :=
      (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
        hpr ((X.toScheme.mem_basicOpen r p hpU).mpr hu)
    have hap : IsUnit ap := (IsUnit.mk0 l hl0).map
      ((X.toScheme.presheaf.germ ⊤ p trivial).hom.comp X.toΓ)
    have hdiff : IsUnit (gp - ap) := by
      by_contra hn
      have hmem : gp - ap ∈ IsLocalRing.maximalIdeal (X.toScheme.presheaf.stalk p) :=
        (IsLocalRing.mem_maximalIdeal _).mpr hn
      have : ap ∈ IsLocalRing.maximalIdeal (X.toScheme.presheaf.stalk p) := by
        have := Ideal.sub_mem _ hgp hmem
        rwa [sub_sub_cancel] at this
      exact (IsLocalRing.mem_maximalIdeal _).mp this hap
    have himg := hdiff.map (X.toScheme.presheaf.stalkSpecializes hcp ≫ X.toScheme.residue c).hom
    have e1 : (X.toScheme.presheaf.stalkSpecializes hcp ≫ X.toScheme.residue c) gp = t :=
      residue_stalkSpecializes_germ hcp hpU r
    have e2 : (X.toScheme.presheaf.stalkSpecializes hcp ≫ X.toScheme.residue c) ap = t := by
      rw [residue_stalkSpecializes_germ hcp (U := ⊤) trivial, ← hl]
      rfl
    rw [map_sub] at himg
    change IsUnit ((X.toScheme.presheaf.stalkSpecializes hcp ≫ X.toScheme.residue c) gp -
      (X.toScheme.presheaf.stalkSpecializes hcp ≫ X.toScheme.residue c) ap) at himg
    rw [e1, e2, sub_self] at himg
    exact not_isUnit_zero himg
  · -- Some valuation ring that contains `k` does not contain `t`. Its centre gives a contradiction.
    have htR : t ∉ (integralClosure k (X.toScheme.residueField c)).toSubring := hint
    obtain ⟨V, hRV, htV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn htR
    have hEx : ValuativeCriterion.Existence X.str := by
      have h1 : UniversallyClosed X.str := inferInstance
      rw [UniversallyClosed.eq_valuativeCriterion] at h1
      exact h1.1
    have hv : ∀ l, V.valuation (Scheme.residueOfBase X.str c l) ≤ 1 := fun l =>
      (V.valuation_le_one_iff _).mpr (hRV (isIntegral_algebraMap (x := l)))
    obtain ⟨y, hy, hle, -⟩ := Scheme.exists_specializes_valuation_le_one X.str hEx c V.valuation hv
    have hyU : y ∈ U := h (specializes_iff_mem_closure.mp hy)
    have h1 := hle (X.toScheme.presheaf.germ U y hyU r)
    rw [residue_stalkSpecializes_germ hy hyU r] at h1
    exact htV ((V.valuation_le_one_iff _).mp h1)

/-! ## Ample divisors are positive on curves -/

/-- Let `X` be a smooth projective surface over an algebraically closed field on which each divisor is Cartier, with H6. An ample divisor `A` has `A · C > 0` for each curve `C`. -/
theorem IntersectionData.dot_pos_of_isRelAmple [IsAlgClosed k] (hH : IntersectionNumberBasics k)
    (hX : IsProjective X) (hS : X.IsSmooth) (hd : X.dim = 2) (I : IntersectionData X)
    (hC : ∀ D : Divisor ℤ X, IsCartier D) {A : Divisor ℤ X} (hA : IsRelAmple A X.str)
    (C : Curve X) : 0 < I.dot A.toReal C := by
  classical
  have hW : ((X.str ⁻¹ᵁ ⊤ : X.toScheme.Opens) : Set X.toScheme) = Set.univ :=
    Set.eq_univ_of_forall fun _ => trivial
  obtain ⟨m, hm, φ, E, hdiv, hE0, hcE, U, hU, hUE⟩ :=
    (hA.2 ⊤ (isAffineOpen_top _)).2 C.1 trivial
  rw [hW, isDivOn_univ_iff] at hdiv
  have hE0' : 0 ≤ E := Finsupp.le_def.mpr fun P => hE0 P trivial
  have hdotE : I.dot E.toReal C = m * I.dot A.toReal C := by
    rw [I.dot_eq_of_isPrincipal_sub hH hX hS hd (hC _) ⟨φ, isDivOn_univ_iff.mpr hdiv⟩ C,
      Divisor.toReal_zsmul, I.dot_smul _ _ (hC _).isRCartier_toReal, Int.cast_natCast]
  have hnot : C.1 ∉ E.supp := fun ⟨P, hP, hPC⟩ => hP (hcE.2 P hPC)
  by_cases hp : ∃ p ∈ E.supp, C.1 ⤳ p
  · have h1 := I.one_le_dot_of_nonneg hH hX hS hd (hC E) hE0' hnot hp
    rw [hdotE] at h1
    by_contra hneg
    push Not at hneg
    have : (m : ℝ) * I.dot A.toReal C ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hneg
    linarith
  · refine (C.not_closure_subset_affine hX.1 hU fun y hy => ?_).elim
    rw [SetLike.mem_coe, ← SetLike.mem_coe, hUE]
    refine ⟨trivial, fun P hP => ?_⟩
    by_contra hne
    exact hp ⟨y, ⟨P, hne, hP⟩, specializes_iff_mem_closure.mpr hy⟩

namespace Surface

variable (I : IntersectionData X)

/-- On a surface, let `H` have `H · C > 0` for each curve `C`, and let `E ≠ 0` be effective. Then `H · E > 0`. -/
theorem inter_pos_of_forall_dot_pos (hd : X.dim = 2) {H : Divisor ℝ X}
    (hpos : ∀ C : Curve X, 0 < I.dot H C) {E : Divisor ℤ X} (hE : 0 ≤ E) (hE0 : E ≠ 0) :
    0 < inter I H E.toReal := by
  classical
  have hsupp : E.toReal.support = E.support := by
    ext P
    simp [Divisor.toReal, Finsupp.mapRange_apply]
  unfold inter Finsupp.sum
  rw [hsupp]
  refine Finset.sum_pos (fun P hP => ?_) (Finsupp.support_nonempty_iff.mpr hE0)
  have hP' : E P ≠ 0 := Finsupp.mem_support_iff.mp hP
  have hh : height P.1 = 1 := (NormalVariety.coheight_eq_one_iff_height_eq_one hd).mp P.2
  have hEP : 0 ≤ E P := by simpa using Finsupp.le_def.mp hE P
  have h1 : (0 : ℝ) < E.toReal P := by
    rw [Divisor.toReal, Finsupp.mapRange_apply]
    exact_mod_cast lt_of_le_of_ne hEP (Ne.symm hP')
  show (0 : ℝ) < E.toReal P * (if h : height P.1 = 1 then I.dot H ⟨P.1, h⟩ else 0)
  rw [dite_eq_left hh]
  exact mul_pos h1 (hpos _)

/-- Let `X` be a smooth projective surface over an algebraically closed field on which each divisor is Cartier, with H6 and a symmetric intersection form. Let `E` be a curve of `X`. An ample divisor `A` has `A · A > 0`. -/
theorem inter_self_pos_of_isRelAmple [IsAlgClosed k] (hH : IntersectionNumberBasics k)
    (hX : IsProjective X) (hS : X.IsSmooth) (hd : X.dim = 2)
    (hC : ∀ D : Divisor ℤ X, IsCartier D)
    (hsymm : ∀ P Q : PrimeDivisor X,
      inter I (Divisor.toReal (Finsupp.single P 1)) (Divisor.toReal (Finsupp.single Q 1)) =
        inter I (Divisor.toReal (Finsupp.single Q 1)) (Divisor.toReal (Finsupp.single P 1)))
    {A : Divisor ℤ X} (hA : IsRelAmple A X.str) (C : Curve X) :
    0 < inter I A.toReal A.toReal := by
  classical
  have hW : ((X.str ⁻¹ᵁ ⊤ : X.toScheme.Opens) : Set X.toScheme) = Set.univ :=
    Set.eq_univ_of_forall fun _ => trivial
  obtain ⟨m, hm, φ, E, hdiv, hE0, hcE, U, hU, hUE⟩ :=
    (hA.2 ⊤ (isAffineOpen_top _)).2 C.1 trivial
  rw [hW, isDivOn_univ_iff] at hdiv
  obtain ⟨hφ, hEφ⟩ := hdiv
  have hE0' : 0 ≤ E := Finsupp.le_def.mpr fun P => hE0 P trivial
  -- `E ≠ 0`: otherwise `X` itself is affine.
  have hEne : E ≠ 0 := by
    rintro rfl
    refine C.not_closure_subset_affine hX.1 hU fun y _ => ?_
    rw [SetLike.mem_coe, ← SetLike.mem_coe, hUE]
    exact ⟨trivial, fun P _ => Finsupp.zero_apply⟩
  have hpos := inter_pos_of_forall_dot_pos I hd
    (I.dot_pos_of_isRelAmple hH hX hS hd hC hA) hE0' hEne
  have hE : E = (m : ℤ) • A + divisorOf φ := by
    rw [← hEφ]
    abel
  rw [hE, Divisor.toReal_add, inter_add_right,
    inter_divisorOf_right I hH hX hS hd (fun P => hC _) hsymm _ hφ, add_zero,
    Divisor.toReal_zsmul] at hpos
  rw [inter_smul_right, Int.cast_natCast] at hpos
  by_contra hneg
  push Not at hneg
  have : (m : ℝ) * inter I A.toReal A.toReal ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hneg
  linarith

end Surface

end MinimalModel
