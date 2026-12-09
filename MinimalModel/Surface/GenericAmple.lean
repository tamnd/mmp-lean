/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.ConicContraction

/-!
# An ample divisor outside the third case of the nef threshold

Let `X` be a smooth projective surface with Picard number at least two. The third case of the nef threshold (`MinimalModel.Surface.nefThreshold_cases`) for an ample divisor `H` is a divisor `v H + u K` with `u, v > 0` that is zero on all curves. This file finds an ample divisor `H'` outside this case (`MinimalModel.PairModel.exists_isRelAmple_forall_exists_dot_ne_zero`).

* Since the Picard number is at least two, some prime divisor `P` is not numerically proportional to `H` (`MinimalModel.PairModel.exists_not_proportional`). Otherwise each curve class is a multiple of one curve class, by the symmetry of the intersection numbers.
* For `m ≥ |P²|`, the divisor `m H + P` is nef, since `P` meets each other curve nonnegatively (H6). So `H + m H + P` is positive on each nonzero class of the cone of curves, and is ample by Kleiman's criterion (H5).
* An ample `ℝ`-divisor is a positive combination of ample divisors `Bᵢ`. If each `Bᵢ` and `H` were numerically proportional to `K`, then so would be `P`, which is not.

With step E4, part 3, this proves S12 from the named hypotheses, Castelnuovo's theorem and the relative Kleiman criterion `hRA` (`MinimalModel.Surface.surfaceMMP_of_relativeKleiman`).

This is step E4, part 4, of milestone S5.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

namespace MinimalModel

variable {k : Type u} [Field k]

namespace Surface

variable {X : NormalVariety k} (I : IntersectionData X)

/-! ## Linearity of the curve classes -/

/-- A class of `N₁` is additive on `ℝ`-Cartier divisors. -/
theorem apply_add_of_mem_N₁ {z : CurveSpace X} (hz : z ∈ I.N₁) {D D' : Divisor ℝ X}
    (hD : IsRCartier D) (hD' : IsRCartier D') :
    z ⟨D + D', hD.add hD'⟩ = z ⟨D, hD⟩ + z ⟨D', hD'⟩ := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C, rfl⟩ := hx
    exact I.dot_add D D' hD hD' C
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, hx, hy]
    ring
  | smul r x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, hx]
    ring

/-- On a surface whose intersection numbers are symmetric on prime divisors, `D · C` is the intersection number of `C` with `D`, which is linear in `D`. -/
theorem dot_eq_inter_single (hd : X.dim = 2)
    (hsingle : ∀ P : PrimeDivisor X, IsCartier (Finsupp.single P (1 : ℤ)))
    (hsymm : ∀ P Q : PrimeDivisor X,
      inter I (Divisor.toReal (Finsupp.single P 1)) (Divisor.toReal (Finsupp.single Q 1)) =
        inter I (Divisor.toReal (Finsupp.single Q 1)) (Divisor.toReal (Finsupp.single P 1)))
    (D : Divisor ℝ X) (C : Curve X) :
    I.dot D C = inter I (Divisor.toReal
      (Finsupp.single ((X.primeDivisorEquivCurve hd).symm C) 1)) D := by
  rw [inter_comm_of_single I hsingle hsymm, Divisor.toReal_single, Int.cast_one,
    inter_single_one_right I _ (P := (X.primeDivisorEquivCurve hd).symm C) C.2]
  rfl

/-- The value of an integral divisor on a curve class is the sum over its prime components. -/
theorem dot_mul_eq_of_forall_single (hd : X.dim = 2)
    (hsingle : ∀ P : PrimeDivisor X, IsCartier (Finsupp.single P (1 : ℤ)))
    (hsymm : ∀ P Q : PrimeDivisor X,
      inter I (Divisor.toReal (Finsupp.single P 1)) (Divisor.toReal (Finsupp.single Q 1)) =
        inter I (Divisor.toReal (Finsupp.single Q 1)) (Divisor.toReal (Finsupp.single P 1)))
    {C C' : Curve X} {a b : ℝ}
    (h : ∀ P : PrimeDivisor X,
      I.dot (Divisor.toReal (Finsupp.single P 1)) C * a =
        I.dot (Divisor.toReal (Finsupp.single P 1)) C' * b)
    (D : Divisor ℝ X) : I.dot D C * a = I.dot D C' * b := by
  rw [dot_eq_inter_single I hd hsingle hsymm D C, dot_eq_inter_single I hd hsingle hsymm D C']
  induction D using Finsupp.induction_linear with
  | zero => simp [inter_zero_right]
  | add D D' hD hD' =>
    rw [inter_add_right, inter_add_right]
    linarith
  | single P c =>
    have hP := h P
    rw [dot_eq_inter_single I hd hsingle hsymm _ C,
      dot_eq_inter_single I hd hsingle hsymm _ C', Divisor.toReal_single, Int.cast_one] at hP
    rw [← Finsupp.smul_single_one, inter_smul_right, inter_smul_right, mul_assoc, mul_assoc, hP]

end Surface

open Surface

/-! ## A prime divisor that is not proportional to `H` -/

/-- On a smooth projective surface of Picard number at least two, with a divisor `H` that is positive on each curve, some prime divisor `P` is not numerically proportional to `H`: there are curves `C`, `C'` with `(P · C) (H · C') ≠ (P · C') (H · C)`. Otherwise each curve class is a multiple of the class of one curve `C₀`, and `N₁` has dimension at most one. From the named hypotheses H1 and H3. -/
theorem PairModel.exists_not_proportional [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h3 : SurfaceIntersectionForm k) (A : PairModel k) (hA : A.IsSmoothSurface)
    (hρ : 2 ≤ Module.finrank ℝ A.I.N₁) {H : Divisor ℤ A.X}
    (hH : ∀ C : Curve A.X, 0 < A.I.dot H.toReal C) :
    ∃ (P : PrimeDivisor A.X) (C C' : Curve A.X),
      A.I.dot (Divisor.toReal (Finsupp.single P 1)) C * A.I.dot H.toReal C' ≠
        A.I.dot (Divisor.toReal (Finsupp.single P 1)) C' * A.I.dot H.toReal C := by
  have hd := hA.2.1
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hA.1
  have hsingle : ∀ P : PrimeDivisor A.X, IsCartier (Finsupp.single P (1 : ℤ)) := fun P => hcart _
  have hsymm := (h3 A hA).1
  by_contra hno
  push Not at hno
  -- Some curve `C₀`.
  obtain ⟨C₀⟩ : Nonempty (Curve A.X) := by
    by_contra he
    rw [not_nonempty_iff] at he
    have : A.I.N₁ = ⊥ := by
      change Submodule.span ℝ (Set.range A.I.curveClass) = ⊥
      rw [Set.range_eq_empty_iff.mpr he, Submodule.span_empty]
    rw [this] at hρ
    simp at hρ
  -- Each curve class is a multiple of the class of `C₀`.
  have hcls : ∀ C, A.I.curveClass C = (A.I.dot H.toReal C / A.I.dot H.toReal C₀) •
      A.I.curveClass C₀ := by
    intro C
    funext D
    have h := Surface.dot_mul_eq_of_forall_single A.I hd hsingle hsymm
      (fun P => hno P C C₀) D.1
    have hC₀ := (hH C₀).ne'
    change A.I.dot D.1 C = A.I.dot H.toReal C / A.I.dot H.toReal C₀ * A.I.dot D.1 C₀
    rw [div_mul_eq_mul_div, eq_div_iff hC₀]
    linear_combination h
  have hle : A.I.N₁ ≤ Submodule.span ℝ {A.I.curveClass C₀} := by
    rw [IntersectionData.N₁, Submodule.span_le]
    rintro _ ⟨C, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨_, (hcls C).symm⟩
  have hv : A.I.curveClass C₀ ≠ 0 := fun h =>
    (hH C₀).ne' (congrFun h ⟨H.toReal, (hcart H).isRCartier_toReal⟩)
  have := Submodule.finrank_mono hle
  rw [finrank_span_singleton hv] at this
  omega

/-! ## Ampleness of `H + m H + P` -/

/-- Let `H` be positive on each curve of a smooth projective surface, and `P` a prime divisor. Then `m H + P` is nef for some `m`. Take `m = |P²|`: then `(m H + P) · P ≥ |P²| + P² ≥ 0`, since `H · P ≥ 1`, and `P` meets each other curve nonnegatively (H6). From the named hypotheses H1 and H6. -/
theorem PairModel.exists_isNef_nsmul_add_single [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h6 : IntersectionNumberBasics k) (A : PairModel k) (hA : A.IsSmoothSurface)
    {H : Divisor ℤ A.X} (hH : ∀ C : Curve A.X, 0 < A.I.dot H.toReal C) (P : PrimeDivisor A.X) :
    ∃ m : ℕ, IsNef A.I ((m : ℤ) • H + Finsupp.single P 1).toReal := by
  have hS := hA.1
  have hd := hA.2.1
  have hX := A.projective
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hS
  have hR := isRCartier_of_forall_isCartier_single (fun P => hcart (Finsupp.single P (1 : ℤ)))
  have hP1 : height P.1 = 1 := (NormalVariety.coheight_eq_one_iff_height_eq_one hd).mp P.2
  obtain ⟨d, -, hdP⟩ := A.I.dot_cartier _ (hcart (Finsupp.single P 1)) ⟨P.1, hP1⟩
  obtain ⟨e, -, heH⟩ := A.I.dot_cartier H (hcart H) ⟨P.1, hP1⟩
  have he : 1 ≤ e := by
    have := hH ⟨P.1, hP1⟩
    rw [heH] at this
    have : (0 : ℤ) < e := by exact_mod_cast this
    omega
  refine ⟨d.natAbs, fun C => ?_⟩
  rw [Divisor.toReal_add, Divisor.toReal_zsmul, A.I.dot_add _ _ (hR _) (hR _),
    A.I.dot_smul _ _ (hR _)]
  by_cases hC : C = ⟨P.1, hP1⟩
  · subst hC
    rw [hdP, heH]
    have : (0 : ℤ) ≤ (d.natAbs : ℤ) * e + d := by
      rw [Int.natCast_natAbs]
      nlinarith [abs_nonneg d, neg_abs_le d]
    exact_mod_cast this
  · have hsupp : C.1 ∉ (Finsupp.single P (1 : ℤ)).supp := by
      rintro ⟨Q, hQ, hQC⟩
      have hQP : Q = P := by
        by_contra hne
        exact hQ (by rw [Finsupp.single_apply, if_neg (fun h => hne h.symm)])
      rw [hQP] at hQC
      exact hC (Subtype.ext (PrimeDivisor.eq_curve_of_specializes hd P hQC).symm)
    have h0 := A.I.dot_nonneg_of_nonneg h6 hX hS hd (hcart _)
      (Finsupp.single_nonneg.mpr zero_le_one) hsupp
    have hHC := hH C
    have hm : (0 : ℝ) ≤ ((d.natAbs : ℤ) : ℝ) := by positivity
    nlinarith [mul_nonneg hm hHC.le]

/-- Let `H` be ample and `D` a nef `ℝ`-Cartier divisor. Then `H + D` is ample, by Kleiman's criterion (H5): it is positive on each nonzero class of the cone of curves, since `H` is. -/
theorem PairModel.isAmple_add_of_isNef [IsAlgClosed k] (h5 : KleimanCriterion k) (A : PairModel k)
    {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str) (hHR : IsRCartier H.toReal)
    {D : Divisor ℝ A.X} (hDR : IsRCartier D) (hD : IsNef A.I D) : IsAmple (H.toReal + D) := by
  have hamp : IsAmple H.toReal := by
    refine ⟨1, fun _ => 1, fun _ => H, one_pos, fun _ => one_pos, fun _ => hH, ?_⟩
    rw [RLinEquiv, Fin.sum_univ_one, one_smul, sub_self]
    exact Submodule.zero_mem _
  have hpos := (h5 A.X A.projective A.I _ hHR).mp hamp
  refine (h5 A.X A.projective A.I _ (hHR.add hDR)).mpr fun z hz hz0 => ?_
  rw [Surface.apply_add_of_mem_N₁ A.I (A.I.mem_N₁_of_mem_coneOfCurves hz) hHR hDR]
  have h1 := hpos z hz hz0
  have h2 := A.I.nonneg_of_mem_coneOfCurves (D := ⟨D, hDR⟩) hD hz
  linarith

namespace Surface

variable {X : NormalVariety k} (I : IntersectionData X)

/-- `ℝ`-linearly equivalent divisors have the same intersection numbers with each curve, on a smooth projective surface. From the named hypothesis H6. -/
theorem dot_eq_of_rLinEquiv [IsAlgClosed k] (h6 : IntersectionNumberBasics k)
    (hX : IsProjective X) (hS : X.IsSmooth) (hd : X.dim = 2)
    (hcart : ∀ D : Divisor ℤ X, IsCartier D) {D D' : Divisor ℝ X} (h : RLinEquiv D D')
    (C : Curve X) : I.dot D C = I.dot D' C := by
  have hR := isRCartier_of_forall_isCartier_single (fun P => hcart (Finsupp.single P (1 : ℤ)))
  have h0 : I.dot 0 C = 0 := by
    have := I.dot_smul 0 0 IsRCartier.zero C
    simpa using this
  have hspan : ∀ E ∈ Submodule.span ℝ (Divisor.toReal '' {E : Divisor ℤ X | IsPrincipal E}),
      I.dot E C = 0 := by
    intro E hE
    induction hE using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F, hF, rfl⟩ := hx
      rw [IntersectionData.dot_eq_of_isPrincipal_sub h6 hX hS hd I (hcart 0)
        (by rw [sub_zero]; exact hF) C, Divisor.toReal_zero, h0]
    | zero => exact h0
    | add x y _ _ hx hy => rw [I.dot_add _ _ (hR _) (hR _), hx, hy, add_zero]
    | smul r x _ hx => rw [I.dot_smul _ _ (hR _), hx, mul_zero]
  have := I.dot_add D' (D - D') (hR _) (hR _) C
  rw [add_sub_cancel, hspan _ h, add_zero] at this
  exact this

/-- The intersection number of a finite combination of `ℝ`-Cartier divisors with a curve. -/
theorem dot_sum {ι : Type*} (s : Finset ι) (r : ι → ℝ) (B : ι → Divisor ℝ X)
    (hR : ∀ D : Divisor ℝ X, IsRCartier D) (C : Curve X) :
    I.dot (∑ i ∈ s, r i • B i) C = ∑ i ∈ s, r i * I.dot (B i) C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := I.dot_smul 0 0 IsRCartier.zero C
    simpa using this
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, I.dot_add _ _ (hR _) (hR _),
      I.dot_smul _ _ (hR _), ih]

end Surface

/-! ## The choice of `H` -/

/-- On a smooth projective surface of Picard number at least two, there is an ample divisor `H` outside the third case of the nef threshold: no `v H + u K` with `u, v > 0` is zero on all curves. Start with any ample divisor `H₀`. If `v H₀ + u K` is zero on all curves, take a prime divisor `P` that is not numerically proportional to `H₀`, and `m` with `m H₀ + P` nef. Then `H₀ + m H₀ + P` is ample by Kleiman's criterion, so it is a positive combination of ample divisors `Bᵢ` up to `ℝ`-linear equivalence. If no `Bᵢ` works, then each `Bᵢ` is numerically a positive multiple of `-K`, so of `H₀`, and then so is `P`. From the named hypotheses H1, H3, H5 and H6. -/
theorem PairModel.exists_isRelAmple_forall_exists_dot_ne_zero [IsAlgClosed k]
    (h1 : RegularSurfacePoints k) (h3 : SurfaceIntersectionForm k) (h5 : KleimanCriterion k)
    (h6 : IntersectionNumberBasics k) (A : PairModel k) (hA : A.IsSmoothSurface)
    (hρ : 2 ≤ Module.finrank ℝ A.I.N₁) :
    ∃ H : Divisor ℤ A.X, IsRelAmple H A.X.str ∧ ∀ u v : ℕ, 0 < u → 0 < v →
      ∃ C : Curve A.X, A.I.dot ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal C ≠ 0 := by
  have hS := hA.1
  have hd := hA.2.1
  have hX := A.projective
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hS
  have hR := isRCartier_of_forall_isCartier_single (fun P => hcart (Finsupp.single P (1 : ℤ)))
  -- The value of `v G + u K` on a curve.
  have hlin : ∀ (G : Divisor ℤ A.X) (u v : ℕ) (C : Curve A.X),
      A.I.dot ((v : ℤ) • G + (u : ℤ) • A.P.K.K).toReal C =
        v * A.I.dot G.toReal C + u * A.I.dot A.P.K.K.toReal C := fun G u v C => by
    rw [Divisor.toReal_add, Divisor.toReal_zsmul, Divisor.toReal_zsmul,
      A.I.dot_add _ _ (hR _) (hR _), A.I.dot_smul _ _ (hR _), A.I.dot_smul _ _ (hR _)]
    push_cast
    ring
  obtain ⟨-, H, hH⟩ := hX
  by_cases hgood : ∀ u v : ℕ, 0 < u → 0 < v →
      ∃ C : Curve A.X, A.I.dot ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal C ≠ 0
  · exact ⟨H, hH, hgood⟩
  push Not at hgood
  obtain ⟨u, v, hu, hv, hHK⟩ := hgood
  have hHpos : ∀ C, 0 < A.I.dot H.toReal C := fun C => hH.dot_pos h6 A.projective hS hd hcart A.I C
  obtain ⟨P, C₁, C₂, hP⟩ := A.exists_not_proportional h1 h3 hA hρ hHpos
  obtain ⟨m, hm⟩ := A.exists_isNef_nsmul_add_single h1 h6 hA hHpos P
  obtain ⟨N, r, B, -, hr, hB, hBlin⟩ := A.isAmple_add_of_isNef h5 hH (hR _) (hR _) hm
  by_contra hall
  have hbad : ∀ i, ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
      ∀ C : Curve A.X, A.I.dot ((v : ℤ) • B i + (u : ℤ) • A.P.K.K).toReal C = 0 := by
    intro i
    by_contra hi
    push Not at hi
    exact hall ⟨B i, hB i, fun u v hu hv => hi u v hu hv⟩
  choose uu vv huu hvv hBK using hbad
  -- Each `Bᵢ` is numerically `κᵢ H`.
  have hBH : ∀ i C, A.I.dot (B i).toReal C =
      (uu i * v : ℝ) / (vv i * u) * A.I.dot H.toReal C := by
    intro i C
    have hi := hBK i C
    have h0 := hHK C
    rw [hlin] at hi h0
    have hden : (0 : ℝ) < vv i * u :=
      mul_pos (by exact_mod_cast hvv i) (by exact_mod_cast hu)
    rw [div_mul_eq_mul_div, eq_div_iff hden.ne']
    linear_combination (u : ℝ) * hi - (uu i : ℝ) * h0
  -- So `P` is numerically `λ H`.
  have hPH : ∀ C, A.I.dot (Divisor.toReal (Finsupp.single P 1)) C =
      ((∑ i, r i * ((uu i * v : ℝ) / (vv i * u))) - 1 - m) * A.I.dot H.toReal C := by
    intro C
    have h := Surface.dot_eq_of_rLinEquiv A.I h6 A.projective hS hd hcart hBlin C
    rw [Surface.dot_sum A.I _ r _ hR, A.I.dot_add _ _ (hR _) (hR _), Divisor.toReal_add,
      Divisor.toReal_zsmul, A.I.dot_add _ _ (hR _) (hR _), A.I.dot_smul _ _ (hR _)] at h
    simp_rw [hBH] at h
    rw [sub_mul, sub_mul, Finset.sum_mul]
    simp_rw [mul_assoc]
    push_cast at h
    linarith
  apply hP
  rw [hPH C₁, hPH C₂]
  ring

namespace Surface

/-- The minimal model program for smooth projective surfaces S12, from the named hypotheses H1 to H6, Castelnuovo's theorem S10, and the relative Kleiman criterion `hRA`: `-K` is ample over each extremal contraction of a smooth projective surface on which `K` is negative. -/
theorem surfaceMMP_of_relativeKleiman [IsAlgClosed k] [CharZero k]
    (h1 : RegularSurfacePoints k) (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k)
    (h4 : FreeContraction k) (h5 : KleimanCriterion k) (h6 : IntersectionNumberBasics k)
    (hC : Castelnuovo k)
    (hRA : ∀ (B : PairModel k) (Y : NormalVariety k) (f : B.X.toScheme ⟶ Y.toScheme),
      B.IsSmoothSurface → f ≫ Y.str = B.X.str → IsContraction f →
        IsExtremalContraction B.I f → (∀ C, IsContracted f C → B.I.dot B.P.KΔ C < 0) →
          IsRAmpleOver (-B.P.KΔ) f) :
    SurfaceMMP k :=
  minimalModel_of_relativeKleiman h1 h2 h3 h4 h5 h6 hC hRA fun B hB _ _ hρ =>
    B.exists_isRelAmple_forall_exists_dot_ne_zero h1 h3 h5 h6 hB hρ

end Surface

end MinimalModel
