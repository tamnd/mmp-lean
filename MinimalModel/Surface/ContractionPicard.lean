/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.ContractionIntersection
import MinimalModel.Surface.IntersectionForm

/-!
# The projection formula and the drop of the Picard number

Let `f : X → Y` contract the prime divisor `E` of the surface `X` to a point `p` of `Y` (`MinimalModel.Surface.IsCurveContraction`), let each Weil divisor of `Y` be Cartier, and let `I` be intersection numbers on `X`. Let `X` be smooth and projective, and assume the hypothesis H6 (`IntersectionNumberBasics`). This file proves:

* the pullback of a divisor meets `E` with intersection number `0`: `f^* D · E = 0` (`MinimalModel.Surface.IsCurveContraction.dot_pullbackR_exceptionalCurve`). Near `E` the pullback of `D` is the divisor of `f^* φ`, where `φ` is a local equation of `D` at `p`, so `0` is an intersection number of `f^* D` and `E`;
* the projection formula `f^* D · f^* D' = D · D'` for the intersection numbers on `Y` of `MinimalModel.Surface.IsCurveContraction.intersectionData` (`MinimalModel.Surface.IsCurveContraction.inter_pullbackR_pullbackR`);
* the drop of the Picard number: when each Weil divisor of `X` is Cartier and `E · E ≠ 0`, the space `N₁(X)` has one dimension more than `N₁(Y)` (`MinimalModel.Surface.IsCurveContraction.finrank_N₁`). The pushforward of curve classes maps `N₁(X)` onto `N₁(Y)`, and its kernel is the line of the class of `E`.

This is step C3 of milestone S5.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

namespace IntersectionData

variable {X : NormalVariety k} (I : IntersectionData X)

/-- An element of `N₁(X)` is additive on the `ℝ`-Cartier divisors. -/
theorem apply_add_of_mem_N₁ {z : CurveSpace X} (hz : z ∈ I.N₁) {D D' : Divisor ℝ X}
    (hD : IsRCartier D) (hD' : IsRCartier D') :
    z ⟨D + D', hD.add hD'⟩ = z ⟨D, hD⟩ + z ⟨D', hD'⟩ := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C, rfl⟩ := hx
    exact I.dot_add D D' hD hD' C
  | zero => exact (add_zero (0 : ℝ)).symm
  | add x y _ _ hx hy =>
    change x _ + y _ = (x ⟨D, hD⟩ + y ⟨D, hD⟩) + (x ⟨D', hD'⟩ + y ⟨D', hD'⟩)
    rw [hx, hy]
    ring
  | smul a x _ hx =>
    change a * x _ = a * x ⟨D, hD⟩ + a * x ⟨D', hD'⟩
    rw [hx]
    ring

/-- An element of `N₁(X)` is homogeneous on the `ℝ`-Cartier divisors. -/
theorem apply_smul_of_mem_N₁ {z : CurveSpace X} (hz : z ∈ I.N₁) (r : ℝ) {D : Divisor ℝ X}
    (hD : IsRCartier D) : z ⟨r • D, hD.smul r⟩ = r * z ⟨D, hD⟩ := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C, rfl⟩ := hx
    exact I.dot_smul r D hD C
  | zero => exact (mul_zero r).symm
  | add x y _ _ hx hy =>
    change x _ + y _ = r * (x ⟨D, hD⟩ + y ⟨D, hD⟩)
    rw [hx, hy]
    ring
  | smul a x _ hx =>
    change a * x _ = r * (a * x ⟨D, hD⟩)
    rw [hx]
    ring

end IntersectionData

namespace Surface

namespace IsCurveContraction

variable {X Y : NormalVariety k} {f : X.toScheme ⟶ Y.toScheme} {E : PrimeDivisor X}
  {p : Y.toScheme} (hf : IsCurveContraction f E p)

include hf

/-! ## The pullback meets `E` trivially -/

/-- The pullback of a prime divisor `P` of `Y` is the strict transform of `P` plus a multiple of `E`. -/
theorem pullback_single_one (P : PrimeDivisor Y) :
    hf.pullback (Finsupp.single P 1) = Finsupp.single (hf.strictPrime P) 1 +
      Finsupp.single E (hf.pullbackCoeff (Finsupp.single P 1)) := by
  rw [pullback, Finsupp.mapDomain_single]

/-- Let `I` be intersection numbers on `X`. Then `0` is an intersection number of the pullback of a Cartier divisor `D` of `Y` and the curve `E`. The places of `E` have centres, given by the field `dot_cartier` of `I` for the divisor `0`. Near the centres, the pullback of `D` is the divisor of `f^* φ`, where `φ` is a local equation of `D` at `p`. -/
theorem isIntersectionNumber_pullback_exceptionalCurve (I : IntersectionData X) {D : Divisor ℤ Y}
    (hD : IsCartier D) : IsIntersectionNumber (hf.pullback D) hf.exceptionalCurve 0 := by
  obtain ⟨_, ⟨_, _, _, _, _, H⟩, _⟩ := I.dot_cartier 0 IsCartier.zero hf.exceptionalCurve
  obtain ⟨U, hpU, φ, hφ⟩ := hD p
  have hpb := hf.isDivOn_pullback hφ
  refine ⟨(hf.fieldEquiv φ)⁻¹, inv_ne_zero hpb.1, fun _ => 0, by simp, by simp, fun w => ?_⟩
  obtain ⟨q, hq, hcen, -⟩ := H w
  have hfq : f.base q = p := by
    have : q ∈ f.base ⁻¹' {p} := by
      rw [hf.preimage_eq]
      exact specializes_iff_mem_closure.mp hq
    exact this
  have hqU : q ∈ f ⁻¹ᵁ U := by
    show f.base q ∈ U
    rw [hfq]
    exact hpU
  refine ⟨q, hq, hcen, f ⁻¹ᵁ U, hqU, 1, isUnit_one, fun Q hQ => ?_, ?_⟩
  swap
  · simp only [neg_zero, WithZero.exp_zero]
    exact (congrArg w.1 (map_one _)).trans (map_one _)
  rw [map_one, ordAt_one, ordAt_inv hpb.1, hpb.2 Q hQ, add_neg_cancel]

/-! ## The pushforward of divisors -/

/-- The pullback of an `ℝ`-divisor `G` of `Y` has the coefficient `G P` at the strict transform of `P`. -/
theorem pullbackR_apply_strictPrime (G : Divisor ℝ Y) (P : PrimeDivisor Y) :
    hf.pullbackR G (hf.strictPrime P) = G P := by
  classical
  induction G using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.zero_apply, Finsupp.zero_apply]
  | add G G' h h' => rw [map_add, Finsupp.add_apply, h, h', Finsupp.add_apply]
  | single Q c =>
    rw [hf.pullbackR_single, Finsupp.smul_apply, Divisor.toReal_apply,
      hf.pullback_apply_strictPrime, smul_eq_mul, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp

/-- The pushforward of divisors: the coefficient of a prime divisor `P` of `Y` is the coefficient of its strict transform. -/
def push {R : Type*} [Zero R] (D : Divisor R X) : Divisor R Y :=
  Finsupp.comapDomain hf.strictPrime D fun _ _ _ _ h => hf.strictPrime_injective h

/-- The coefficient of the pushforward of `D` at `P` is the coefficient of `D` at the strict transform of `P`. -/
theorem push_apply {R : Type*} [Zero R] (D : Divisor R X) (P : PrimeDivisor Y) :
    hf.push D P = D (hf.strictPrime P) :=
  Finsupp.comapDomain_apply _ _ _ _

/-- Each `ℝ`-divisor `D` of `X` is the pullback of its pushforward plus a multiple of `E`. -/
theorem eq_pullbackR_pushR_add (D : Divisor ℝ X) :
    D = hf.pullbackR (hf.push D) +
      (D E - hf.pullbackR (hf.push D) E) • Finsupp.single E 1 := by
  ext Q
  rcases hf.eq_or_exists_strictPrime Q with rfl | ⟨P, rfl⟩
  · rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
      add_sub_cancel]
  · rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne (hf.strictPrime_ne P),
      smul_zero, add_zero, hf.pullbackR_apply_strictPrime, hf.push_apply]

variable [IsAlgClosed k] (hH : IntersectionNumberBasics k) (hX : IsProjective X)
  (hS : X.IsSmooth) (I : IntersectionData X) (hYC : ∀ D : Divisor ℤ Y, IsCartier D)

include hH hX hS

/-- With H6, the pullback of a Cartier divisor of `Y` meets `E` with intersection number `0`. -/
theorem dot_pullback_exceptionalCurve {D : Divisor ℤ Y} (hD : IsCartier D) :
    I.dot (hf.pullback D).toReal hf.exceptionalCurve = 0 := by
  rw [I.dot_eq_of_isIntersectionNumber hH hX hS hf.dim_X (hf.isCartier_pullback hD)
    (hf.isIntersectionNumber_pullback_exceptionalCurve I hD), Int.cast_zero]

/-- With H6, the pullback of an `ℝ`-divisor of `Y` meets `E` with intersection number `0`. -/
theorem dot_pullbackR_exceptionalCurve (hYC : ∀ D : Divisor ℤ Y, IsCartier D) (D : Divisor ℝ Y) :
    I.dot (hf.pullbackR D) hf.exceptionalCurve = 0 := by
  induction D using Finsupp.induction_linear with
  | zero => rw [map_zero, dot_zero]
  | add D D' h h' =>
    rw [map_add, I.dot_add _ _ (hf.isRCartier_pullbackR hYC D) (hf.isRCartier_pullbackR hYC D'),
      h, h', add_zero]
  | single P c =>
    rw [hf.pullbackR_single, I.dot_smul _ _ (hf.isCartier_pullback (hYC _)).isRCartier_toReal,
      hf.dot_pullback_exceptionalCurve hH hX hS I (hYC _), mul_zero]

/-- The projection formula: the intersection number of the pullbacks of two `ℝ`-divisors of `Y` is their intersection number on `Y`. -/
theorem inter_pullbackR_pullbackR (D D' : Divisor ℝ Y) :
    inter I (hf.pullbackR D) (hf.pullbackR D') = inter (hf.intersectionData I hYC) D D' := by
  induction D' using Finsupp.induction_linear with
  | zero => rw [map_zero, inter_zero_right, inter_zero_right]
  | add D₁ D₂ h₁ h₂ => rw [map_add, inter_add_right, inter_add_right, h₁, h₂]
  | single P c =>
    have hP : height P.1 = 1 := (NormalVariety.coheight_eq_one_iff_height_eq_one hf.dim_Y).mp P.2
    have hsP : height (hf.strictPrime P).1 = 1 :=
      (NormalVariety.coheight_eq_one_iff_height_eq_one hf.dim_X).mp (hf.strictPrime P).2
    have hE : height E.1 = 1 := hf.exceptionalCurve.2
    have h0 : I.dot (hf.pullbackR D) ⟨E.1, hE⟩ = 0 :=
      hf.dot_pullbackR_exceptionalCurve hH hX hS I hYC D
    rw [hf.pullbackR_single, inter_smul_right, hf.pullback_single_one, Divisor.toReal_add,
      Divisor.toReal_single, Divisor.toReal_single, Int.cast_one, inter_add_right,
      inter_single_one_right _ _ hsP, inter_single_right, dif_pos hE, h0, mul_zero, add_zero,
      inter_single_right, dif_pos hP]
    rfl

/-! ## The pushforward of curve classes -/

/-- With H6, the pushforward of the class of `E` is zero. -/
theorem pushClass_curveClass_exceptionalCurve :
    hf.pushClass hYC (I.curveClass hf.exceptionalCurve) = 0 :=
  funext fun D => hf.dot_pullbackR_exceptionalCurve hH hX hS I hYC D.1

/-- With H6, the pushforward of curve classes maps `N₁(X)` onto `N₁(Y)`. -/
theorem map_pushClass_N₁ : I.N₁.map (hf.pushClass hYC) = (hf.intersectionData I hYC).N₁ := by
  rw [IntersectionData.N₁, IntersectionData.N₁, Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨C, rfl⟩, rfl⟩
    rcases hf.eq_or_exists_strictCurve C with rfl | ⟨C', rfl⟩
    · rw [hf.pushClass_curveClass_exceptionalCurve hH hX hS I hYC]
      exact zero_mem _
    · rw [hf.pushClass_curveClass_strictCurve I hYC]
      exact Submodule.subset_span ⟨C', rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨C, rfl⟩
    exact Submodule.subset_span
      ⟨_, ⟨hf.strictCurve C, rfl⟩, hf.pushClass_curveClass_strictCurve I hYC C⟩

/-- With H6, when each Weil divisor of `X` is Cartier and `E · E ≠ 0`, a class of `N₁(X)` whose pushforward is zero is a multiple of the class of `E`. -/
theorem exists_eq_smul_of_pushClass_eq_zero (hXC : ∀ D : Divisor ℤ X, IsCartier D)
    (hE2 : I.dot (Finsupp.single E 1) hf.exceptionalCurve ≠ 0) {z : CurveSpace X}
    (hz : z ∈ I.N₁) (h0 : hf.pushClass hYC z = 0) :
    ∃ c : ℝ, z = c • I.curveClass hf.exceptionalCurve := by
  have hR := isRCartier_of_forall_isCartier_single fun P => hXC (Finsupp.single P 1)
  have hRY := isRCartier_of_forall_isCartier_single fun P => hYC (Finsupp.single P 1)
  have hEc : IsRCartier (Finsupp.single E (1 : ℝ)) := hR _
  refine ⟨z ⟨_, hEc⟩ / I.dot (Finsupp.single E 1) hf.exceptionalCurve, funext fun D => ?_⟩
  obtain ⟨D, hD⟩ := D
  have hG : IsRCartier (hf.pullbackR (hf.push D)) := hf.isRCartier_pullbackR hYC _
  have hzG : z ⟨hf.pullbackR (hf.push D), hG⟩ = 0 := congrFun h0 ⟨hf.push D, hRY _⟩
  have hdec := hf.eq_pullbackR_pushR_add D
  have h1 : z ⟨D, hD⟩ = z ⟨hf.pullbackR (hf.push D), hG⟩ +
      (D E - hf.pullbackR (hf.push D) E) * z ⟨_, hEc⟩ := by
    rw [← I.apply_smul_of_mem_N₁ hz _ hEc, ← I.apply_add_of_mem_N₁ hz hG (hEc.smul _)]
    congr 1
    exact Subtype.ext hdec
  have h2 : I.dot D hf.exceptionalCurve =
      (D E - hf.pullbackR (hf.push D) E) * I.dot (Finsupp.single E 1) hf.exceptionalCurve := by
    conv_lhs => rw [hdec]
    rw [I.dot_add _ _ hG (hEc.smul _), I.dot_smul _ _ hEc,
      hf.dot_pullbackR_exceptionalCurve hH hX hS I hYC, zero_add]
  change z ⟨D, hD⟩ = z ⟨_, hEc⟩ / I.dot (Finsupp.single E 1) hf.exceptionalCurve *
    I.dot D hf.exceptionalCurve
  rw [h1, hzG, zero_add, h2]
  field_simp

/-- The drop of the Picard number. With H6, when each Weil divisor of `X` is Cartier and `E · E ≠ 0`, the space `N₁(X)` has one dimension more than the space `N₁(Y)` of the intersection numbers `intersectionData` on `Y`. -/
theorem finrank_N₁ (hXC : ∀ D : Divisor ℤ X, IsCartier D)
    (hE2 : I.dot (Finsupp.single E 1) hf.exceptionalCurve ≠ 0) :
    Module.finrank ℝ I.N₁ = Module.finrank ℝ (hf.intersectionData I hYC).N₁ + 1 := by
  have : FiniteDimensional ℝ I.N₁ := I.finiteDim
  have hR := isRCartier_of_forall_isCartier_single fun P => hXC (Finsupp.single P 1)
  let φ := (hf.pushClass hYC).domRestrict I.N₁
  have hrange : LinearMap.range φ = (hf.intersectionData I hYC).N₁ := by
    rw [LinearMap.range_domRestrict, hf.map_pushClass_N₁ hH hX hS I hYC]
  let v : I.N₁ := ⟨_, Submodule.subset_span ⟨hf.exceptionalCurve, rfl⟩⟩
  have hv : v ≠ 0 := fun h => hE2 (congrFun (congrArg Subtype.val h) ⟨_, hR _⟩)
  have hker : LinearMap.ker φ = ℝ ∙ v := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hx
      obtain ⟨c, hc⟩ := hf.exists_eq_smul_of_pushClass_eq_zero hH hX hS I hYC hXC hE2 x.2 hx
      exact ⟨c, Subtype.ext hc.symm⟩
    · rintro ⟨c, rfl⟩
      rw [map_smul]
      have : φ v = 0 := hf.pushClass_curveClass_exceptionalCurve hH hX hS I hYC
      rw [this, smul_zero]
  have h := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker, finrank_span_singleton hv, hrange] at h
  exact h.symm

end IsCurveContraction

end Surface

end MinimalModel
