/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.StalkFunctionField
import MinimalModel.Surface.CurveContraction
import MinimalModel.Surface.Intersection

/-!
# The intersection numbers on the target of the contraction of a curve

Let `f : X → Y` contract the prime divisor `E` of the normal surface `X` to the closed point `p` of the normal surface `Y` (`MinimalModel.Surface.IsCurveContraction`). Let `I` be intersection numbers on `X`, and let each Weil divisor of `Y` be Cartier, as on a smooth surface. This file builds intersection numbers on `Y` (`MinimalModel.Surface.IsCurveContraction.intersectionData`):

`D · C = f^* D · C̃`,

where `C̃` is the strict transform of the curve `C` and `f^*` is the `ℝ`-linear extension of the pullback of Cartier divisors (`MinimalModel.Surface.IsCurveContraction.pullbackR`).

The main step is that an intersection number `f^* D · C̃ = d` on `X`, in the sense of `IsIntersectionNumber`, is an intersection number `D · C = d` on `Y` (`MinimalModel.Surface.IsCurveContraction.isIntersectionNumber_of_pullback`). The morphism `f` is an isomorphism near the generic point of `C̃`, so it gives an isomorphism of the residue fields `κ(C) ≃ κ(C̃)`, over `k`, and a bijection of the places of `C` and `C̃` that keeps the degrees. A centre `q` of a place of `C̃` maps to a centre `f q` of the place of `C`. Near `f q` the divisor `D` has a local equation `φ`, and `f^* φ` is a local equation of `f^* D` near `q`. The local equation of `D + div g` near `f q` is `φ g`, and its value at the place is the value of the local equation on `X`, because the two differ by a unit of the stalk at `q`. This uses the algebraic Hartogs property of `X` at `q`.

The span of the curve classes of `Y` is in the image of the span of the curve classes of `X` by the pushforward `z ↦ (D ↦ z (f^* D))` (`MinimalModel.Surface.IsCurveContraction.pushClass`), so it has finite dimension.

This is step C2 of milestone S5.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-- On a normal variety, the image in the function field of a unit of the stalk at a prime divisor `P` has order zero along `P`. -/
private theorem ordAt_algebraMap_eq_zero_of_isUnit {X : NormalVariety k} {P : PrimeDivisor X}
    {s : X.toScheme.presheaf.stalk P.1} (hs : IsUnit s) :
    ordAt (algebraMap _ (FF X) s) P = 0 := by
  obtain ⟨t, ht⟩ := hs.exists_right_inv
  have h1 : algebraMap _ (FF X) s * algebraMap _ (FF X) t = 1 := by rw [← map_mul, ht, map_one]
  have hs0 : algebraMap _ (FF X) s ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have ht0 : algebraMap _ (FF X) t ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have h2 := (mem_stalkSubring_iff P hs0).mp (RingHom.mem_range_self _ s)
  have h3 := (mem_stalkSubring_iff P ht0).mp (RingHom.mem_range_self _ t)
  have h4 := ordAt_mul hs0 ht0 P
  rw [h1, ordAt_one] at h4
  omega

namespace Surface

namespace IsCurveContraction

variable {X Y : NormalVariety k} {f : X.toScheme ⟶ Y.toScheme} {E : PrimeDivisor X}
  {p : Y.toScheme} (hf : IsCurveContraction f E p)

include hf

/-! ## Residue fields -/

/-- The map `k → Γ(X, 𝒪_X)` is the map `k → Γ(Y, 𝒪_Y)` followed by the pullback by `f`. -/
theorem toΓ_apply (a : k) : X.toΓ a = f.appTop (Y.toΓ a) := by
  unfold NormalVariety.toΓ
  rw [← hf.comp_str, Scheme.Hom.comp_appTop]
  rfl

/-- The isomorphism `κ(f x) ≃ κ(x)` of residue fields given by `f` at a point `x` over `V`. -/
def residueEquiv (x : X.toScheme) (hx : x ∈ f ⁻¹ᵁ hf.V) :
    Y.toScheme.residueField (f.base x) ≃+* X.toScheme.residueField x :=
  IsLocalRing.ResidueField.mapEquiv (hf.stalkEquiv x hx)

/-- The isomorphism `residueEquiv` is compatible with the residue maps and the map of stalks of `f`. -/
theorem residueEquiv_residue (x : X.toScheme) (hx : x ∈ f ⁻¹ᵁ hf.V)
    (s : Y.toScheme.presheaf.stalk (f.base x)) :
    hf.residueEquiv x hx (Y.toScheme.residue (f.base x) s) =
      X.toScheme.residue x (f.stalkMap x s) :=
  rfl

/-- The isomorphism `residueEquiv` is compatible with the maps from `k`. -/
theorem residueEquiv_toResidueField (x : X.toScheme) (hx : x ∈ f ⁻¹ᵁ hf.V) (a : k) :
    hf.residueEquiv x hx (Y.toResidueField (f.base x) a) = X.toResidueField x a := by
  change hf.residueEquiv x hx (Y.toScheme.residue (f.base x)
      (Y.toScheme.presheaf.germ ⊤ (f.base x) trivial (Y.toΓ a))) =
    X.toScheme.residue x (X.toScheme.presheaf.germ ⊤ x trivial (X.toΓ a))
  rw [hf.residueEquiv_residue, hf.toΓ_apply]
  exact congrArg (X.toScheme.residue x).hom (Scheme.Hom.germ_stalkMap_apply f ⊤ x trivial (Y.toΓ a))

/-- The inverse of `residueEquiv` is compatible with the maps from `k`. -/
theorem residueEquiv_symm_toResidueField (x : X.toScheme) (hx : x ∈ f ⁻¹ᵁ hf.V) (a : k) :
    (hf.residueEquiv x hx).symm (X.toResidueField x a) = Y.toResidueField (f.base x) a := by
  rw [RingEquiv.symm_apply_eq, hf.residueEquiv_toResidueField]

/-! ## Places -/

variable (C : Curve X) (hC : C.1 ∈ f ⁻¹ᵁ hf.V) (hC' : height (f.base C.1) = 1)

/-- The bijection of the places of the image `f C` of a curve `C` over `V` and the places of `C`. A place `w` of `f C` gives the place `w ∘ τ⁻¹` of `C`, where `τ : κ(f C) ≃ κ(C)` is the isomorphism of residue fields. -/
def placeEquiv : Place (⟨f.base C.1, hC'⟩ : Curve Y) ≃ Place C where
  toFun w := ⟨w.1.comap (hf.residueEquiv C.1 hC).symm.toRingHom, fun a ha => by
      rw [Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        hf.residueEquiv_symm_toResidueField]
      exact w.2.1 a ha,
    by
      obtain ⟨π, hπ⟩ := w.2.2
      refine ⟨hf.residueEquiv C.1 hC π, ?_⟩
      rw [Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.symm_apply_apply]
      exact hπ⟩
  invFun w := ⟨w.1.comap (hf.residueEquiv C.1 hC).toRingHom, fun a ha => by
      rw [Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        hf.residueEquiv_toResidueField]
      exact w.2.1 a ha,
    by
      obtain ⟨π, hπ⟩ := w.2.2
      refine ⟨(hf.residueEquiv C.1 hC).symm π, ?_⟩
      rw [Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.apply_symm_apply]
      exact hπ⟩
  left_inv w := Subtype.ext (Valuation.ext fun r => by
    simp only [Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    exact congrArg (fun t => w.1 t) ((hf.residueEquiv C.1 hC).symm_apply_apply r))
  right_inv w := Subtype.ext (Valuation.ext fun r => by
    simp only [Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    exact congrArg (fun t => w.1 t) ((hf.residueEquiv C.1 hC).apply_symm_apply r))

/-- The place `placeEquiv w` of `C` is `w ∘ τ⁻¹`. -/
theorem placeEquiv_apply (w : Place (⟨f.base C.1, hC'⟩ : Curve Y))
    (r : X.toScheme.residueField C.1) :
    (hf.placeEquiv C hC hC' w).1 r = w.1 ((hf.residueEquiv C.1 hC).symm r) :=
  rfl

/-- The place `placeEquiv w` takes the value `w r` at `τ r`. -/
theorem placeEquiv_apply_residueEquiv (w : Place (⟨f.base C.1, hC'⟩ : Curve Y))
    (r : Y.toScheme.residueField (f.base C.1)) :
    (hf.placeEquiv C hC hC' w).1 (hf.residueEquiv C.1 hC r) = w.1 r := by
  rw [placeEquiv_apply, RingEquiv.symm_apply_apply]

/-- The bijection of places keeps the degrees. -/
theorem degree_placeEquiv (w : Place (⟨f.base C.1, hC'⟩ : Curve Y)) :
    (hf.placeEquiv C hC hC' w).degree = w.degree := by
  unfold Place.degree
  congr 1
  ext n
  constructor
  · rintro ⟨a, ha1, ha2⟩
    refine ⟨fun i => (hf.residueEquiv C.1 hC).symm (a i), fun i => ha1 i, fun c hc => ?_⟩
    have h := ha2 c hc
    rw [placeEquiv_apply, map_sum] at h
    simp only [map_mul, hf.residueEquiv_symm_toResidueField] at h
    exact h
  · rintro ⟨a, ha1, ha2⟩
    refine ⟨fun i => hf.residueEquiv C.1 hC (a i), fun i => ?_, fun c hc => ?_⟩
    · rw [placeEquiv_apply_residueEquiv]
      exact ha1 i
    · have h := ha2 c hc
      rw [placeEquiv_apply, map_sum]
      simp only [map_mul, hf.residueEquiv_symm_toResidueField, RingEquiv.symm_apply_apply]
      exact h

/-! ## Intersection numbers -/

include hC in
/-- Let `C` be a curve of `X` over `V`. An intersection number `f^* D · C = d` on `X` is an intersection number `D · f C = d` on `Y`. -/
theorem isIntersectionNumber_of_pullback_aux {D : Divisor ℤ Y} (hD : IsCartier D) {d : ℤ}
    (h : IsIntersectionNumber (hf.pullback D) C d) :
    IsIntersectionNumber D ⟨f.base C.1, hC'⟩ d := by
  obtain ⟨g, hg, e, he, hd, H⟩ := h
  have hCc : coheight C.1 = 1 :=
    (NormalVariety.coheight_eq_one_iff_height_eq_one hf.dim_X).mpr C.2
  have hfCc : coheight (f.base C.1) = 1 := (hf.coheight_map C.1 hC).trans hCc
  let Cx : PrimeDivisor X := ⟨C.1, hCc⟩
  let Cy : PrimeDivisor Y := ⟨f.base C.1, hfCc⟩
  let eqv := hf.placeEquiv C hC hC'
  refine ⟨hf.fieldEquiv.symm g, (map_ne_zero _).mpr hg, fun w => e (eqv w), ?_, ?_,
    fun w => ?_⟩
  · exact he.preimage eqv.injective.injOn
  · rw [hd, ← finsum_comp_equiv eqv]
    simp only [eqv, hf.degree_placeEquiv]
  obtain ⟨q, hq, hcen, U, hqU, s, hs, hsD, hsw⟩ := H (eqv w)
  obtain ⟨U', hqU', φ, hφ⟩ := hD (f.base q)
  have hφ0 := hφ.1
  have hσφ0 : hf.fieldEquiv φ ≠ 0 := (map_ne_zero _).mpr hφ0
  have hfq : f.base C.1 ⤳ f.base q := hq.map f.base.hom.continuous
  have hCU : C.1 ∈ U := hq.mem_open U.isOpen hqU
  have hCU' : C.1 ∈ f ⁻¹ᵁ U' := hfq.mem_open U'.isOpen hqU'
  have hpb := hf.isDivOn_pullback hφ
  set ψ := φ * hf.fieldEquiv.symm g with hψ
  have hψ0 : ψ ≠ 0 := mul_ne_zero hφ0 ((map_ne_zero _).mpr hg)
  have hσψ : hf.fieldEquiv ψ = hf.fieldEquiv φ * g := by
    rw [hψ, map_mul, RingEquiv.apply_symm_apply]
  -- The order of `ψ` along the curve `f C` is zero.
  have hord : ordAt ψ Cy = 0 := by
    have h1 := hf.ord_fieldEquiv C.1 hC hCc ψ
    change Scheme.ord ψ (f.base C.1) = 0
    rw [← h1, hσψ]
    change ordAt (hf.fieldEquiv φ * g) Cx = 0
    rw [ordAt_mul hσφ0 hg, ← hpb.2 Cx hCU', hsD Cx hCU]
    exact ordAt_algebraMap_eq_zero_of_isUnit (P := Cx) hs
  -- So `ψ` is a unit of the stalk at `f C`.
  obtain ⟨sY, hsY⟩ := (mem_stalkSubring_iff Cy hψ0).mpr hord.ge
  obtain ⟨tY, htY⟩ := (mem_stalkSubring_iff Cy (inv_ne_zero hψ0)).mpr
    (by rw [ordAt_inv hψ0, hord, neg_zero])
  have hinjY := IsFractionRing.injective (Y.toScheme.presheaf.stalk (f.base C.1)) (FF Y)
  have hsYu : IsUnit sY := IsUnit.of_mul_eq_one tY (hinjY (by
    change algebraMap _ (FF Y) (sY * tY) = algebraMap _ (FF Y) 1
    rw [map_mul, map_one, hsY, htY, mul_inv_cancel₀ hψ0]))
  refine ⟨f.base q, hfq, ?_, U', hqU', sY, hsYu, fun Q hQ => ?_, ?_⟩
  · -- The image of the centre is the centre.
    obtain ⟨hc1, hc2⟩ := hcen
    have key : ∀ t : Y.toScheme.presheaf.stalk (f.base q),
        w.1 ((Y.toScheme.presheaf.stalkSpecializes hfq ≫ Y.toScheme.residue (f.base C.1)).hom t) =
          (eqv w).1 ((X.toScheme.presheaf.stalkSpecializes hq ≫ X.toScheme.residue C.1).hom
            (f.stalkMap q t)) := by
      intro t
      rw [← hf.placeEquiv_apply_residueEquiv C hC hC' w]
      congr 1
      rw [CommRingCat.hom_comp, CommRingCat.hom_comp, RingHom.comp_apply, RingHom.comp_apply,
        hf.residueEquiv_residue, ← f.stalkSpecializes_stalkMap_apply C.1 q hq]
    refine ⟨fun t => (key t).trans_le (hc1 _), fun t ht => (key t).trans_lt (hc2 _ ?_)⟩
    exact (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
      (IsLocalRing.mem_maximalIdeal _).mp ht (isUnit_of_map_unit (f.stalkMap q).hom t hu)
  · -- The local equation of `D + div g` near `f q`.
    rw [hsY, hψ, ordAt_mul hφ0 ((map_ne_zero _).mpr hg), hφ.2 Q hQ]
  · -- The value of the local equation at the place.
    have hs0 : algebraMap _ (FF X) s ≠ 0 := fun h0 => by
      have := ordAt_algebraMap_eq_zero_of_isUnit (P := Cx) hs
      obtain ⟨t, ht⟩ := hs.exists_right_inv
      have h1 := congrArg (algebraMap _ (FF X)) ht
      rw [map_mul, map_one] at h1
      change algebraMap _ (FF X) s * _ = 1 at h1
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    set ρ := hf.fieldEquiv φ * g * (algebraMap _ (FF X) s)⁻¹ with hρ
    have hρ0 : ρ ≠ 0 := mul_ne_zero (mul_ne_zero hσφ0 hg) (inv_ne_zero hs0)
    have hρord : ∀ Q : PrimeDivisor X, Q.1 ⤳ q → ordAt ρ Q = 0 := fun Q hQ => by
      have hQU : Q.1 ∈ U := hQ.mem_open U.isOpen hqU
      have hQU' : Q.1 ∈ f ⁻¹ᵁ U' := (hQ.map f.base.hom.continuous).mem_open U'.isOpen hqU'
      rw [hρ, ordAt_mul (mul_ne_zero hσφ0 hg) (inv_ne_zero hs0), ordAt_mul hσφ0 hg,
        ordAt_inv hs0, ← hpb.2 Q hQU', ← hsD Q hQU, add_neg_cancel]
    obtain ⟨u, hu⟩ := exists_algebraMap_stalk_eq_of_ordAt_nonneg q fun Q hQ => (hρord Q hQ).ge
    obtain ⟨u', hu'⟩ := exists_algebraMap_stalk_eq_of_ordAt_nonneg q fun Q hQ => by
      rw [ordAt_inv hρ0, hρord Q hQ, neg_zero]
    have hinjq := IsFractionRing.injective (X.toScheme.presheaf.stalk q) (FF X)
    have hinjC := IsFractionRing.injective (X.toScheme.presheaf.stalk C.1) (FF X)
    have huu' : u * u' = 1 := hinjq (by rw [map_mul, map_one, hu, hu', mul_inv_cancel₀ hρ0])
    have hs' : f.stalkMap C.1 sY = s * X.toScheme.presheaf.stalkSpecializes hq u := hinjC (by
      rw [← hf.fieldEquiv_algebraMap, hsY, hσψ, map_mul, algebraMap_stalkSpecializes, hu, hρ]
      field_simp)
    have hv : ∀ a : X.toScheme.presheaf.stalk q,
        (eqv w).1 (X.toScheme.residue C.1 (X.toScheme.presheaf.stalkSpecializes hq a)) ≤ 1 :=
      fun a => hcen.1 a
    have hvu : (eqv w).1 (X.toScheme.residue C.1 (X.toScheme.presheaf.stalkSpecializes hq u)) = 1 := by
      have h1 := hv u
      have h2 := hv u'
      have h3 : (eqv w).1 (X.toScheme.residue C.1 (X.toScheme.presheaf.stalkSpecializes hq u)) *
          (eqv w).1 (X.toScheme.residue C.1 (X.toScheme.presheaf.stalkSpecializes hq u')) = 1 := by
        rw [← map_mul, ← map_mul, ← map_mul, huu', map_one, map_one, map_one]
      refine le_antisymm h1 ?_
      calc (1 : VZ) = _ := h3.symm
        _ ≤ _ := mul_le_of_le_one_right' h2
    change w.1 (Y.toScheme.residue (f.base C.1) sY) = _
    rw [← hf.placeEquiv_apply_residueEquiv C hC hC' w, hf.residueEquiv_residue, hs', map_mul,
      map_mul, hvu, mul_one]
    exact hsw

/-- An intersection number `f^* D · C̃ = d` on `X`, where `C̃` is the strict transform of a curve `C` of `Y`, is an intersection number `D · C = d` on `Y`. -/
theorem isIntersectionNumber_of_pullback {D : Divisor ℤ Y} (hD : IsCartier D) (C : Curve Y)
    {d : ℤ} (h : IsIntersectionNumber (hf.pullback D) (hf.strictCurve C) d) :
    IsIntersectionNumber D C d := by
  have hC : (hf.strictCurve C).1 ∈ f ⁻¹ᵁ hf.V := hf.mem_preimage_V (hf.strictPrime_ne _)
  have hC' : height (f.base (hf.strictCurve C).1) = 1 := by
    rw [hf.map_strictCurve]
    exact C.2
  have e : (⟨f.base (hf.strictCurve C).1, hC'⟩ : Curve Y) = C :=
    Subtype.ext (hf.map_strictCurve C)
  rw [← e]
  exact hf.isIntersectionNumber_of_pullback_aux _ hC hC' hD h

/-! ## The pullback of `ℝ`-divisors -/

/-- The pullback of `ℝ`-divisors: the `ℝ`-linear map that sends a prime divisor `P` of `Y` to the pullback of the divisor `P`. When `P` is Cartier, its pullback is the pullback of Cartier divisors. -/
def pullbackR : Divisor ℝ Y →ₗ[ℝ] Divisor ℝ X :=
  Finsupp.linearCombination ℝ fun P => (hf.pullback (Finsupp.single P 1)).toReal

/-- The pullback of `c P` is `c` times the pullback of `P`. -/
theorem pullbackR_single (P : PrimeDivisor Y) (c : ℝ) :
    hf.pullbackR (Finsupp.single P c) = c • (hf.pullback (Finsupp.single P 1)).toReal :=
  Finsupp.linearCombination_single _ _ _

/-- When each Weil divisor of `Y` is Cartier, the pullback of `ℝ`-divisors extends the pullback of Cartier divisors. -/
theorem pullbackR_toReal (hYC : ∀ D : Divisor ℤ Y, IsCartier D) (D : Divisor ℤ Y) :
    hf.pullbackR D.toReal = (hf.pullback D).toReal := by
  induction D using Finsupp.induction_linear with
  | zero => rw [Divisor.toReal_zero, map_zero, hf.pullback_zero, Divisor.toReal_zero]
  | add D D' h h' =>
    rw [Divisor.toReal_add, map_add, h, h', hf.pullback_add (hYC D) (hYC D'), Divisor.toReal_add]
  | single P n =>
    have e : Finsupp.single P n = n • Finsupp.single P (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [Divisor.toReal_single, hf.pullbackR_single, e, hf.pullback_zsmul (hYC _),
      Divisor.toReal_zsmul]

/-- When each Weil divisor of `Y` is Cartier, the pullback of an `ℝ`-divisor is `ℝ`-Cartier. -/
theorem isRCartier_pullbackR (hYC : ∀ D : Divisor ℤ Y, IsCartier D) (D : Divisor ℝ Y) :
    IsRCartier (hf.pullbackR D) := by
  induction D using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact IsRCartier.zero
  | add D D' h h' => rw [map_add]; exact h.add h'
  | single P c =>
    rw [hf.pullbackR_single]
    exact (hf.isCartier_pullback (hYC _)).isRCartier_toReal.smul c

/-! ## The intersection numbers on `Y` -/

/-- The pushforward of curve classes: a function `z` on the `ℝ`-Cartier divisors of `X` gives the function `D ↦ z (f^* D)` on the `ℝ`-Cartier divisors of `Y`. -/
def pushClass (hYC : ∀ D : Divisor ℤ Y, IsCartier D) : CurveSpace X →ₗ[ℝ] CurveSpace Y :=
  LinearMap.funLeft ℝ ℝ fun D : RCartier Y =>
    (⟨hf.pullbackR D.1, hf.isRCartier_pullbackR hYC D.1⟩ : RCartier X)

/-- The value of the pushforward of a class `z` on `D` is the value of `z` on `f^* D`. -/
theorem pushClass_apply (hYC : ∀ D : Divisor ℤ Y, IsCartier D) (z : CurveSpace X) (D : RCartier Y) :
    hf.pushClass hYC z D = z ⟨hf.pullbackR D.1, hf.isRCartier_pullbackR hYC D.1⟩ :=
  rfl

/-- The intersection numbers on `Y` given by intersection numbers `I` on `X`: `D · C = f^* D · C̃`, where `C̃` is the strict transform of `C`. Each Weil divisor of `Y` is asked to be Cartier, as on a smooth surface. -/
def intersectionData (I : IntersectionData X) (hYC : ∀ D : Divisor ℤ Y, IsCartier D) :
    IntersectionData Y where
  dot D C := I.dot (hf.pullbackR D) (hf.strictCurve C)
  dot_cartier D hD C := by
    obtain ⟨d, hd, hdot⟩ := I.dot_cartier _ (hf.isCartier_pullback hD) (hf.strictCurve C)
    refine ⟨d, hf.isIntersectionNumber_of_pullback hD C hd, ?_⟩
    show I.dot (hf.pullbackR D.toReal) _ = _
    rw [hf.pullbackR_toReal hYC]
    exact hdot
  dot_add D D' _ _ C := by
    show I.dot (hf.pullbackR (D + D')) _ = I.dot (hf.pullbackR D) _ + I.dot (hf.pullbackR D') _
    rw [map_add]
    exact I.dot_add _ _ (hf.isRCartier_pullbackR hYC D) (hf.isRCartier_pullbackR hYC D') _
  dot_smul r D _ C := by
    show I.dot (hf.pullbackR (r • D)) _ = r * I.dot (hf.pullbackR D) _
    rw [map_smul]
    exact I.dot_smul _ _ (hf.isRCartier_pullbackR hYC D) _
  finiteDim := by
    have := I.finiteDim
    refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℝ (Set.range
      fun C : Curve X => fun D : RCartier X => I.dot D.1 C)).map (hf.pushClass hYC)) ?_
    rw [Submodule.span_le]
    rintro _ ⟨C, rfl⟩
    exact Submodule.mem_map.mpr ⟨_, Submodule.subset_span ⟨hf.strictCurve C, rfl⟩, rfl⟩

/-- The intersection number `D · C` on `Y` is `f^* D · C̃`. -/
theorem dot_intersectionData (I : IntersectionData X) (hYC : ∀ D : Divisor ℤ Y, IsCartier D)
    (D : Divisor ℝ Y) (C : Curve Y) :
    (hf.intersectionData I hYC).dot D C = I.dot (hf.pullbackR D) (hf.strictCurve C) :=
  rfl

/-- The pushforward of the class of the strict transform of `C` is the class of `C`. -/
theorem pushClass_curveClass_strictCurve (I : IntersectionData X)
    (hYC : ∀ D : Divisor ℤ Y, IsCartier D) (C : Curve Y) :
    hf.pushClass hYC (I.curveClass (hf.strictCurve C)) = (hf.intersectionData I hYC).curveClass C :=
  rfl

end IsCurveContraction

end Surface

end MinimalModel
