/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.BlowUpPlaneHartogs
import MinimalModel.Fidelity.BlowUpPlaneIntersection
import MinimalModel.Fidelity.ProjectiveLineDegree
import MinimalModel.Fidelity.ProjectivePlaneLength
import MinimalModel.Fidelity.ProjectivePlanePlaces
import MinimalModel.ForMathlib.ProductFormula
import MinimalModel.ForMathlib.StalkFunctionField
import MinimalModel.Surface.Hartogs
import MinimalModel.Surface.Points

/-!
# The intersection number of a divisor and a curve is unique on `ℙ²` and `F₁`

Let `k` be an algebraically closed field of characteristic zero. This file proves part 1 of the hypothesis H6 (`IntersectionNumberBasics`) on `ℙ²` and on `F₁`: a divisor `D` and a curve `C` have at most one intersection number (`MinimalModel.IsIntersectionNumber.eq_projectivePlane` and `MinimalModel.IsIntersectionNumber.eq_blowUpPlane`).

The general theorem is `MinimalModel.IsIntersectionNumber.eq`. It applies to a surface `X` with the Hartogs property at each point, and to a curve `C` whose residue field is essentially of finite type over `k`, of transcendence degree at most one. Each normal variety has the Hartogs property at each point (`MinimalModel.NormalVariety.isHartogsAt`), so `MinimalModel.IsIntersectionNumber.eq_of_residueField` needs only the condition on `C`. Let `d` and `d'` be two intersection numbers of `D` and `C`. They come from rational functions `g` and `g'`, orders `e` and `e'`, and local equations `s` and `s'`.

* A place `w` of `C` has at most one centre, because `X` is separated over `k` (`MinimalModel.IsPlaceCentre.eq`). So the local equations `s` and `s'` at `w` are local equations near the same point `p`.
* The function `s' g / (s g')` has order zero along each prime divisor through `p`. By the Hartogs property at `p`, it is a unit of the stalk at `p`, and `w` is one on it.
* The function `g' / g` has order zero along `C`. So it is a unit `a` of the stalk at `C`, and `e w - e' w = log (w a)`.
* Each place has degree one, because the residue field of `w` is `k`. By the product formula (`Valuation.finsum_log_eq_zero`), the sum of `log (w a)` over the places is zero. So `d = d'`.
-/

universe u

open AlgebraicGeometry CategoryTheory Order WithZero

noncomputable section

namespace MinimalModel

section General

variable {k : Type u} [Field k] {X : NormalVariety k}

/-- The order of the inverse is minus the order. -/
private theorem ordAt_inv_eq {f : FF X} (hf : f ≠ 0) (P : PrimeDivisor X) :
    ordAt f⁻¹ P = -ordAt f P := by
  have h := ordAt_mul hf (inv_ne_zero hf) P
  rw [mul_inv_cancel₀ hf, ordAt_one] at h
  omega

/-- The image of a unit of the stalk at a prime divisor has order zero there. -/
private theorem ordAt_algebraMap_of_isUnit {x : X.toScheme} (hx : coheight x = 1)
    {a : X.toScheme.presheaf.stalk x} (ha : IsUnit a) :
    ordAt (algebraMap (X.toScheme.presheaf.stalk x) (FF X) a) ⟨x, hx⟩ = 0 := by
  obtain ⟨u, rfl⟩ := ha
  have h1 : algebraMap _ (FF X) (u : X.toScheme.presheaf.stalk x) *
      algebraMap _ (FF X) (↑u⁻¹ : X.toScheme.presheaf.stalk x) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have h0 := left_ne_zero_of_mul_eq_one h1
  have h0' := right_ne_zero_of_mul_eq_one h1
  have e := ordAt_mul h0 h0' ⟨x, hx⟩
  rw [h1, ordAt_one ⟨x, hx⟩] at e
  have a1 := (mem_stalkSubring_iff ⟨x, hx⟩ h0).mp (RingHom.mem_range.mpr ⟨_, rfl⟩)
  have a2 := (mem_stalkSubring_iff ⟨x, hx⟩ h0').mp (RingHom.mem_range.mpr ⟨_, rfl⟩)
  omega

/-- A place of a curve of `X` has at most one centre, because `X` is separated over `k`. -/
theorem IsPlaceCentre.eq {C : Curve X} {w : Place C} {p p' : X.toScheme} {h : C.1 ⤳ p}
    {h' : C.1 ⤳ p'} (hp : IsPlaceCentre w p h) (hp' : IsPlaceCentre w p' h') : p = p' :=
  Scheme.eq_of_specializes_valuation_le_one X.str (IsSeparated.valuativeCriterion X.str) C.1 w.1
    h h' hp.1 hp.2 hp'.1 hp'.2

variable [IsAlgClosed k] [CharZero k]

/-- Let `X` be a surface with the Hartogs property at each point. Let `C` be a curve of `X` whose residue field is essentially of finite type over `k`, of transcendence degree at most one. Then a divisor `D` has at most one intersection number with `C`. -/
theorem IsIntersectionNumber.eq (hX : X.dim = 2) (hH : ∀ x : X.toScheme, IsHartogsAt x)
    {C : Curve X}
    (hC : letI := (X.toResidueField C.1).toAlgebra
      Algebra.EssFiniteType k (X.toScheme.residueField C.1) ∧
        Algebra.trdeg k (X.toScheme.residueField C.1) ≤ 1)
    {D : Divisor ℤ X} {d d' : ℤ} (hd : IsIntersectionNumber D C d)
    (hd' : IsIntersectionNumber D C d') : d = d' := by
  let : Algebra k (X.toScheme.residueField C.1) := (X.toResidueField C.1).toAlgebra
  obtain ⟨hess, htr⟩ := hC
  have := hess
  obtain ⟨g, hg, e, hfin, rfl, hloc⟩ := hd
  obtain ⟨g', hg', e', hfin', rfl, hloc'⟩ := hd'
  rcases isEmpty_or_nonempty (Place C) with hE | hN
  · rw [finsum_of_isEmpty, finsum_of_isEmpty]
  obtain ⟨w₀⟩ := hN
  have hP : coheight C.1 = 1 := (NormalVariety.coheight_eq_one_iff_height_eq_one hX).mpr C.2
  -- The functions `g` and `g'` have the same order along `C`.
  have hgg : ordAt g' ⟨C.1, hP⟩ = ordAt g ⟨C.1, hP⟩ := by
    obtain ⟨p₀, h₀, -, U₀, hU₀, s₀, hs₀, hD₀, -⟩ := hloc w₀
    obtain ⟨p₁, h₁, -, U₁, hU₁, s₁, hs₁, hD₁, -⟩ := hloc' w₀
    have e₀ := hD₀ ⟨C.1, hP⟩ (h₀.mem_open U₀.isOpen hU₀)
    have e₁ := hD₁ ⟨C.1, hP⟩ (h₁.mem_open U₁.isOpen hU₁)
    rw [ordAt_algebraMap_of_isUnit hP hs₀] at e₀
    rw [ordAt_algebraMap_of_isUnit hP hs₁] at e₁
    omega
  -- So `g' / g` is the image of a unit `a` of the stalk at `C`.
  have hr0 : g' * g⁻¹ ≠ 0 := mul_ne_zero hg' (inv_ne_zero hg)
  have hr : ordAt (g' * g⁻¹) ⟨C.1, hP⟩ = 0 := by
    rw [ordAt_mul hg' (inv_ne_zero hg) ⟨C.1, hP⟩, ordAt_inv_eq hg ⟨C.1, hP⟩]
    omega
  have hr' : ordAt (g' * g⁻¹)⁻¹ ⟨C.1, hP⟩ = 0 := by
    rw [ordAt_inv_eq hr0 ⟨C.1, hP⟩, hr, neg_zero]
  obtain ⟨a, ha⟩ : ∃ a : X.toScheme.presheaf.stalk C.1, algebraMap _ (FF X) a = g' * g⁻¹ :=
    RingHom.mem_range.mp ((mem_stalkSubring_iff ⟨C.1, hP⟩ hr0).mpr hr.ge)
  obtain ⟨b, hb⟩ : ∃ b : X.toScheme.presheaf.stalk C.1, algebraMap _ (FF X) b = (g' * g⁻¹)⁻¹ :=
    RingHom.mem_range.mp ((mem_stalkSubring_iff ⟨C.1, hP⟩ (inv_ne_zero hr0)).mpr hr'.ge)
  have hab : a * b = 1 := IsFractionRing.injective (X.toScheme.presheaf.stalk C.1) (FF X) (by
    rw [map_mul, ha, hb, mul_inv_cancel₀ hr0, map_one])
  have hρa : (X.toScheme.residue C.1).hom a ≠ 0 :=
    ((IsUnit.of_mul_eq_one b hab).map (X.toScheme.residue C.1).hom).ne_zero
  -- At each place `w`, the difference of the orders is the order of `a`.
  have hlog : ∀ w : Place C, e w - e' w = log (w.1 ((X.toScheme.residue C.1).hom a)) := by
    intro w
    obtain ⟨p, h, hc, U, hpU, s, hs, hD, hw⟩ := hloc w
    obtain ⟨p', h', hc', U', hpU', s', hs', hD', hw'⟩ := hloc' w
    rw [hc'.eq hc] at hpU'
    have hs0 : algebraMap _ (FF X) s ≠ 0 := (hs.map (algebraMap _ (FF X))).ne_zero
    have hs0' : algebraMap _ (FF X) s' ≠ 0 := (hs'.map (algebraMap _ (FF X))).ne_zero
    have hq0 : algebraMap _ (FF X) s * g' ≠ 0 := mul_ne_zero hs0 hg'
    have hp0 : algebraMap _ (FF X) s' * g ≠ 0 := mul_ne_zero hs0' hg
    obtain ⟨u, hu⟩ : ∃ u : FF X,
        u = algebraMap _ (FF X) s' * g * (algebraMap _ (FF X) s * g')⁻¹ := ⟨_, rfl⟩
    have hu0 : u ≠ 0 := by
      rw [hu]
      exact mul_ne_zero hp0 (inv_ne_zero hq0)
    have hord : ∀ Q : PrimeDivisor X, Q.1 ⤳ p → ordAt u Q = 0 := fun Q hQ => by
      have e₁ := hD Q (hQ.mem_open U.isOpen hpU)
      have e₂ := hD' Q (hQ.mem_open U'.isOpen hpU')
      rw [hu, ordAt_mul hp0 (inv_ne_zero hq0), ordAt_inv_eq hq0, ordAt_mul hs0' hg,
        ordAt_mul hs0 hg']
      omega
    have hord' : ∀ Q : PrimeDivisor X, Q.1 ⤳ p → ordAt u⁻¹ Q = 0 := fun Q hQ => by
      rw [ordAt_inv_eq hu0, hord Q hQ, neg_zero]
    -- By the Hartogs property at `p`, the function `u` is a unit of the stalk at `p`.
    obtain ⟨c, hc1⟩ : ∃ c : X.toScheme.presheaf.stalk p, algebraMap _ (FF X) c = u :=
      RingHom.mem_range.mp (hH p u hu0 fun Q hQ => (hord Q hQ).ge)
    obtain ⟨c', hc2⟩ : ∃ c : X.toScheme.presheaf.stalk p, algebraMap _ (FF X) c = u⁻¹ :=
      RingHom.mem_range.mp (hH p u⁻¹ (inv_ne_zero hu0) fun Q hQ => (hord' Q hQ).ge)
    have hcu : algebraMap _ (FF X) ((X.toScheme.presheaf.stalkSpecializes h).hom c) = u :=
      (algebraMap_stalkSpecializes h c).trans hc1
    have hcu' : algebraMap _ (FF X) ((X.toScheme.presheaf.stalkSpecializes h).hom c') = u⁻¹ :=
      (algebraMap_stalkSpecializes h c').trans hc2
    have hst : s' = s * a * (X.toScheme.presheaf.stalkSpecializes h).hom c := by
      refine IsFractionRing.injective (X.toScheme.presheaf.stalk C.1) (FF X) ?_
      rw [map_mul, map_mul, hcu, ha, hu]
      calc algebraMap _ (FF X) s' = algebraMap _ (FF X) s' *
          (algebraMap _ (FF X) s * (algebraMap _ (FF X) s)⁻¹) * (g' * g'⁻¹) * (g * g⁻¹) := by
            rw [mul_inv_cancel₀ hs0, mul_inv_cancel₀ hg', mul_inv_cancel₀ hg, mul_one, mul_one,
              mul_one]
        _ = _ := by ring
    have ht1 : w.1 ((X.toScheme.residue C.1).hom
        ((X.toScheme.presheaf.stalkSpecializes h).hom c)) = 1 := by
      have hcc : (X.toScheme.presheaf.stalkSpecializes h).hom c *
          (X.toScheme.presheaf.stalkSpecializes h).hom c' = 1 :=
        IsFractionRing.injective (X.toScheme.presheaf.stalk C.1) (FF X) (by
          rw [map_mul, hcu, hcu', mul_inv_cancel₀ hu0, map_one])
      have h1 : w.1 ((X.toScheme.residue C.1).hom
          ((X.toScheme.presheaf.stalkSpecializes h).hom c)) ≤ 1 := hc.1 c
      have h2 : w.1 ((X.toScheme.residue C.1).hom
          ((X.toScheme.presheaf.stalkSpecializes h).hom c')) ≤ 1 := hc.1 c'
      have h3 : w.1 ((X.toScheme.residue C.1).hom
            ((X.toScheme.presheaf.stalkSpecializes h).hom c)) *
          w.1 ((X.toScheme.residue C.1).hom
            ((X.toScheme.presheaf.stalkSpecializes h).hom c')) = 1 := by
        rw [← map_mul, ← map_mul, hcc, map_one, map_one]
      refine le_antisymm h1 ?_
      calc (1 : VZ) = _ := h3.symm
        _ ≤ _ := mul_le_of_le_one_right' h2
    have hw2 : w.1 ((X.toScheme.residue C.1).hom s') =
        w.1 ((X.toScheme.residue C.1).hom s) * w.1 ((X.toScheme.residue C.1).hom a) := by
      rw [hst]
      simp only [map_mul, ht1, mul_one]
    rw [hw', hw] at hw2
    obtain ⟨m, hm⟩ : ∃ m : ℤ, w.1 ((X.toScheme.residue C.1).hom a) = exp m :=
      ⟨_, (exp_log ((Valuation.ne_zero_iff _).mpr hρa)).symm⟩
    rw [hm, ← exp_add, exp_inj] at hw2
    rw [hm, log_exp]
    omega
  -- Each place has degree one, and the product formula gives `d = d'`.
  have hdeg : ∀ w : Place C, w.degree = 1 := fun w =>
    Place.degree_eq_one w fun x hx =>
      Valuation.exists_sub_algebraMap_lt_one_of_trdeg_le_one htr w.1 w.2.1 w.2.2 hx
  have hprod : ∑ᶠ w : Place C, log (w.1 ((X.toScheme.residue C.1).hom a)) = 0 :=
    Valuation.finsum_log_eq_zero htr hρa
  have hsum : ∑ᶠ w, e w - ∑ᶠ w, e' w = 0 := by
    rw [← finsum_sub_distrib hfin hfin']
    exact (finsum_congr hlog).trans hprod
  simp only [hdeg, Nat.cast_one, mul_one]
  linarith

/-- Let `X` be a surface. Let `C` be a curve of `X` whose residue field is essentially of finite type over `k`, of transcendence degree at most one. Then a divisor `D` has at most one intersection number with `C`. This is `MinimalModel.IsIntersectionNumber.eq`, where the Hartogs property comes from `MinimalModel.NormalVariety.isHartogsAt`. -/
theorem IsIntersectionNumber.eq_of_residueField (hX : X.dim = 2) {C : Curve X}
    (hC : letI := (X.toResidueField C.1).toAlgebra
      Algebra.EssFiniteType k (X.toScheme.residueField C.1) ∧
        Algebra.trdeg k (X.toScheme.residueField C.1) ≤ 1)
    {D : Divisor ℤ X} {d d' : ℤ} (hd : IsIntersectionNumber D C d)
    (hd' : IsIntersectionNumber D C d') : d = d' :=
  IsIntersectionNumber.eq hX X.isHartogsAt hC hd hd'

end General

section Instances

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- On `ℙ²`, a divisor and a curve have at most one intersection number. This is part 1 of H6 on `ℙ²`. -/
theorem IsIntersectionNumber.eq_projectivePlane {D : Divisor ℤ (projectivePlane k)}
    {C : Curve (projectivePlane k)} {d d' : ℤ} (hd : IsIntersectionNumber D C d)
    (hd' : IsIntersectionNumber D C d') : d = d' :=
  IsIntersectionNumber.eq (projectivePlane_dim k) isHartogsAt_projectivePlane
    (essFiniteType_and_trdeg_residueField C) hd hd'

/-- On `F₁`, a divisor and a curve have at most one intersection number. This is part 1 of H6 on `F₁`. -/
theorem IsIntersectionNumber.eq_blowUpPlane {D : Divisor ℤ (blowUpPlane k)}
    {C : Curve (blowUpPlane k)} {d d' : ℤ} (hd : IsIntersectionNumber D C d)
    (hd' : IsIntersectionNumber D C d') : d = d' := by
  obtain ⟨c, hc⟩ := exists_mem_range_blowUpChart k C.1
  exact IsIntersectionNumber.eq (blowUpPlane_dim k) isHartogsAt_blowUpPlane
    ((blowUpPlaneChart k c).essFiniteType_and_trdeg_residueField height_genericPoint_blowUpPlane
      C hc) hd hd'

end Instances

end MinimalModel
