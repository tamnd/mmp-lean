/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.AffineLine
import MinimalModel.Fidelity.Places
import MinimalModel.ForMathlib.ProductFormula
import MinimalModel.ForMathlib.StalkFunctionField
import MinimalModel.Surface.Hartogs
import MinimalModel.Surface.RationalCurve
import MinimalModel.Toric.Places
import MinimalModel.Toric.QFactorial

/-!
# Intersection numbers of Cartier divisors and curves in any dimension

Let `X` be a normal variety over a field `k`, and let `C` be a curve of `X`. This file proves the general facts on the intersection numbers `IsIntersectionNumber D C d` that give the intersection data of a toric variety (step D2 of milestone S6). They hold in each dimension.

Let `C` have a function field of one variable: its residue field is essentially of finite type over `k`, of transcendence degree at most one (`MinimalModel.Curve.IsOneVar`). Let each place of `C` have a centre on `X`, as when `X` is proper over `k`. Let `k` be algebraically closed of characteristic zero.

* Uniqueness: a divisor `D` has at most one intersection number with `C` (`MinimalModel.IsIntersectionNumber.eq_of_isOneVar`). This is the proof of `MinimalModel.IsIntersectionNumber.eq` for surfaces, with the Hartogs property at the point `C` in place of the order along `C`. The centres of a place are equal because `X` is separated, and the product formula `Valuation.finsum_log_eq_zero` gives `d = d'`.
* Existence: a Cartier divisor `D` has an intersection number with `C` (`MinimalModel.IsCartier.exists_isIntersectionNumber`). Since `X` is quasi-compact, finitely many open sets `U` with local equations `φ_U` of `D` cover `X`. Let `φ_C` be a local equation near `C`. The rational function `g = φ_C⁻¹` moves `D`, and the local equation of `D + div g` near the centre of a place `w` is the germ of `φ_U / φ_C`. It is a unit at `C`, by the Hartogs property at `C`. Only finitely many places see one of these finitely many functions.
* Linearity: the intersection numbers add (`MinimalModel.IsIntersectionNumber.add`), change sign with `D` (`MinimalModel.IsIntersectionNumber.neg`), and scale with `D` (`MinimalModel.IsIntersectionNumber.zsmul`). The divisor `0` has intersection number `0` (`MinimalModel.isIntersectionNumber_zero`), and linearly equivalent divisors have the same intersection numbers (`MinimalModel.IsIntersectionNumber.of_isPrincipal_sub`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order WithZero

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

attribute [local instance] NormalVariety.residueFieldAlgebra

/-- The curve `C` has a function field of one variable: its residue field is essentially of finite type over `k`, and its transcendence degree over `k` is at most one. -/
def Curve.IsOneVar (C : Curve X) : Prop :=
  Algebra.EssFiniteType k (X.toScheme.residueField C.1) ∧
    Algebra.trdeg k (X.toScheme.residueField C.1) ≤ 1

/-! ## Units of the stalks -/

/-- A monoid hom commutes with integer powers of units. -/
theorem map_val_units_zpow {M α F : Type*} [Monoid M] [DivisionMonoid α] [FunLike F M α]
    [MonoidHomClass F M α] (f : F) (u : Mˣ) (n : ℤ) : f ↑(u ^ n) = (f ↑u) ^ n := by
  have h := congrArg Units.val (map_zpow (Units.map (f : M →* α)) u n)
  rwa [Units.val_zpow_eq_zpow_val, Units.coe_map, Units.coe_map, MonoidHom.coe_ofClass] at h

/-- The image of a unit of the stalk at a prime divisor has order zero there. -/
theorem ordAt_algebraMap_eq_zero_of_isUnit_stalk {P : PrimeDivisor X}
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

/-- The image of a unit of the stalk at a point `x` has order zero along each prime divisor through `x`. -/
theorem ordAt_algebraMap_eq_zero_of_specializes {x : X.toScheme}
    {s : X.toScheme.presheaf.stalk x} (hs : IsUnit s) {Q : PrimeDivisor X} (hQ : Q.1 ⤳ x) :
    ordAt (algebraMap _ (FF X) s) Q = 0 := by
  rw [← algebraMap_stalkSpecializes hQ s]
  exact ordAt_algebraMap_eq_zero_of_isUnit_stalk (hs.map _)

/-- The algebraic Hartogs property for units. A nonzero rational function with order zero along each prime divisor through a point `x` is the image of a unit of the stalk at `x`. -/
theorem exists_isUnit_algebraMap_eq (x : X.toScheme) {f : FF X} (hf : f ≠ 0)
    (h : ∀ Q : PrimeDivisor X, Q.1 ⤳ x → ordAt f Q = 0) :
    ∃ s : X.toScheme.presheaf.stalk x, IsUnit s ∧ algebraMap _ (FF X) s = f := by
  obtain ⟨a, ha⟩ := exists_algebraMap_stalk_eq_of_ordAt_nonneg x fun Q hQ => (h Q hQ).ge
  obtain ⟨b, hb⟩ := exists_algebraMap_stalk_eq_of_ordAt_nonneg x (f := f⁻¹) fun Q hQ => by
    rw [ordAt_inv hf, h Q hQ, neg_zero]
  have hab : a * b = 1 := IsFractionRing.injective (X.toScheme.presheaf.stalk x) (FF X) (by
    rw [map_mul, ha, hb, mul_inv_cancel₀ hf, map_one])
  exact ⟨a, IsUnit.of_mul_eq_one b hab, ha⟩

/-- The value of a place at the residue of a unit of the stalk at a centre is one. -/
theorem IsPlaceCentre.valuation_eq_one {C : Curve X} {w : Place C} {p : X.toScheme}
    {h : C.1 ⤳ p} (hc : IsPlaceCentre w p h) {c : X.toScheme.presheaf.stalk p} (hu : IsUnit c) :
    w.1 ((X.toScheme.residue C.1).hom ((X.toScheme.presheaf.stalkSpecializes h).hom c)) = 1 := by
  obtain ⟨c', hcc⟩ := hu.exists_right_inv
  have h1 : w.1 ((X.toScheme.residue C.1).hom ((X.toScheme.presheaf.stalkSpecializes h).hom c)) ≤
      1 := hc.1 c
  have h2 : w.1 ((X.toScheme.residue C.1).hom ((X.toScheme.presheaf.stalkSpecializes h).hom c')) ≤
      1 := hc.1 c'
  have h3 : w.1 ((X.toScheme.residue C.1).hom ((X.toScheme.presheaf.stalkSpecializes h).hom c)) *
      w.1 ((X.toScheme.residue C.1).hom ((X.toScheme.presheaf.stalkSpecializes h).hom c')) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, hcc, map_one, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : VZ) = _ := h3.symm
    _ ≤ _ := mul_le_of_le_one_right' h2

/-- A place of a curve of `X` has at most one centre, because `X` is separated over `k`. -/
theorem IsPlaceCentre.eq_of_separated {C : Curve X} {w : Place C} {p p' : X.toScheme}
    {h : C.1 ⤳ p} {h' : C.1 ⤳ p'} (hp : IsPlaceCentre w p h) (hp' : IsPlaceCentre w p' h') :
    p = p' :=
  Scheme.eq_of_specializes_valuation_le_one X.str (IsSeparated.valuativeCriterion X.str) C.1 w.1
    h h' hp.1 hp.2 hp'.1 hp'.2

/-! ## Places of a curve with a function field of one variable -/

/-- On a curve with a function field of one variable, a nonzero function has finitely many zeros, if `k` has characteristic zero. -/
theorem Curve.IsOneVar.finite_lt_one [CharZero k] {C : Curve X} (hC : C.IsOneVar)
    {f : X.toScheme.residueField C.1} (hf : f ≠ 0) : {w : Place C | w.1 f < 1}.Finite := by
  obtain ⟨h1, h2⟩ := hC
  have := h1
  exact ((Valuation.finite_lt_one_of_trdeg_le_one h2 hf).preimage
    Subtype.val_injective.injOn).subset fun w hw => ⟨w.2.1, w.2.2, hw⟩

/-- On a curve with a function field of one variable, a nonzero function takes the value one at all places but a finite number, if `k` has characteristic zero. -/
theorem Curve.IsOneVar.finite_ne_one [CharZero k] {C : Curve X} (hC : C.IsOneVar)
    {f : X.toScheme.residueField C.1} (hf : f ≠ 0) : {w : Place C | w.1 f ≠ 1}.Finite := by
  refine ((hC.finite_lt_one hf).union (hC.finite_lt_one (inv_ne_zero hf))).subset fun w hw => ?_
  rcases lt_or_gt_of_ne (show w.1 f ≠ 1 from hw) with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    change w.1 f⁻¹ < 1
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h

/-- Each place of a curve with a function field of one variable has degree one, if `k` is algebraically closed of characteristic zero. -/
theorem Curve.IsOneVar.degree_eq_one [IsAlgClosed k] [CharZero k] {C : Curve X}
    (hC : C.IsOneVar) (w : Place C) : w.degree = 1 :=
  have := hC.1
  Place.degree_eq_one_of_residue w fun _ hx =>
    Valuation.exists_sub_algebraMap_lt_one_of_trdeg_le_one hC.2 w.1 w.2.1 w.2.2 hx

/-! ## Linearity -/

/-- Linearly equivalent divisors have the same intersection numbers. If `D' - D = div φ`, replace `g` by `g φ⁻¹`. -/
theorem IsIntersectionNumber.of_isPrincipal_sub {D D' : Divisor ℤ X} {C : Curve X} {d : ℤ}
    (hd : IsIntersectionNumber D C d) (hD : IsPrincipal (D' - D)) :
    IsIntersectionNumber D' C d := by
  obtain ⟨φ, hφ0, hφ⟩ := hD
  obtain ⟨g, hg, e, hfin, rfl, hloc⟩ := hd
  refine ⟨g * φ⁻¹, mul_ne_zero hg (inv_ne_zero hφ0), e, hfin, rfl, fun w => ?_⟩
  obtain ⟨p, h, hc, U, hpU, s, hs, hD, hw⟩ := hloc w
  refine ⟨p, h, hc, U, hpU, s, hs, fun Q hQ => ?_, hw⟩
  have h1 := hφ Q (Set.mem_univ _)
  rw [Finsupp.sub_apply] at h1
  rw [ordAt_mul hg (inv_ne_zero hφ0), ordAt_inv hφ0, ← hD Q hQ]
  omega

/-- The divisor `0` has intersection number `0` with a curve whose places have centres. -/
theorem isIntersectionNumber_zero {C : Curve X}
    (hc : ∀ w : Place C, ∃ p : X.toScheme, ∃ h : C.1 ⤳ p, IsPlaceCentre w p h) :
    IsIntersectionNumber (0 : Divisor ℤ X) C 0 := by
  refine ⟨1, one_ne_zero, 0, by simp, by simp, fun w => ?_⟩
  obtain ⟨p, h, hpc⟩ := hc w
  refine ⟨p, h, hpc, ⊤, trivial, 1, isUnit_one, fun Q _ => ?_, ?_⟩
  · rw [map_one, ordAt_one, Finsupp.zero_apply, add_zero]
  · rw [map_one, map_one, Pi.zero_apply, neg_zero, exp_zero]

/-- The intersection numbers add. At a place `w`, the two centres are equal, and the product of the local equations is a local equation of the sum. -/
theorem IsIntersectionNumber.add {D D' : Divisor ℤ X} {C : Curve X} {d d' : ℤ}
    (hd : IsIntersectionNumber D C d) (hd' : IsIntersectionNumber D' C d') :
    IsIntersectionNumber (D + D') C (d + d') := by
  obtain ⟨g, hg, e, hfin, rfl, hloc⟩ := hd
  obtain ⟨g', hg', e', hfin', rfl, hloc'⟩ := hd'
  refine ⟨g * g', mul_ne_zero hg hg', e + e', (hfin.union hfin').subset
    (Function.support_add _ _), ?_, fun w => ?_⟩
  · rw [← finsum_add_distrib (hfin.subset fun w hw h0 => hw (by rw [h0, zero_mul]))
      (hfin'.subset fun w hw h0 => hw (by rw [h0, zero_mul]))]
    exact finsum_congr fun w => (add_mul _ _ _).symm
  obtain ⟨p, h, hc, U, hpU, s, hs, hD, hw⟩ := hloc w
  obtain ⟨p', _, hc', U', hpU', s', hs', hD', hw'⟩ := hloc' w
  rw [hc'.eq_of_separated hc] at hpU'
  have hs0 : algebraMap _ (FF X) s ≠ 0 := (hs.map (algebraMap _ (FF X))).ne_zero
  have hs0' : algebraMap _ (FF X) s' ≠ 0 := (hs'.map (algebraMap _ (FF X))).ne_zero
  refine ⟨p, h, hc, U ⊓ U', ⟨hpU, hpU'⟩, s * s', hs.mul hs', fun Q hQ => ?_, ?_⟩
  · rw [Finsupp.add_apply, ordAt_mul hg hg', map_mul, ordAt_mul hs0 hs0', ← hD Q hQ.1,
      ← hD' Q hQ.2]
    ring
  · rw [map_mul, map_mul, hw, hw', Pi.add_apply, neg_add, exp_add]

/-- The intersection numbers change sign with the divisor. Replace `g` by `g⁻¹` and each local equation by its inverse. -/
theorem IsIntersectionNumber.neg {D : Divisor ℤ X} {C : Curve X} {d : ℤ}
    (hd : IsIntersectionNumber D C d) : IsIntersectionNumber (-D) C (-d) := by
  obtain ⟨g, hg, e, hfin, rfl, hloc⟩ := hd
  refine ⟨g⁻¹, inv_ne_zero hg, -e, by rwa [Function.support_neg], ?_, fun w => ?_⟩
  · rw [← finsum_neg_distrib]
    exact finsum_congr fun w => (neg_mul _ _).symm
  obtain ⟨p, h, hc, U, hpU, s, hs, hD, hw⟩ := hloc w
  have hs0 : algebraMap _ (FF X) s ≠ 0 := (hs.map (algebraMap _ (FF X))).ne_zero
  have hinv : algebraMap _ (FF X) (↑hs.unit⁻¹ : X.toScheme.presheaf.stalk C.1) =
      (algebraMap _ (FF X) s)⁻¹ := by
    rw [map_units_inv, IsUnit.unit_spec]
  refine ⟨p, h, hc, U, hpU, ↑hs.unit⁻¹, Units.isUnit _, fun Q hQ => ?_, ?_⟩
  · rw [Finsupp.neg_apply, ordAt_inv hg, hinv, ordAt_inv hs0, ← hD Q hQ]
    ring
  · rw [map_units_inv, map_inv₀, IsUnit.unit_spec, hw, Pi.neg_apply, ← exp_neg]

/-- The intersection numbers scale with the divisor. Replace `g` by `g ^ n` and each local equation by its `n`-th power. -/
theorem IsIntersectionNumber.zsmul {D : Divisor ℤ X} {C : Curve X} {d : ℤ}
    (hd : IsIntersectionNumber D C d) (n : ℤ) : IsIntersectionNumber (n • D) C (n * d) := by
  obtain ⟨g, hg, e, hfin, rfl, hloc⟩ := hd
  refine ⟨g ^ n, zpow_ne_zero n hg, fun w => n * e w,
    hfin.subset fun w hw h0 => hw (by simp only [h0, mul_zero]), ?_, fun w => ?_⟩
  · rw [mul_finsum]
    exact finsum_congr fun w => (mul_assoc _ _ _).symm
  obtain ⟨p, h, hc, U, hpU, s, hs, hD, hw⟩ := hloc w
  have hs0 : algebraMap _ (FF X) s ≠ 0 := (hs.map (algebraMap _ (FF X))).ne_zero
  have hpow : algebraMap _ (FF X) (↑(hs.unit ^ n) : X.toScheme.presheaf.stalk C.1) =
      (algebraMap _ (FF X) s) ^ n := by
    rw [map_val_units_zpow, IsUnit.unit_spec]
  refine ⟨p, h, hc, U, hpU, ↑(hs.unit ^ n), Units.isUnit _, fun Q hQ => ?_, ?_⟩
  · rw [Finsupp.smul_apply, smul_eq_mul, ordAt_zpow hg, hpow, ordAt_zpow hs0, ← hD Q hQ]
    ring
  · change _ = exp (-(n * e w))
    rw [map_val_units_zpow, map_zpow₀, IsUnit.unit_spec, hw, ← exp_zsmul, smul_eq_mul, mul_neg]

/-- The intersection numbers of a finite sum. -/
theorem IsIntersectionNumber.sum {ι : Type*} (s : Finset ι) {D : ι → Divisor ℤ X} {C : Curve X}
    {d : ι → ℤ} (hc : ∀ w : Place C, ∃ p : X.toScheme, ∃ h : C.1 ⤳ p, IsPlaceCentre w p h)
    (hd : ∀ i ∈ s, IsIntersectionNumber (D i) C (d i)) :
    IsIntersectionNumber (∑ i ∈ s, D i) C (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact isIntersectionNumber_zero hc
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hd i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hd j (Finset.mem_insert_of_mem hj))

/-! ## Uniqueness -/

/-- **A divisor has at most one intersection number with a curve.** Let `C` have a function field of one variable, and let `k` be algebraically closed of characteristic zero. The rational function `g' / g` has order zero along each prime divisor through `C`, so by the Hartogs property it is the image of a unit `a` of the stalk at `C`. At each place `w`, the two local equations are taken at the same centre `p`, and they differ by `a` times a unit of the stalk at `p`. So `e w - e' w = log (w a)`. Each place has degree one, and the product formula gives `d = d'`. -/
theorem IsIntersectionNumber.eq_of_isOneVar [IsAlgClosed k] [CharZero k] {C : Curve X}
    (hC : C.IsOneVar) {D : Divisor ℤ X} {d d' : ℤ} (hd : IsIntersectionNumber D C d)
    (hd' : IsIntersectionNumber D C d') : d = d' := by
  obtain ⟨hess, htr⟩ := hC
  have := hess
  obtain ⟨g, hg, e, hfin, rfl, hloc⟩ := hd
  obtain ⟨g', hg', e', hfin', rfl, hloc'⟩ := hd'
  rcases isEmpty_or_nonempty (Place C) with hE | hN
  · rw [finsum_of_isEmpty, finsum_of_isEmpty]
  obtain ⟨w₀⟩ := hN
  have hr0 : g' * g⁻¹ ≠ 0 := mul_ne_zero hg' (inv_ne_zero hg)
  -- The function `g' / g` has order zero along each prime divisor through `C`.
  have hr : ∀ Q : PrimeDivisor X, Q.1 ⤳ C.1 → ordAt (g' * g⁻¹) Q = 0 := fun Q hQ => by
    obtain ⟨p₀, h₀, -, U₀, hU₀, s₀, hs₀, hD₀, -⟩ := hloc w₀
    obtain ⟨p₁, h₁, -, U₁, hU₁, s₁, hs₁, hD₁, -⟩ := hloc' w₀
    have e₀ := hD₀ Q ((hQ.trans h₀).mem_open U₀.isOpen hU₀)
    have e₁ := hD₁ Q ((hQ.trans h₁).mem_open U₁.isOpen hU₁)
    rw [ordAt_algebraMap_eq_zero_of_specializes hs₀ hQ] at e₀
    rw [ordAt_algebraMap_eq_zero_of_specializes hs₁ hQ] at e₁
    rw [ordAt_mul hg' (inv_ne_zero hg), ordAt_inv hg]
    omega
  obtain ⟨a, ha, hag⟩ := exists_isUnit_algebraMap_eq C.1 hr0 hr
  have hρa : (X.toScheme.residue C.1).hom a ≠ 0 := (ha.map (X.toScheme.residue C.1).hom).ne_zero
  -- At each place `w`, the difference of the orders is the order of `a`.
  have hlog : ∀ w : Place C, e w - e' w = log (w.1 ((X.toScheme.residue C.1).hom a)) := by
    intro w
    obtain ⟨p, h, hc, U, hpU, s, hs, hD, hw⟩ := hloc w
    obtain ⟨p', _, hc', U', hpU', s', hs', hD', hw'⟩ := hloc' w
    rw [hc'.eq_of_separated hc] at hpU'
    have hs0 : algebraMap _ (FF X) s ≠ 0 := (hs.map (algebraMap _ (FF X))).ne_zero
    have hs0' : algebraMap _ (FF X) s' ≠ 0 := (hs'.map (algebraMap _ (FF X))).ne_zero
    have hq0 : algebraMap _ (FF X) s * g' ≠ 0 := mul_ne_zero hs0 hg'
    have hp0 : algebraMap _ (FF X) s' * g ≠ 0 := mul_ne_zero hs0' hg
    set u : FF X := algebraMap _ (FF X) s' * g * (algebraMap _ (FF X) s * g')⁻¹ with hu
    have hu0 : u ≠ 0 := mul_ne_zero hp0 (inv_ne_zero hq0)
    have hord : ∀ Q : PrimeDivisor X, Q.1 ⤳ p → ordAt u Q = 0 := fun Q hQ => by
      have e₁ := hD Q (hQ.mem_open U.isOpen hpU)
      have e₂ := hD' Q (hQ.mem_open U'.isOpen hpU')
      rw [hu, ordAt_mul hp0 (inv_ne_zero hq0), ordAt_inv hq0, ordAt_mul hs0' hg,
        ordAt_mul hs0 hg']
      omega
    -- By the Hartogs property at `p`, the function `u` is a unit of the stalk at `p`.
    obtain ⟨c, hcu, hc1⟩ := exists_isUnit_algebraMap_eq p hu0 hord
    have hcu' : algebraMap _ (FF X) ((X.toScheme.presheaf.stalkSpecializes h).hom c) = u :=
      (algebraMap_stalkSpecializes h c).trans hc1
    have hst : s' = s * a * (X.toScheme.presheaf.stalkSpecializes h).hom c := by
      refine IsFractionRing.injective (X.toScheme.presheaf.stalk C.1) (FF X) ?_
      rw [map_mul, map_mul, hcu', hag, hu]
      field_simp
    have hw2 : w.1 ((X.toScheme.residue C.1).hom s') =
        w.1 ((X.toScheme.residue C.1).hom s) * w.1 ((X.toScheme.residue C.1).hom a) := by
      rw [hst, map_mul, map_mul, map_mul, map_mul, hc.valuation_eq_one hcu, mul_one]
    rw [hw', hw] at hw2
    obtain ⟨m, hm⟩ : ∃ m : ℤ, w.1 ((X.toScheme.residue C.1).hom a) = exp m :=
      ⟨_, (exp_log ((Valuation.ne_zero_iff _).mpr hρa)).symm⟩
    rw [hm, ← exp_add, exp_inj] at hw2
    rw [hm, log_exp]
    omega
  -- Each place has degree one, and the product formula gives `d = d'`.
  have hdeg : ∀ w : Place C, w.degree = 1 := Curve.IsOneVar.degree_eq_one ⟨hess, htr⟩
  have hprod : ∑ᶠ w : Place C, log (w.1 ((X.toScheme.residue C.1).hom a)) = 0 :=
    Valuation.finsum_log_eq_zero htr hρa
  have hsum : ∑ᶠ w, e w - ∑ᶠ w, e' w = 0 := by
    rw [← finsum_sub_distrib hfin hfin']
    exact (finsum_congr hlog).trans hprod
  simp only [hdeg, Nat.cast_one, mul_one]
  linarith

/-! ## Existence -/

/-- **A Cartier divisor has an intersection number with each curve** whose places have centres and whose function field has one variable, if `k` has characteristic zero. Finitely many open sets `U x` with local equations `φ x` of `D` cover `X`. With `g = (φ C)⁻¹`, the local equation of `D + div g` near the centre of a place `w` in `U x` is the germ of `φ x / φ C` at `C`. These are finitely many functions, and each takes the value one at all places of `C` but a finite number. -/
theorem IsCartier.exists_isIntersectionNumber [CharZero k] {D : Divisor ℤ X} (hD : IsCartier D)
    {C : Curve X} (hC : C.IsOneVar)
    (hc : ∀ w : Place C, ∃ p : X.toScheme, ∃ h : C.1 ⤳ p, IsPlaceCentre w p h) :
    ∃ d : ℤ, IsIntersectionNumber D C d := by
  classical
  have hD' : ∀ x : X.toScheme, ∃ U : X.toScheme.Opens, x ∈ U ∧ ∃ φ, IsDivOn D φ U := hD
  choose U hxU φ hφ using hD'
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X.toScheme))
    (fun x => (U x).isOpen) fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩
  have hφC := (hφ C.1).1
  -- The germ of `φ x / φ C` at `C` is a unit, when `C` is in `U x`.
  have hunit : ∀ x, C.1 ∈ U x → ∃ s : X.toScheme.presheaf.stalk C.1,
      IsUnit s ∧ algebraMap _ (FF X) s = φ x * (φ C.1)⁻¹ := fun x hx =>
    exists_isUnit_algebraMap_eq C.1 (mul_ne_zero (hφ x).1 (inv_ne_zero hφC)) fun Q hQ => by
      rw [ordAt_mul (hφ x).1 (inv_ne_zero hφC), ordAt_inv hφC,
        ← (hφ x).2 Q (hQ.mem_open (U x).isOpen hx),
        ← (hφ C.1).2 Q (hQ.mem_open (U C.1).isOpen (hxU C.1)), add_neg_cancel]
  choose! s hs hsφ using hunit
  choose p hp hpc using hc
  have hpt : ∀ w, ∃ x ∈ t, p w ∈ U x := fun w => by
    simpa using ht (Set.mem_univ (p w))
  choose x hxt hxp using hpt
  have hCx : ∀ w, C.1 ∈ U (x w) := fun w => (hp w).mem_open (U (x w)).isOpen (hxp w)
  let e : Place C → ℤ := fun w => -log (w.1 ((X.toScheme.residue C.1).hom (s (x w))))
  have hres : ∀ y, C.1 ∈ U y → (X.toScheme.residue C.1).hom (s y) ≠ 0 := fun y hy =>
    ((hs y hy).map (X.toScheme.residue C.1).hom).ne_zero
  have hS : ∀ y, {w : Place C | C.1 ∈ U y ∧
      w.1 ((X.toScheme.residue C.1).hom (s y)) ≠ 1}.Finite := fun y => by
    by_cases hy : C.1 ∈ U y
    · exact (hC.finite_ne_one (hres y hy)).subset fun w hw => hw.2
    · exact Set.finite_empty.subset fun w hw => (hy hw.1).elim
  have hfin : (Function.support e).Finite := by
    refine (t.finite_toSet.biUnion fun y _ => hS y).subset fun w hw => ?_
    refine Set.mem_biUnion (hxt w) ⟨hCx w, fun h1 => hw ?_⟩
    simp only [e, h1, log_one, neg_zero]
  refine ⟨_, (φ C.1)⁻¹, inv_ne_zero hφC, e, hfin, rfl, fun w => ⟨p w, hp w, hpc w, U (x w),
    hxp w, s (x w), hs _ (hCx w), fun Q hQ => ?_, ?_⟩⟩
  · rw [hsφ _ (hCx w), ordAt_mul (hφ (x w)).1 (inv_ne_zero hφC), (hφ (x w)).2 Q hQ]
  · simp only [e, neg_neg]
    rw [exp_log ((Valuation.ne_zero_iff _).mpr (hres _ (hCx w)))]

end MinimalModel
