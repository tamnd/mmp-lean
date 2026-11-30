/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.Centre
import MinimalModel.ForMathlib.FunctionFieldOpenImmersion
import MinimalModel.Statements.LinearSystems

/-!
# Orders, places and intersection numbers on a curve

This file collects general facts about normal varieties for the projective line `ℙ¹`. They also hold for other curves.

* The order of vanishing: the order of `1`, of a product and of a power (`MinimalModel.ordAt_one`, `MinimalModel.ordAt_mul`, `MinimalModel.ordAt_zpow`). The order of a constant is in `Statements/LinearSystems.lean` (`MinimalModel.ordAt_algebraMap`). The divisor of a product and of a power (`MinimalModel.IsDivOn.mul`, `MinimalModel.IsDivOn.zpow`).
* Open immersions: an open immersion over `k` gives a `k`-linear isomorphism of function fields. It keeps the order of vanishing and the centres of valuations (`MinimalModel.ordAt_isOpenImmersion`, `MinimalModel.IsCentre.of_isOpenImmersion`).
* Places: suppose that the generic point of `X` is a curve, that is `X` has dimension one. A prime divisor `P` gives a place `placeAt P` of this curve, the valuation of the discrete valuation ring at `P`. Each place with a centre `P` is `placeAt P` (`MinimalModel.Place.eq_placeAt`).
* Intersection numbers: suppose also that the generic point is the only curve and that each place has a centre. Then the intersection number of a divisor `D` with the curve is the degree `∑ D P * deg P`, and this gives an `IntersectionData` (`MinimalModel.intersectionDataOfCurve`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The order of vanishing -/

section Order

variable {X : NormalVariety k}

/-- The order of the function `1` is zero. -/
theorem ordAt_one (P : PrimeDivisor X) : ordAt (1 : FF X) P = 0 := by
  unfold ordAt
  rw [Scheme.ord_eq_iff P.2 one_ne_zero, map_one]
  rfl

/-- The order of a product is the sum of the orders. -/
theorem ordAt_mul {φ ψ : FF X} (hφ : φ ≠ 0) (hψ : ψ ≠ 0) (P : PrimeDivisor X) :
    ordAt (φ * ψ) P = ordAt φ P + ordAt ψ P :=
  Scheme.ord_mul hφ hψ

/-- The order of a power is the multiple of the order. -/
theorem ordAt_zpow {φ : FF X} (hφ : φ ≠ 0) (n : ℤ) (P : PrimeDivisor X) :
    ordAt (φ ^ n) P = n * ordAt φ P := by
  unfold ordAt
  rw [Scheme.ord_eq_iff P.2 (zpow_ne_zero n hφ), map_zpow₀,
    (Scheme.ord_eq_iff P.2 hφ).mp rfl]
  change WithZero.exp _ ^ n = WithZero.exp _
  rw [← WithZero.exp_zsmul, smul_eq_mul]

/-- The divisor of a product is the sum of the divisors. -/
theorem IsDivOn.mul {D D' : Divisor ℤ X} {φ ψ : FF X} {U : Set X.toScheme} (h : IsDivOn D φ U)
    (h' : IsDivOn D' ψ U) : IsDivOn (D + D') (φ * ψ) U :=
  ⟨mul_ne_zero h.1 h'.1, fun P hP => by
    rw [Finsupp.add_apply, h.2 P hP, h'.2 P hP, ordAt_mul h.1 h'.1]⟩

/-- The divisor of a power is the multiple of the divisor. -/
theorem IsDivOn.zpow {D : Divisor ℤ X} {φ : FF X} {U : Set X.toScheme} (h : IsDivOn D φ U)
    (n : ℤ) : IsDivOn (n • D) (φ ^ n) U :=
  ⟨zpow_ne_zero n h.1, fun P hP => by
    rw [Finsupp.smul_apply, smul_eq_mul, h.2 P hP, ordAt_zpow h.1]⟩

/-- A divisor of a function on `U` is a divisor of the function on each smaller set. -/
theorem IsDivOn.mono {D : Divisor ℤ X} {φ : FF X} {U V : Set X.toScheme} (h : IsDivOn D φ U)
    (hVU : V ⊆ U) : IsDivOn D φ V :=
  ⟨h.1, fun P hP => h.2 P (hVU hP)⟩

/-- If each prime divisor is the divisor of a function on `U`, then each divisor is the divisor of a function on `U`. -/
theorem exists_isDivOn_of_single {U : Set X.toScheme}
    (h : ∀ P : PrimeDivisor X, ∃ φ, IsDivOn (Finsupp.single P 1) φ U) (D : Divisor ℤ X) :
    ∃ φ, IsDivOn D φ U := by
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨1, one_ne_zero, fun P _ => by rw [Finsupp.zero_apply, ordAt_one]⟩
  | add D D' hD hD' =>
    obtain ⟨φ, hφ⟩ := hD
    obtain ⟨ψ, hψ⟩ := hD'
    exact ⟨φ * ψ, hφ.mul hψ⟩
  | single P n =>
    obtain ⟨φ, hφ⟩ := h P
    refine ⟨φ ^ n, ?_⟩
    have h1 : Finsupp.single P n = n • Finsupp.single P (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1]
    exact hφ.zpow n

end Order

/-! ## Open immersions -/

section OpenImmersion

variable {X Y : NormalVariety k} (f : Y.toScheme ⟶ X.toScheme) [IsOpenImmersion f]

/-- An open immersion over `k` gives a `k`-linear isomorphism of function fields. -/
theorem functionFieldEquivOfIsOpenImmersion_algebraMap_of_comp (hf : f ≫ X.str = Y.str) (c : k) :
    functionFieldEquivOfIsOpenImmersion f (algebraMap k (FF X) c) = algebraMap k (FF Y) c := by
  change functionFieldEquivOfIsOpenImmersion f (X.toScheme.presheaf.germ ⊤ _ trivial
      (X.str.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))) =
    Y.toScheme.presheaf.germ ⊤ _ trivial (Y.str.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))
  rw [functionFieldEquivOfIsOpenImmersion_germ_top, ← CommRingCat.comp_apply X.str.appTop f.appTop,
    ← Scheme.Hom.comp_appTop, hf]

/-- An open immersion keeps the order of vanishing along a prime divisor. -/
theorem ordAt_isOpenImmersion {P : PrimeDivisor X} {Q : PrimeDivisor Y} (h : P.1 = f Q.1)
    (φ : FF X) : ordAt φ P = ordAt (functionFieldEquivOfIsOpenImmersion f φ) Q := by
  obtain ⟨p, hp⟩ := P
  change p = f Q.1 at h
  subst h
  have := isDiscreteValuationRing_stalk Q
  have := isDiscreteValuationRing_stalk (X := X) ⟨f Q.1, hp⟩
  exact ord_isOpenImmersion f Q.1 Q.2 φ

/-- Let `f : Y ⟶ X` be an open immersion. If `y` is a centre of the valuation `v` moved to `k(Y)`, then `f y` is a centre of `v`. -/
theorem IsCentre.of_isOpenImmersion {v : Valuation (FF X) VZ} {y : Y.toScheme}
    (h : IsCentre (v.comap (functionFieldEquivOfIsOpenImmersion f).symm.toRingHom) y) :
    IsCentre v (f y) := by
  have key : ∀ s : X.toScheme.presheaf.stalk (f y), v (algebraMap _ (FF X) s) =
      v.comap (functionFieldEquivOfIsOpenImmersion f).symm.toRingHom
        (algebraMap _ (FF Y) (stalkRingEquivOfIsOpenImmersion f y s)) := fun s => by
    rw [Valuation.comap_apply, ← functionFieldEquivOfIsOpenImmersion_algebraMap]
    exact congrArg v ((functionFieldEquivOfIsOpenImmersion f).symm_apply_apply _).symm
  refine ⟨fun s => by rw [key]; exact h.1 _, fun s hs => ?_⟩
  rw [key]
  refine h.2 _ ?_
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
  exact hs

end OpenImmersion

/-! ## Places of the generic curve -/

section Places

variable {X : NormalVariety k} (hη : height (genericPoint X.toScheme) = 1)

/-- The generic point as a curve, when `X` has dimension one. -/
def genericCurve : Curve X := ⟨genericPoint X.toScheme, hη⟩

variable {hη}

/-- The valuation of `k(X)` given by a place of the generic curve. -/
def Place.toFF (w : Place (genericCurve hη)) : Valuation (FF X) VZ :=
  w.1.comap (functionFieldEquivResidueField X.toScheme).toRingHom

theorem Place.toFF_apply (w : Place (genericCurve hη)) (φ : FF X) :
    w.toFF φ = w.1 (functionFieldEquivResidueField X.toScheme φ) :=
  rfl

/-- The valuation of a place takes the value `exp (-1)`. -/
theorem Place.exists_toFF_eq (w : Place (genericCurve hη)) :
    ∃ π, w.toFF π = WithZero.exp (-1 : ℤ) := by
  obtain ⟨π, hπ⟩ := w.2.2
  exact ⟨(functionFieldEquivResidueField X.toScheme).symm π,
    (congrArg w.1 (RingEquiv.apply_symm_apply _ π)).trans hπ⟩

/-- A point `p` is a centre of a place of the generic curve exactly when it is a centre of the valuation of `k(X)`. -/
theorem isPlaceCentre_iff (w : Place (genericCurve hη)) (p : X.toScheme)
    (h : (genericCurve hη).1 ⤳ p) : IsPlaceCentre w p h ↔ IsCentre w.toFF p :=
  Iff.rfl

/-- The valuation of the discrete valuation ring at a prime divisor. -/
def primeValuation (P : PrimeDivisor X) : Valuation (FF X) VZ :=
  haveI := isDiscreteValuationRing_stalk P
  (IsDiscreteValuationRing.maximalIdeal (X.toScheme.presheaf.stalk P.1)).valuation (FF X)

/-- A prime divisor is a centre of its valuation. -/
theorem isCentre_primeValuation (P : PrimeDivisor X) : IsCentre (primeValuation P) P.1 := by
  have := isDiscreteValuationRing_stalk P
  refine ⟨fun s => IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ s, fun s hs => ?_⟩
  exact (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem _ s).mpr hs

/-- The valuation of a prime divisor takes the value `exp (-1)` at a uniformizer. -/
theorem exists_primeValuation_eq (P : PrimeDivisor X) :
    ∃ π, primeValuation P π = WithZero.exp (-1 : ℤ) := by
  have := isDiscreteValuationRing_stalk P
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (X.toScheme.presheaf.stalk P.1)
  exact ⟨_, IsDiscreteValuationRing.valuation_irreducible hϖ⟩

/-- The valuation of a prime divisor `P` is `exp (-ord_P)`. -/
theorem primeValuation_eq (P : PrimeDivisor X) {φ : FF X} (hφ : φ ≠ 0) :
    primeValuation P φ = WithZero.exp (-ordAt φ P) :=
  (isCentre_primeValuation P).valuation_eq_exp (exists_primeValuation_eq P) hφ

variable (hη) in
/-- The place of the generic curve at a prime divisor `P`. -/
def placeAt (P : PrimeDivisor X) : Place (genericCurve hη) :=
  ⟨(primeValuation P).comap (functionFieldEquivResidueField X.toScheme).symm.toRingHom,
    fun c hc => by
      change primeValuation P ((functionFieldEquivResidueField X.toScheme).symm
        (functionFieldEquivResidueField X.toScheme (algebraMap k (FF X) c))) = 1
      rw [RingEquiv.symm_apply_apply, primeValuation_eq P ((map_ne_zero _).mpr hc),
        ordAt_algebraMap c P, neg_zero, WithZero.exp_zero],
    by
      obtain ⟨π, hπ⟩ := exists_primeValuation_eq P
      exact ⟨functionFieldEquivResidueField X.toScheme π, by
        change primeValuation P ((functionFieldEquivResidueField X.toScheme).symm
          (functionFieldEquivResidueField X.toScheme π)) = _
        rw [RingEquiv.symm_apply_apply, hπ]⟩⟩

theorem placeAt_toFF (P : PrimeDivisor X) (φ : FF X) :
    (placeAt hη P).toFF φ = primeValuation P φ := by
  change primeValuation P ((functionFieldEquivResidueField X.toScheme).symm
    (functionFieldEquivResidueField X.toScheme φ)) = _
  rw [RingEquiv.symm_apply_apply]

/-- A prime divisor is a centre of its place. -/
theorem isCentre_placeAt (P : PrimeDivisor X) : IsCentre (placeAt hη P).toFF P.1 := by
  have h := isCentre_primeValuation P
  exact ⟨fun s => by rw [placeAt_toFF]; exact h.1 s,
    fun s hs => by rw [placeAt_toFF]; exact h.2 s hs⟩

/-- A place of the generic curve with a centre `P` is the place at `P`. -/
theorem Place.eq_placeAt {w : Place (genericCurve hη)} {P : PrimeDivisor X}
    (h : IsCentre w.toFF P.1) : w = placeAt hη P := by
  refine Subtype.ext (Valuation.ext fun x => ?_)
  obtain ⟨φ, rfl⟩ := (functionFieldEquivResidueField X.toScheme).surjective x
  change w.toFF φ = (placeAt hη P).toFF φ
  rw [placeAt_toFF]
  by_cases hφ : φ = 0
  · rw [hφ, map_zero, map_zero]
  · rw [h.valuation_eq_exp w.exists_toFF_eq hφ, primeValuation_eq P hφ]

/-- Distinct prime divisors give distinct places. -/
theorem placeAt_injective : Function.Injective (placeAt (X := X) hη) := by
  intro P Q h
  have h1 := isCentre_placeAt (hη := hη) P
  rw [h] at h1
  exact Subtype.ext (h1.eq (isCentre_placeAt Q))

/-- The intersection number with the generic curve of a divisor: the degree `∑ D P * deg P`, where `deg P` is the degree of the place at `P`. -/
def curveDegree {R : Type*} [CommSemiring R] (D : Divisor R X) : R :=
  D.sum fun P r => r * ((placeAt hη P).degree : R)

theorem curveDegree_add {R : Type*} [CommSemiring R] (D D' : Divisor R X) :
    curveDegree (hη := hη) (D + D') = curveDegree (hη := hη) D + curveDegree (hη := hη) D' :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem curveDegree_smul {R : Type*} [CommSemiring R] (r : R) (D : Divisor R X) :
    curveDegree (hη := hη) (r • D) = r * curveDegree (hη := hη) D := by
  unfold curveDegree
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [smul_eq_mul, mul_assoc]

theorem curveDegree_toReal (D : Divisor ℤ X) :
    curveDegree (hη := hη) D.toReal = ((curveDegree (hη := hη) D : ℤ) : ℝ) := by
  unfold curveDegree Divisor.toReal
  rw [Finsupp.sum_mapRange_index (fun _ => zero_mul _), Finsupp.sum, Finsupp.sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun _ _ => by push_cast; rfl

end Places

/-! ## Intersection numbers on a curve -/

section Intersection

variable {X : NormalVariety k} (hη : height (genericPoint X.toScheme) = 1)
  (hC : ∀ C : Curve X, C.1 = genericPoint X.toScheme)
  (hex : ∀ w : Place (genericCurve hη), ∃ P : PrimeDivisor X, IsCentre w.toFF P.1)

include hex in
/-- Each place of the generic curve is the place at a prime divisor. -/
theorem bijective_placeAt : Function.Bijective (placeAt (X := X) hη) :=
  ⟨placeAt_injective, fun w => by
    obtain ⟨P, hP⟩ := hex w
    exact ⟨P, (Place.eq_placeAt hP).symm⟩⟩

/-- The places of the generic curve are the prime divisors. -/
def placeEquiv : PrimeDivisor X ≃ Place (genericCurve hη) :=
  Equiv.ofBijective _ (bijective_placeAt hη hex)

include hC hex in
/-- The intersection number of a Cartier divisor `D` with a curve is its degree `∑ D P * deg P`. -/
theorem isIntersectionNumber_curveDegree {D : Divisor ℤ X} (hD : IsCartier D) (C : Curve X) :
    IsIntersectionNumber D C (curveDegree (hη := hη) D) := by
  obtain ⟨c, hc⟩ := C
  obtain rfl : c = genericPoint X.toScheme := hC ⟨c, hc⟩
  let e := placeEquiv hη hex
  have he : ∀ w, w = placeAt hη (e.symm w) := fun w => (e.apply_symm_apply w).symm
  refine ⟨1, one_ne_zero, fun w => D (e.symm w), ?_, ?_, fun w => ?_⟩
  · refine (D.support.finite_toSet.preimage (e.symm.injective.injOn)).subset fun w hw => ?_
    exact Finsupp.mem_support_iff.mpr hw
  · have h1 : (∑ᶠ w : Place (genericCurve hη), (D (e.symm w) : ℤ) * ((w.degree : ℕ) : ℤ)) =
        ∑ᶠ P, D P * (((placeAt hη P).degree : ℕ) : ℤ) := by
      rw [← finsum_comp_equiv e]
      exact finsum_congr fun P => by rw [Equiv.symm_apply_apply]; rfl
    change curveDegree D = ∑ᶠ w : Place (genericCurve hη), D (e.symm w) * ((w.degree : ℕ) : ℤ)
    rw [h1, finsum_eq_sum_of_support_subset _ (s := D.support) fun P hP => ?_]
    · rfl
    · exact Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hP)
  · set P := e.symm w
    have hw : w = placeAt hη P := he w
    have hcen : IsCentre w.toFF P.1 := by rw [hw]; exact isCentre_placeAt P
    refine ⟨P.1, (genericPoint_spec X.toScheme).specializes trivial, hcen, ?_⟩
    obtain ⟨U, hU, φ, hφ⟩ := hD P.1
    have hφ' : (X.toScheme.presheaf.stalkSpecializes
        ((genericPoint_spec X.toScheme).specializes trivial)).hom φ = φ := by
      rw [TopCat.Presheaf.stalkSpecializes_refl]
      rfl
    refine ⟨U, hU, φ, isUnit_iff_ne_zero.mpr hφ.1, fun Q hQ => ?_, ?_⟩
    · change D Q + ordAt 1 Q = ordAt ((X.toScheme.presheaf.stalkSpecializes
        ((genericPoint_spec X.toScheme).specializes trivial)).hom φ) Q
      rw [hφ', ordAt_one, add_zero, hφ.2 Q hQ]
    · change w.toFF φ = WithZero.exp (-(D P))
      rw [hw, placeAt_toFF, primeValuation_eq P hφ.1, ← hφ.2 P hU]

/-- The intersection numbers on a normal variety whose only curve is the generic point, when each place of this curve has a centre. The intersection number of a divisor with the curve is its degree. -/
def intersectionDataOfCurve : IntersectionData X where
  dot D _ := curveDegree (hη := hη) D
  dot_cartier D hD C := ⟨_, isIntersectionNumber_curveDegree hη hC hex hD C, curveDegree_toReal D⟩
  dot_add D D' _ _ _ := curveDegree_add D D'
  dot_smul r D _ _ := curveDegree_smul r D
  finiteDim := by
    have : Subsingleton (Curve X) :=
      ⟨fun C C' => Subtype.ext ((hC C).trans (hC C').symm)⟩
    exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

end Intersection

end MinimalModel
