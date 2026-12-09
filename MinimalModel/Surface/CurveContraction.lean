/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.AffineLine
import MinimalModel.Fidelity.AffinePlaneDivisors
import MinimalModel.Fidelity.Places
import MinimalModel.Surface.Hartogs
import MinimalModel.Surface.Points
import MinimalModel.Surface.PrincipalDivisor

/-!
# The contraction of a curve on a surface

Let `f : X → Y` be a morphism of normal surfaces over `k` that contracts a prime divisor `E` of `X` to a closed point `p` of `Y`: the fibre of `f` over `p` is the closure of `E`, and `f` is an isomorphism over `V = Y \ {p}`. This is the shape of the conclusion of Castelnuovo's contraction theorem (`MinimalModel.Castelnuovo`). The structure `MinimalModel.Surface.IsCurveContraction f E p` records these conditions.

This file gives:

* the points of `X` outside the closure of `E` are the points of `f⁻¹ V`, and `f` is a bijection from them to the points of `V`; `f` keeps the coheight there (`MinimalModel.Surface.IsCurveContraction.coheight_map`);
* `f` maps the generic point to the generic point, `f` is birational, and `f` gives an isomorphism `k(Y) ≃ k(X)` of the function fields (`MinimalModel.Surface.IsCurveContraction.fieldEquiv`), which keeps the orders of vanishing along the prime divisors other than `E`;
* the strict transform of a prime divisor and of a curve of `Y` (`MinimalModel.Surface.IsCurveContraction.strictPrime`, `MinimalModel.Surface.IsCurveContraction.strictCurve`); the curves of `X` are `E` and the strict transforms, and `f` contracts exactly `E` (`MinimalModel.Surface.IsCurveContraction.isContracted_iff`);
* the pullback `f^* D` of a Cartier divisor `D` of `Y` (`MinimalModel.Surface.IsCurveContraction.pullback`). Its coefficient along the strict transform of `P` is the coefficient of `D` along `P`, and its coefficient along `E` is the order along `E` of the pullback of a local equation of `D` near `p`. The pullback of a local equation of `D` on `U` is a local equation of `f^* D` on `f⁻¹ U` (`MinimalModel.Surface.IsCurveContraction.isDivOn_pullback`). So `f^* D` is Cartier, additive, effective when `D` is, and `f^* (div φ) = div (f^* φ)`.

The coefficient along `E` does not depend on the local equation by the algebraic Hartogs property of `Y` at `p` (`MinimalModel.exists_algebraMap_stalk_eq_of_ordAt_nonneg`): two local equations differ by a unit of the stalk at `p`, and its pullback is a unit of the stalk at the generic point of `E`.

The source is Hartshorne, Algebraic Geometry, Section V.3 and Proposition V.3.2 (for the blow-up, the inverse of the contraction).

This is step C1 of milestone S5.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

namespace Surface

variable {k : Type u} [Field k] {X Y : NormalVariety k}

/-- The morphism `f : X → Y` of normal surfaces contracts the prime divisor `E` of `X` to the closed point `p` of `Y`: `f` is proper and over `k`, the fibre of `f` over `p` is the closure of `E`, and `f` is an isomorphism over `Y \ {p}`. These are the conditions of the conclusion of Castelnuovo's contraction theorem (`MinimalModel.Castelnuovo`). -/
structure IsCurveContraction (f : X.toScheme ⟶ Y.toScheme) (E : PrimeDivisor X) (p : Y.toScheme) :
    Prop where
  dim_X : X.dim = 2
  dim_Y : Y.dim = 2
  comp_str : f ≫ Y.str = X.str
  isProper : IsProper f
  isClosed : IsClosed ({p} : Set Y.toScheme)
  map_eq : f.base E.1 = p
  preimage_eq : f.base ⁻¹' {p} = closure {E.1}
  isIso : IsIso (f ∣_ ⟨{p}ᶜ, isClosed.isOpen_compl⟩)

/-- The negative of a Cartier divisor is Cartier. -/
theorem isCartier_neg {D : Divisor ℤ X}
    (hD : IsCartier D) : IsCartier (-D) := fun x => by
  obtain ⟨U, hU, φ, hφ⟩ := hD x
  exact ⟨U, hU, φ⁻¹, inv_ne_zero hφ.1, fun P hP => by
    rw [Finsupp.neg_apply, hφ.2 P hP, ordAt_inv hφ.1]⟩

/-- The sum of two Cartier divisors is Cartier. -/
theorem isCartier_add {D D' : Divisor ℤ X}
    (hD : IsCartier D) (hD' : IsCartier D') : IsCartier (D + D') := fun x => by
  obtain ⟨U, hU, φ, hφ⟩ := hD x
  obtain ⟨U', hU', ψ, hψ⟩ := hD' x
  exact ⟨U ⊓ U', ⟨hU, hU'⟩, φ * ψ, (hφ.mono inf_le_left).mul (hψ.mono inf_le_right)⟩

namespace IsCurveContraction

variable {f : X.toScheme ⟶ Y.toScheme} {E : PrimeDivisor X} {p : Y.toScheme}
  (hf : IsCurveContraction f E p)

include hf

/-! ## Points -/

/-- The open set `V = Y \ {p}` over which `f` is an isomorphism. -/
def V : Y.toScheme.Opens := ⟨{p}ᶜ, hf.isClosed.isOpen_compl⟩

/-- A point of `Y` is in `V` exactly when it is not `p`. -/
theorem mem_V_iff {y : Y.toScheme} : y ∈ hf.V ↔ y ≠ p := Iff.rfl

/-- The morphism `f` is an isomorphism over `V`. -/
theorem isIso_restrict : IsIso (f ∣_ hf.V) := hf.isIso

/-- A point of `X` is over `V` exactly when it is not in the closure of `E`. -/
theorem mem_preimage_V_iff {x : X.toScheme} : x ∈ f ⁻¹ᵁ hf.V ↔ ¬ E.1 ⤳ x := by
  have h : f.base x = p ↔ x ∈ closure {E.1} := by
    rw [← Set.mem_singleton_iff, ← Set.mem_preimage, hf.preimage_eq]
  change f.base x ≠ p ↔ _
  rw [specializes_iff_mem_closure, ← h]

/-- The point `p` has coheight two. -/
theorem coheight_p : coheight p = 2 :=
  (NormalVariety.isClosed_singleton_iff_coheight_eq_two hf.dim_Y).mp hf.isClosed

/-- A prime divisor of `Y` is not the point `p`. -/
theorem ne_p (P : PrimeDivisor Y) : P.1 ≠ p := fun h => by
  have h1 := P.2
  rw [h, hf.coheight_p] at h1
  exact absurd h1 (by decide)

/-- A prime divisor of `X` other than `E` is over `V`. -/
theorem mem_preimage_V {Q : PrimeDivisor X} (hQ : Q ≠ E) : Q.1 ∈ f ⁻¹ᵁ hf.V :=
  hf.mem_preimage_V_iff.mpr fun h => hQ (PrimeDivisor.eq_of_specializes h).symm

/-- The point of `X` over a point `y` of `V`. -/
def lift (y : Y.toScheme) (hy : y ≠ p) : X.toScheme :=
  have := hf.isIso_restrict
  ((f ∣_ hf.V).homeomorph.symm ⟨y, hy⟩).1

/-- The point over `y` is over `V`. -/
theorem lift_mem (y : Y.toScheme) (hy : y ≠ p) : hf.lift y hy ∈ f ⁻¹ᵁ hf.V :=
  have := hf.isIso_restrict
  ((f ∣_ hf.V).homeomorph.symm ⟨y, hy⟩).2

/-- The point over `y` maps to `y`. -/
theorem map_lift (y : Y.toScheme) (hy : y ≠ p) : f.base (hf.lift y hy) = y := by
  have := hf.isIso_restrict
  have h := (f ∣_ hf.V).homeomorph.apply_symm_apply ⟨y, hy⟩
  rw [Scheme.Hom.homeomorph_apply] at h
  exact (morphismRestrict_base_coe f hf.V _).symm.trans (congrArg Subtype.val h)

/-- The point over the image of a point `x` over `V` is `x`. -/
theorem lift_map (x : X.toScheme) (hx : x ∈ f ⁻¹ᵁ hf.V) : hf.lift (f.base x) hx = x := by
  have := hf.isIso_restrict
  have e : (f ∣_ hf.V).homeomorph ⟨x, hx⟩ = ⟨f.base x, hx⟩ :=
    Subtype.ext (morphismRestrict_base_coe f hf.V _)
  have h : (f ∣_ hf.V).homeomorph.symm ⟨f.base x, hx⟩ = ⟨x, hx⟩ :=
    (congrArg (f ∣_ hf.V).homeomorph.symm e).symm.trans ((f ∣_ hf.V).homeomorph.symm_apply_apply _)
  exact congrArg Subtype.val h

/-- The point `p` is the image of the generic point of `E`, and each point of `V` is the image of a point over `V`. So `f` is surjective. -/
theorem surjective : Function.Surjective f.base := fun y => by
  by_cases hy : y = p
  · exact ⟨E.1, hf.map_eq.trans hy.symm⟩
  · exact ⟨hf.lift y hy, hf.map_lift y hy⟩

/-- The morphism `f` keeps the coheight of the points over `V`. -/
theorem coheight_map (x : X.toScheme) (hx : x ∈ f ⁻¹ᵁ hf.V) : coheight (f.base x) = coheight x := by
  have := hf.isIso_restrict
  have h1 := coheight_isOpenImmersion (f ⁻¹ᵁ hf.V).ι ⟨x, hx⟩
  have h2 := coheight_isOpenImmersion (f ∣_ hf.V) ⟨x, hx⟩
  have h3 := coheight_isOpenImmersion hf.V.ι ((f ∣_ hf.V) ⟨x, hx⟩)
  have e : hf.V.ι ((f ∣_ hf.V) ⟨x, hx⟩) = f.base x := morphismRestrict_base_coe f hf.V _
  rw [e] at h3
  rw [h3, h2, ← h1]
  rfl

/-- The generic point of `X` is over `V`. -/
theorem genericPoint_mem : genericPoint X.toScheme ∈ f ⁻¹ᵁ hf.V := by
  refine hf.mem_preimage_V_iff.mpr fun h => ?_
  have h' : genericPoint X.toScheme ⤳ E.1 := (genericPoint_spec X.toScheme).specializes trivial
  have he : E.1 = genericPoint X.toScheme := (h.antisymm h').eq
  have hmax : IsMax E.1 := fun y hy => by
    rw [he]
    exact (genericPoint_spec X.toScheme).specializes trivial
  have h1 := E.2
  rw [coheight_eq_zero.mpr hmax] at h1
  exact absurd h1 (by decide)

/-- The morphism `f` maps the generic point of `X` to the generic point of `Y`. -/
theorem map_genericPoint : f.base (genericPoint X.toScheme) = genericPoint Y.toScheme := by
  refine IsGenericPoint.eq ?_ (genericPoint_spec Y.toScheme)
  rw [isGenericPoint_iff_specializes]
  intro y
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨x, rfl⟩ := hf.surjective y
  exact ((genericPoint_spec X.toScheme).specializes trivial).map f.base.hom.continuous

/-- The open set `V` is not empty: it contains the generic point of `Y`. -/
theorem genericPoint_mem_V : genericPoint Y.toScheme ∈ hf.V := by
  rw [← hf.map_genericPoint]
  exact hf.genericPoint_mem

/-- The contraction of a curve is birational. -/
theorem isBirationalHom : IsBirationalHom f :=
  ⟨hf.V, ⟨_, hf.genericPoint_mem_V⟩, hf.isIso⟩

/-- The morphism `f` is an isomorphism on the stalks at the points over `V`. -/
theorem isIso_stalkMap (x : X.toScheme) (hx : x ∈ f ⁻¹ᵁ hf.V) : IsIso (f.stalkMap x) := by
  have := hf.isIso_restrict
  have : IsOpenImmersion (f ∣_ hf.V) := inferInstance
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (morphismRestrictStalkMap f hf.V ⟨x, hx⟩)).mp
    (inferInstanceAs (IsIso ((f ∣_ hf.V).stalkMap (⟨x, hx⟩ : f ⁻¹ᵁ hf.V))))

/-! ## The function fields -/

/-- The isomorphism `k(Y) ≃ k(X)` of the function fields given by the contraction `f`. It is the map of stalks of `f` at the generic point of `X`. -/
def fieldEquiv : FF Y ≃+* FF X :=
  have := hf.isIso_stalkMap _ hf.genericPoint_mem
  (Y.toScheme.presheaf.stalkCongr (.of_eq hf.map_genericPoint)).symm.commRingCatIsoToRingEquiv.trans
    (asIso (f.stalkMap (genericPoint X.toScheme))).commRingCatIsoToRingEquiv

/-- The isomorphism `fieldEquiv` is compatible with the maps of stalks of `f`. -/
theorem fieldEquiv_algebraMap (x : X.toScheme) (a : Y.toScheme.presheaf.stalk (f.base x)) :
    hf.fieldEquiv (algebraMap _ (FF Y) a) =
      algebraMap (X.toScheme.presheaf.stalk x) (FF X) (f.stalkMap x a) := by
  have h3 : genericPoint X.toScheme ⤳ x := (genericPoint_spec X.toScheme).specializes trivial
  have h1 : f.base (genericPoint X.toScheme) ⤳ genericPoint Y.toScheme :=
    (Inseparable.of_eq hf.map_genericPoint).specializes
  have h2 : genericPoint Y.toScheme ⤳ f.base x := (genericPoint_spec Y.toScheme).specializes trivial
  change f.stalkMap (genericPoint X.toScheme) (Y.toScheme.presheaf.stalkSpecializes h1
      (Y.toScheme.presheaf.stalkSpecializes h2 a)) =
    X.toScheme.presheaf.stalkSpecializes h3 (f.stalkMap x a)
  rw [TopCat.Presheaf.stalkSpecializes_comp_apply]
  exact f.stalkSpecializes_stalkMap_apply (genericPoint X.toScheme) x h3 a

/-- The ring isomorphism of stalks of `f` at a point over `V`. -/
def stalkEquiv (x : X.toScheme) (hx : x ∈ f ⁻¹ᵁ hf.V) :
    Y.toScheme.presheaf.stalk (f.base x) ≃+* X.toScheme.presheaf.stalk x :=
  have := hf.isIso_stalkMap x hx
  (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv

/-- Let `x` be a point of coheight one over `V`. Then the order of vanishing at `x` of the pullback of a rational function `φ` is the order of `φ` at `f x`. -/
theorem ord_fieldEquiv (x : X.toScheme) (hx : x ∈ f ⁻¹ᵁ hf.V) (hc : coheight x = 1)
    (φ : FF Y) : Scheme.ord (hf.fieldEquiv φ) x = Scheme.ord φ (f.base x) := by
  have hfx : coheight (f.base x) = 1 := (hf.coheight_map x hx).trans hc
  have := isDiscreteValuationRing_stalk (X := X) ⟨x, hc⟩
  have := isDiscreteValuationRing_stalk (X := Y) ⟨f.base x, hfx⟩
  rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hfx, Scheme.ord_eq_ordHom_of_coheight_eq_one hc]
  congr 2
  change Ring.ordFrac (X.toScheme.presheaf.stalk x) (hf.fieldEquiv φ) =
    Ring.ordFrac (Y.toScheme.presheaf.stalk (f.base x)) φ
  exact IsDiscreteValuationRing.ordFrac_ringEquiv (hf.stalkEquiv x hx) hf.fieldEquiv
    (hf.fieldEquiv_algebraMap x) φ

/-- A rational function regular at `f x` pulls back to a rational function regular at `x`. -/
theorem fieldEquiv_mem_stalkSubring (x : X.toScheme) {φ : FF Y}
    (h : ∀ Q : PrimeDivisor Y, Q.1 ⤳ f.base x → 0 ≤ ordAt φ Q) :
    hf.fieldEquiv φ ∈ stalkSubring x := by
  obtain ⟨a, rfl⟩ := exists_algebraMap_stalk_eq_of_ordAt_nonneg (f.base x) h
  rw [hf.fieldEquiv_algebraMap x]
  exact RingHom.mem_range_self _ _

/-- A rational function with no pole along the prime divisors of `Y` through `f x` pulls back to a rational function with no pole along the prime divisors of `X` through `x`. -/
theorem ordAt_fieldEquiv_nonneg (x : X.toScheme) {φ : FF Y} (hφ : φ ≠ 0)
    (h : ∀ Q : PrimeDivisor Y, Q.1 ⤳ f.base x → 0 ≤ ordAt φ Q) (Q : PrimeDivisor X)
    (hQ : Q.1 ⤳ x) : 0 ≤ ordAt (hf.fieldEquiv φ) Q := by
  have hφ' : hf.fieldEquiv φ ≠ 0 := (map_ne_zero _).mpr hφ
  refine (mem_stalkSubring_iff Q hφ').mp ?_
  exact hf.fieldEquiv_mem_stalkSubring Q.1 fun Q' hQ' => h Q' (hQ'.trans (hQ.map f.base.hom.continuous))

/-- A rational function with order zero along the prime divisors of `Y` through `f x` pulls back to a rational function with order zero along the prime divisors of `X` through `x`. -/
theorem ordAt_fieldEquiv_eq_zero (x : X.toScheme) {φ : FF Y} (hφ : φ ≠ 0)
    (h : ∀ Q : PrimeDivisor Y, Q.1 ⤳ f.base x → ordAt φ Q = 0) (Q : PrimeDivisor X)
    (hQ : Q.1 ⤳ x) : ordAt (hf.fieldEquiv φ) Q = 0 := by
  have h1 := hf.ordAt_fieldEquiv_nonneg x hφ (fun Q' hQ' => (h Q' hQ').ge) Q hQ
  have h2 := hf.ordAt_fieldEquiv_nonneg x (inv_ne_zero hφ)
    (fun Q' hQ' => by rw [ordAt_inv hφ, h Q' hQ', neg_zero]) Q hQ
  rw [map_inv₀, ordAt_inv ((map_ne_zero _).mpr hφ)] at h2
  omega

/-! ## Prime divisors and curves -/

/-- The image of a prime divisor of `X` other than `E`: a prime divisor of `Y`. -/
def pushPrime (Q : PrimeDivisor X) (hQ : Q ≠ E) : PrimeDivisor Y :=
  ⟨f.base Q.1, (hf.coheight_map Q.1 (hf.mem_preimage_V hQ)).trans Q.2⟩

/-- The point of the image of a prime divisor `Q` is the image of the point of `Q`. -/
@[simp]
theorem pushPrime_coe (Q : PrimeDivisor X) (hQ : Q ≠ E) : (hf.pushPrime Q hQ).1 = f.base Q.1 :=
  rfl

/-- The strict transform of a prime divisor `P` of `Y`: the prime divisor of `X` over `P`. -/
def strictPrime (P : PrimeDivisor Y) : PrimeDivisor X :=
  ⟨hf.lift P.1 (hf.ne_p P), by
    rw [← hf.coheight_map _ (hf.lift_mem _ _), hf.map_lift]
    exact P.2⟩

/-- The point of the strict transform of `P` is the point over the point of `P`. -/
theorem strictPrime_coe (P : PrimeDivisor Y) : (hf.strictPrime P).1 = hf.lift P.1 (hf.ne_p P) :=
  rfl

/-- The strict transform of `P` maps to `P`. -/
theorem map_strictPrime (P : PrimeDivisor Y) : f.base (hf.strictPrime P).1 = P.1 :=
  hf.map_lift _ _

/-- The strict transform of a prime divisor is not `E`. -/
theorem strictPrime_ne (P : PrimeDivisor Y) : hf.strictPrime P ≠ E := fun h => by
  have h1 := hf.map_strictPrime P
  rw [h, hf.map_eq] at h1
  exact hf.ne_p P h1.symm

/-- The image of the strict transform of `P` is `P`. -/
theorem pushPrime_strictPrime (P : PrimeDivisor Y) :
    hf.pushPrime (hf.strictPrime P) (hf.strictPrime_ne P) = P :=
  Subtype.ext (hf.map_strictPrime P)

/-- The strict transform of the image of a prime divisor `Q ≠ E` is `Q`. -/
theorem strictPrime_pushPrime (Q : PrimeDivisor X) (hQ : Q ≠ E) :
    hf.strictPrime (hf.pushPrime Q hQ) = Q :=
  Subtype.ext (hf.lift_map Q.1 (hf.mem_preimage_V hQ))

/-- The strict transform of prime divisors is injective. -/
theorem strictPrime_injective : Function.Injective hf.strictPrime := fun P P' h => by
  rw [← hf.pushPrime_strictPrime P, ← hf.pushPrime_strictPrime P']
  congr 1

/-- Each prime divisor of `X` is `E` or a strict transform. -/
theorem eq_or_exists_strictPrime (Q : PrimeDivisor X) : Q = E ∨ ∃ P, hf.strictPrime P = Q := by
  by_cases hQ : Q = E
  · exact Or.inl hQ
  · exact Or.inr ⟨_, hf.strictPrime_pushPrime Q hQ⟩

/-- The order along a prime divisor `Q ≠ E` of the pullback of a rational function is its order along the image of `Q`. -/
theorem ordAt_fieldEquiv (Q : PrimeDivisor X) (hQ : Q ≠ E) (φ : FF Y) :
    ordAt (hf.fieldEquiv φ) Q = ordAt φ (hf.pushPrime Q hQ) :=
  hf.ord_fieldEquiv Q.1 (hf.mem_preimage_V hQ) Q.2 φ

/-- The order along the strict transform of `P` of the pullback of a rational function is its order along `P`. -/
theorem ordAt_fieldEquiv_strictPrime (P : PrimeDivisor Y) (φ : FF Y) :
    ordAt (hf.fieldEquiv φ) (hf.strictPrime P) = ordAt φ P := by
  rw [hf.ordAt_fieldEquiv _ (hf.strictPrime_ne P), hf.pushPrime_strictPrime]

/-- The curve `E` of the surface `X`. -/
def exceptionalCurve : Curve X := NormalVariety.primeDivisorEquivCurve hf.dim_X E

/-- The point of the curve `E` is the point of the prime divisor `E`. -/
@[simp]
theorem exceptionalCurve_coe : hf.exceptionalCurve.1 = E.1 := rfl

/-- The strict transform of a curve `C` of the surface `Y`. -/
def strictCurve (C : Curve Y) : Curve X :=
  NormalVariety.primeDivisorEquivCurve hf.dim_X
    (hf.strictPrime ((NormalVariety.primeDivisorEquivCurve hf.dim_Y).symm C))

/-- The strict transform of the curve `C` maps to `C`. -/
theorem map_strictCurve (C : Curve Y) : f.base (hf.strictCurve C).1 = C.1 :=
  hf.map_strictPrime _

/-- The strict transform of a curve is not `E`. -/
theorem strictCurve_ne (C : Curve Y) : hf.strictCurve C ≠ hf.exceptionalCurve := fun h =>
  hf.strictPrime_ne _ ((NormalVariety.primeDivisorEquivCurve hf.dim_X).injective h)

/-- The strict transform of curves is injective. -/
theorem strictCurve_injective : Function.Injective hf.strictCurve := fun C C' h =>
  (NormalVariety.primeDivisorEquivCurve hf.dim_Y).symm.injective
    (hf.strictPrime_injective ((NormalVariety.primeDivisorEquivCurve hf.dim_X).injective h))

/-- Each curve of `X` is `E` or the strict transform of a curve of `Y`. -/
theorem eq_or_exists_strictCurve (C : Curve X) :
    C = hf.exceptionalCurve ∨ ∃ C', hf.strictCurve C' = C := by
  rcases hf.eq_or_exists_strictPrime ((NormalVariety.primeDivisorEquivCurve hf.dim_X).symm C) with
    h | ⟨P, hP⟩
  · left
    rw [← (NormalVariety.primeDivisorEquivCurve hf.dim_X).apply_symm_apply C, h]
    rfl
  · right
    refine ⟨NormalVariety.primeDivisorEquivCurve hf.dim_Y P, ?_⟩
    rw [← (NormalVariety.primeDivisorEquivCurve hf.dim_X).apply_symm_apply C, ← hP]
    unfold strictCurve
    rw [Equiv.symm_apply_apply]

/-- The contraction `f` contracts the curve `E` and no other curve. -/
theorem isContracted_iff (C : Curve X) : IsContracted f C ↔ C = hf.exceptionalCurve := by
  constructor
  · intro h
    rcases hf.eq_or_exists_strictCurve C with h' | ⟨C', rfl⟩
    · exact h'
    · unfold IsContracted at h
      rw [hf.map_strictCurve, NormalVariety.isClosed_singleton_iff_coheight_eq_two hf.dim_Y,
        (NormalVariety.coheight_eq_one_iff_height_eq_one hf.dim_Y).mpr C'.2] at h
      exact absurd h (by decide)
  · rintro rfl
    unfold IsContracted
    rw [exceptionalCurve_coe, hf.map_eq]
    exact hf.isClosed

/-! ## The pullback of Cartier divisors -/

omit hf in
/-- A local equation of the divisor `D` of `Y` near the point `p`, if there is one, and `1` otherwise. -/
def localEquation (D : Divisor ℤ Y) (p : Y.toScheme) : FF Y :=
  open Classical in
  if h : ∃ φ : FF Y, ∃ U : Y.toScheme.Opens, p ∈ U ∧ IsDivOn D φ U then h.choose else 1

/-- The coefficient along `E` of the pullback of a divisor `D` of `Y`: the order along `E` of the pullback of a local equation of `D` near `p`. -/
def pullbackCoeff (D : Divisor ℤ Y) : ℤ := ordAt (hf.fieldEquiv (localEquation D p)) E

/-- The order along `E` of the pullback of a rational function that has order zero along the prime divisors of `Y` through `p` is zero. -/
theorem ordAt_fieldEquiv_E_eq_zero {φ : FF Y} (hφ : φ ≠ 0)
    (h : ∀ Q : PrimeDivisor Y, Q.1 ⤳ p → ordAt φ Q = 0) : ordAt (hf.fieldEquiv φ) E = 0 :=
  hf.ordAt_fieldEquiv_eq_zero E.1 hφ (fun Q hQ => h Q (hf.map_eq ▸ hQ)) E (specializes_refl _)

/-- Two local equations of `D` near `p` give the same order along `E`. -/
theorem ordAt_fieldEquiv_E_congr {D : Divisor ℤ Y} {φ ψ : FF Y} {U U' : Y.toScheme.Opens}
    (hφ : IsDivOn D φ U) (hψ : IsDivOn D ψ U') (hU : p ∈ U) (hU' : p ∈ U') :
    ordAt (hf.fieldEquiv φ) E = ordAt (hf.fieldEquiv ψ) E := by
  have hg : φ * ψ⁻¹ ≠ 0 := mul_ne_zero hφ.1 (inv_ne_zero hψ.1)
  have h0 := hf.ordAt_fieldEquiv_E_eq_zero hg fun Q hQ => by
    rw [ordAt_mul hφ.1 (inv_ne_zero hψ.1), ordAt_inv hψ.1, ← hφ.2 Q (hQ.mem_open U.isOpen hU),
      ← hψ.2 Q (hQ.mem_open U'.isOpen hU'), add_neg_cancel]
  have hφ' : hf.fieldEquiv φ ≠ 0 := (map_ne_zero _).mpr hφ.1
  have hψ' : hf.fieldEquiv ψ ≠ 0 := (map_ne_zero _).mpr hψ.1
  rw [map_mul, map_inv₀, ordAt_mul hφ' (inv_ne_zero hψ'), ordAt_inv hψ'] at h0
  omega

/-- The coefficient of the pullback along `E` is the order along `E` of the pullback of any local equation of `D` near `p`. -/
theorem pullbackCoeff_eq {D : Divisor ℤ Y} {φ : FF Y} {U : Y.toScheme.Opens} (hφ : IsDivOn D φ U)
    (hU : p ∈ U) : hf.pullbackCoeff D = ordAt (hf.fieldEquiv φ) E := by
  have h : ∃ φ : FF Y, ∃ U : Y.toScheme.Opens, p ∈ U ∧ IsDivOn D φ U := ⟨φ, U, hU, hφ⟩
  obtain ⟨U', hU', hφ'⟩ := h.choose_spec
  unfold pullbackCoeff localEquation
  rw [dif_pos h]
  exact hf.ordAt_fieldEquiv_E_congr hφ' hφ hU' hU

/-- The pullback `f^* D` of a divisor `D` of `Y`. Its coefficient along the strict transform of a prime divisor `P` is `D P`, and its coefficient along `E` is `pullbackCoeff D`. It is the pullback of Cartier divisors when `D` is Cartier. -/
def pullback (D : Divisor ℤ Y) : Divisor ℤ X :=
  Finsupp.mapDomain hf.strictPrime D + Finsupp.single E (hf.pullbackCoeff D)

/-- The coefficient of `f^* D` along `E` is `pullbackCoeff D`. -/
theorem pullback_apply_self (D : Divisor ℤ Y) : hf.pullback D E = hf.pullbackCoeff D := by
  rw [pullback, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.mapDomain_notin_range,
    zero_add]
  rintro ⟨P, hP⟩
  exact hf.strictPrime_ne P hP

/-- The coefficient of `f^* D` along the strict transform of `P` is the coefficient of `D` along `P`. -/
theorem pullback_apply_strictPrime (D : Divisor ℤ Y) (P : PrimeDivisor Y) :
    hf.pullback D (hf.strictPrime P) = D P := by
  rw [pullback, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hf.strictPrime_injective,
    Finsupp.single_eq_of_ne (hf.strictPrime_ne P), add_zero]

/-- The coefficient of `f^* D` along a prime divisor `Q ≠ E` is the coefficient of `D` along the image of `Q`. -/
theorem pullback_apply_of_ne (D : Divisor ℤ Y) (Q : PrimeDivisor X) (hQ : Q ≠ E) :
    hf.pullback D Q = D (hf.pushPrime Q hQ) := by
  conv_lhs => rw [← hf.strictPrime_pushPrime Q hQ]
  exact hf.pullback_apply_strictPrime D _

/-- The pullback of a local equation of `D` on `U` is a local equation of `f^* D` on `f⁻¹ U`. -/
theorem isDivOn_pullback {D : Divisor ℤ Y} {φ : FF Y} {U : Y.toScheme.Opens}
    (hφ : IsDivOn D φ U) : IsDivOn (hf.pullback D) (hf.fieldEquiv φ) (f ⁻¹ᵁ U) := by
  refine ⟨(map_ne_zero _).mpr hφ.1, fun Q hQ => ?_⟩
  by_cases hQE : Q = E
  · subst hQE
    have hU : p ∈ U := by
      rw [← hf.map_eq]
      exact hQ
    rw [hf.pullback_apply_self, hf.pullbackCoeff_eq hφ hU]
  · rw [hf.pullback_apply_of_ne D Q hQE, hf.ordAt_fieldEquiv Q hQE]
    exact hφ.2 _ hQ

/-- The pullback of a Cartier divisor is Cartier. -/
theorem isCartier_pullback {D : Divisor ℤ Y} (hD : IsCartier D) : IsCartier (hf.pullback D) :=
  fun x => by
    obtain ⟨U, hU, φ, hφ⟩ := hD (f.base x)
    exact ⟨f ⁻¹ᵁ U, hU, _, hf.isDivOn_pullback hφ⟩

/-- The pullback of a global equation of `D` is a global equation of `f^* D`. -/
theorem isDivOn_univ_pullback {D : Divisor ℤ Y} {φ : FF Y} (hφ : IsDivOn D φ Set.univ) :
    IsDivOn (hf.pullback D) (hf.fieldEquiv φ) Set.univ := by
  have h := hf.isDivOn_pullback (U := ⊤) (hφ.mono fun _ _ => trivial)
  exact ⟨h.1, fun Q _ => h.2 Q trivial⟩

/-- The pullback of a principal divisor is principal. -/
theorem isPrincipal_pullback {D : Divisor ℤ Y} (hD : IsPrincipal D) : IsPrincipal (hf.pullback D) :=
  let ⟨_, hφ⟩ := hD
  ⟨_, hf.isDivOn_univ_pullback hφ⟩

/-- The pullback of the divisor of `φ` is the divisor of the pullback of `φ`. -/
theorem pullback_divisorOf {φ : FF Y} (hφ : φ ≠ 0) :
    hf.pullback (divisorOf φ) = divisorOf (hf.fieldEquiv φ) := by
  have h := hf.isDivOn_univ_pullback (isDivOn_divisorOf hφ)
  ext Q
  rw [h.2 Q trivial, divisorOf_apply]

/-- The pullback of the zero divisor is zero. -/
theorem pullback_zero : hf.pullback 0 = 0 := by
  have h : IsDivOn (0 : Divisor ℤ Y) 1 Set.univ :=
    ⟨one_ne_zero, fun P _ => by rw [Finsupp.zero_apply, ordAt_one]⟩
  have h' := hf.isDivOn_univ_pullback h
  ext Q
  rw [h'.2 Q trivial, map_one, ordAt_one, Finsupp.zero_apply]

/-- The pullback is additive on Cartier divisors. -/
theorem pullback_add {D D' : Divisor ℤ Y} (hD : IsCartier D) (hD' : IsCartier D') :
    hf.pullback (D + D') = hf.pullback D + hf.pullback D' := by
  ext Q
  by_cases hQE : Q = E
  · subst hQE
    obtain ⟨U, hU, φ, hφ⟩ := hD p
    obtain ⟨U', hU', ψ, hψ⟩ := hD' p
    have h1 : IsDivOn (D + D') (φ * ψ) ↑(U ⊓ U') := (hφ.mono inf_le_left).mul (hψ.mono inf_le_right)
    rw [Finsupp.add_apply, hf.pullback_apply_self, hf.pullback_apply_self, hf.pullback_apply_self,
      hf.pullbackCoeff_eq h1 ⟨hU, hU'⟩, hf.pullbackCoeff_eq hφ hU, hf.pullbackCoeff_eq hψ hU',
      map_mul, ordAt_mul ((map_ne_zero _).mpr hφ.1) ((map_ne_zero _).mpr hψ.1)]
  · rw [Finsupp.add_apply, hf.pullback_apply_of_ne _ Q hQE, hf.pullback_apply_of_ne _ Q hQE,
      hf.pullback_apply_of_ne _ Q hQE, Finsupp.add_apply]

/-- The pullback commutes with negation on Cartier divisors. -/
theorem pullback_neg {D : Divisor ℤ Y} (hD : IsCartier D) : hf.pullback (-D) = -hf.pullback D := by
  ext Q
  by_cases hQE : Q = E
  · subst hQE
    obtain ⟨U, hU, φ, hφ⟩ := hD p
    have h1 : IsDivOn (-D) φ⁻¹ U :=
      ⟨inv_ne_zero hφ.1, fun P hP => by rw [Finsupp.neg_apply, hφ.2 P hP, ordAt_inv hφ.1]⟩
    rw [Finsupp.neg_apply, hf.pullback_apply_self, hf.pullback_apply_self,
      hf.pullbackCoeff_eq h1 hU, hf.pullbackCoeff_eq hφ hU, map_inv₀,
      ordAt_inv ((map_ne_zero _).mpr hφ.1)]
  · rw [Finsupp.neg_apply, hf.pullback_apply_of_ne _ Q hQE, hf.pullback_apply_of_ne _ Q hQE,
      Finsupp.neg_apply]

/-- The pullback commutes with subtraction on Cartier divisors. -/
theorem pullback_sub {D D' : Divisor ℤ Y} (hD : IsCartier D) (hD' : IsCartier D') :
    hf.pullback (D - D') = hf.pullback D - hf.pullback D' := by
  rw [sub_eq_add_neg, hf.pullback_add hD (isCartier_neg hD'), hf.pullback_neg hD', ← sub_eq_add_neg]

/-- The pullback commutes with integer multiples on Cartier divisors. -/
theorem pullback_zsmul {D : Divisor ℤ Y} (hD : IsCartier D) (n : ℤ) :
    hf.pullback (n • D) = n • hf.pullback D := by
  ext Q
  by_cases hQE : Q = E
  · subst hQE
    obtain ⟨U, hU, φ, hφ⟩ := hD p
    rw [Finsupp.smul_apply, smul_eq_mul, hf.pullback_apply_self, hf.pullback_apply_self,
      hf.pullbackCoeff_eq (hφ.zpow n) hU, hf.pullbackCoeff_eq hφ hU, map_zpow₀,
      ordAt_zpow ((map_ne_zero _).mpr hφ.1)]
  · rw [Finsupp.smul_apply, hf.pullback_apply_of_ne _ Q hQE, hf.pullback_apply_of_ne _ Q hQE,
      Finsupp.smul_apply]

/-- The pullback of an effective Cartier divisor is effective. -/
theorem pullback_nonneg {D : Divisor ℤ Y} (hD : IsCartier D) (h0 : 0 ≤ D) : 0 ≤ hf.pullback D := by
  intro Q
  rw [Finsupp.zero_apply]
  by_cases hQE : Q = E
  · subst hQE
    obtain ⟨U, hU, φ, hφ⟩ := hD p
    rw [hf.pullback_apply_self, hf.pullbackCoeff_eq hφ hU]
    refine hf.ordAt_fieldEquiv_nonneg Q.1 hφ.1 (fun P hP => ?_) Q (specializes_refl _)
    rw [← hφ.2 P ((hf.map_eq ▸ hP).mem_open U.isOpen hU)]
    exact h0 P
  · rw [hf.pullback_apply_of_ne _ Q hQE]
    exact h0 _

/-- The pullback of a Cartier divisor that is `0` near `p` has coefficient `0` along `E`. -/
theorem pullbackCoeff_eq_zero {D : Divisor ℤ Y} {U : Y.toScheme.Opens} (hU : p ∈ U)
    (h : ∀ P : PrimeDivisor Y, P.1 ∈ U → D P = 0) : hf.pullbackCoeff D = 0 := by
  have h1 : IsDivOn D 1 U := ⟨one_ne_zero, fun P hP => by rw [h P hP, ordAt_one]⟩
  rw [hf.pullbackCoeff_eq h1 hU, map_one, ordAt_one]

end IsCurveContraction

end Surface

end MinimalModel
