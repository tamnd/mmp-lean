/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.RingTheory.KrullDimension.Field
import MinimalModel.ForMathlib.FunctionFieldSections
import MinimalModel.ForMathlib.HeightOneIntersection

/-!
# The algebraic Hartogs property on a normal scheme

Let `X` be an integral scheme that is locally noetherian, and let each stalk of `X` be integrally closed. This file proves that a rational function with no pole along the points of coheight one is regular.

* At a point `x` of coheight one, the stalk is a discrete valuation ring (`AlgebraicGeometry.Scheme.isDiscreteValuationRing_stalk_of_coheight_eq_one`). So a nonzero rational function `f` is in the image of the stalk at `x` if and only if `ord f x ≥ 0` (`AlgebraicGeometry.Scheme.ord_nonneg_iff`).
* Let `y` be a point of `X`, and let `f` be a rational function with `ord f x ≥ 0` at each point `x` of coheight one that specializes to `y`. Then `f` is in the image of the stalk at `y` (`AlgebraicGeometry.Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg`).
* Let `W` be a nonempty open set, and let `f` be a rational function with `ord f x ≥ 0` at each point `x` of coheight one in `W`. Then `f` is the image of a section of `𝒪_X` on `W` (`AlgebraicGeometry.Scheme.exists_germToFunctionField_eq_of_ord_nonneg`).

## The proof

Take an affine open set `U = Spec A` that contains `y`, and let `p` be the prime of `A` at `y`. The stalk `R` at `y` is the localization `A_p`, a noetherian domain that is integrally closed, with fraction field `k(X)`. By part 1 of the step A-gap (`IsIntegrallyClosed.exists_algebraMap_eq_of_height_eq_one`), it is enough to show that `f` is in the localization of `R` at each prime `P` of height one. The prime `q = P ∩ A` has height one and is in `p`. So its point `x` in `U` has coheight one and specializes to `y`. Thus `f` is in the stalk at `x`, which is `A_q`: there are `a` and `s ∉ q` in `A` with `s f = a`. The image of `s` in `R` is not in `P`.

This is Hartshorne, Algebraic Geometry, Proposition II.6.3A, glued to the stalks of a scheme. It is part 2 of the step A-gap of milestone S5. These are general facts that are not in Mathlib. They can go upstream.
-/

universe u

open CategoryTheory Order TopologicalSpace

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- On an integral scheme that is locally noetherian, the stalk at a point of coheight one is a discrete valuation ring when it is integrally closed. -/
theorem isDiscreteValuationRing_stalk_of_coheight_eq_one {x : X} (hx : coheight x = 1)
    [IsIntegrallyClosed (X.presheaf.stalk x)] : IsDiscreteValuationRing (X.presheaf.stalk x) := by
  have h1 : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  have hnf : ¬IsField (X.presheaf.stalk x) := by
    intro h
    have h2 := ringKrullDim_stalk_eq_coheight x
    rw [hx, ringKrullDim_eq_zero_of_isField h] at h2
    exact absurd h2 (by decide)
  have hm : IsLocalRing.maximalIdeal (X.presheaf.stalk x) ≠ ⊥ :=
    fun h => hnf ((IsLocalRing.isField_iff_maximalIdeal_eq).mpr h)
  have huniq : ∃! I : Ideal (X.presheaf.stalk x), I ≠ ⊥ ∧ I.IsPrime :=
    ⟨IsLocalRing.maximalIdeal _, ⟨hm, inferInstance⟩, fun I hI =>
      IsLocalRing.eq_maximalIdeal ((Ring.krullDimLE_one_iff_of_isPrime_bot.mp h1) I hI.1 hI.2)⟩
  have key := (IsDiscreteValuationRing.TFAE _ hnf).out 1 4
  exact key.mpr ⟨inferInstance, huniq⟩

/-- Let `x` be a point of coheight one with an integrally closed stalk. A nonzero rational function `f` is in the image of the stalk at `x` if and only if `ord f x ≥ 0`. -/
theorem ord_nonneg_iff {x : X} (hx : coheight x = 1) [IsIntegrallyClosed (X.presheaf.stalk x)]
    {f : X.functionField} (hf : f ≠ 0) :
    0 ≤ ord f x ↔ ∃ s : X.presheaf.stalk x, algebraMap _ X.functionField s = f := by
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one hx
  rw [le_ord_iff hx hf]
  change (1 : WithZero (Multiplicative ℤ)) ≤ Ring.ordFrac (X.presheaf.stalk x) f ↔ _
  rw [Ring.ordFrac_eq_valuation_inv]
  have hv : (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk x)).valuation
      X.functionField f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
  rw [one_le_inv₀ (zero_lt_iff.mpr hv)]
  constructor
  · exact IsDiscreteValuationRing.exists_lift_of_le_one
  · rintro ⟨s, rfl⟩
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one (K := X.functionField) _ s

/-- Let `x` be a point of coheight one with an integrally closed stalk. A rational function `f` with `ord f x ≥ 0` is in the image of the stalk at `x`. -/
theorem exists_algebraMap_eq_of_ord_nonneg {x : X} (hx : coheight x = 1)
    [IsIntegrallyClosed (X.presheaf.stalk x)] {f : X.functionField} (hf : 0 ≤ ord f x) :
    ∃ s : X.presheaf.stalk x, algebraMap _ X.functionField s = f := by
  by_cases h0 : f = 0
  · exact ⟨0, by rw [h0, map_zero]⟩
  exact (ord_nonneg_iff hx h0).mp hf

set_option backward.isDefEq.respectTransparency.types false in
/-- The algebraic Hartogs property at a point of an affine open set `U`. This is the main step of `exists_algebraMap_stalk_eq_of_ord_nonneg`. -/
theorem exists_algebraMap_stalk_eq_of_ord_nonneg_of_isAffineOpen
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {U : X.Opens} (hU : IsAffineOpen U)
    (y : U) {f : X.functionField} (h : ∀ x : X, coheight x = 1 → x ⤳ (y : X) → 0 ≤ ord f x) :
    ∃ s : X.presheaf.stalk (y : X), algebraMap _ X.functionField s = f := by
  have : Nonempty U := ⟨y⟩
  have := hX y
  have := hU.isLocalization_stalk y
  refine IsIntegrallyClosed.exists_algebraMap_eq_of_height_eq_one fun P hP hP1 => ?_
  -- The prime `q = P ∩ Γ(X, U)` has height one.
  let q : Ideal Γ(X, U) := P.comap (algebraMap Γ(X, U) (X.presheaf.stalk (y : X)))
  have hq : q.IsPrime := Ideal.comap_isPrime _ P
  have hq1 : q.height = 1 :=
    (IsLocalization.height_under (hU.primeIdealOf y).asIdeal.primeCompl P).trans hP1
  -- The prime `q` is in the prime of `y`.
  have hqp : q ≤ (hU.primeIdealOf y).asIdeal := fun a ha => by
    by_contra hap
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_comap.mp ha)
      (IsLocalization.map_units (X.presheaf.stalk (y : X))
        (⟨a, hap⟩ : (hU.primeIdealOf y).asIdeal.primeCompl)))
  -- The point `x` of `q` has coheight one and specializes to `y`.
  let Q : PrimeSpectrum Γ(X, U) := ⟨q, hq⟩
  have hxU : hU.fromSpec Q ∈ U := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact Set.mem_range_self Q
  have hx1 : coheight (hU.fromSpec Q) = 1 := by
    have e1 := coheight_eq_of_isOpenImmersion (x := (Q : Spec Γ(X, U))) hU.fromSpec
    have e2 := idealHeight_eq_coheight Γ(X, U) Q
    exact e1.trans (e2.symm.trans hq1)
  have hxy : hU.fromSpec Q ⤳ (y : X) := by
    have h1 : Q ⤳ hU.primeIdealOf y := (PrimeSpectrum.le_iff_specializes _ _).mp hqp
    have h2 := h1.map hU.fromSpec.continuous
    rwa [hU.fromSpec_primeIdealOf] at h2
  -- So `f` is in the stalk at `x`, which is the localization of `Γ(X, U)` at `q`.
  have := hX ((⟨hU.fromSpec Q, hxU⟩ : U) : X)
  obtain ⟨t, ht⟩ := exists_algebraMap_eq_of_ord_nonneg (x := ((⟨hU.fromSpec Q, hxU⟩ : U) : X))
    hx1 (h _ hx1 hxy)
  -- The point is not a variable of `U`, so the instance search does not find this algebra.
  letI := X.presheaf.algebra_section_stalk (⟨hU.fromSpec Q, hxU⟩ : U)
  have hloc : IsLocalization.AtPrime
      (X.presheaf.stalk ((⟨hU.fromSpec Q, hxU⟩ : U) : X)) q :=
    hU.isLocalization_stalk' Q hxU
  have := functionField_isScalarTower X U ⟨hU.fromSpec Q, hxU⟩
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj q.primeCompl t
  dsimp only at hs
  refine ⟨algebraMap Γ(X, U) _ a, algebraMap Γ(X, U) _ (s : Γ(X, U)), fun hsP => s.2 hsP, ?_⟩
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply Γ(X, U) (X.presheaf.stalk ((⟨hU.fromSpec Q, hxU⟩ : U) : X))
      X.functionField (s : Γ(X, U)),
    IsScalarTower.algebraMap_apply Γ(X, U) (X.presheaf.stalk ((⟨hU.fromSpec Q, hxU⟩ : U) : X))
      X.functionField a, ← hs, map_mul, ht, mul_comm]

/-- The algebraic Hartogs property at a point. Let `X` be an integral scheme that is locally noetherian, with integrally closed stalks. Let `y` be a point of `X`, and let `f` be a rational function with `ord f x ≥ 0` at each point `x` of coheight one that specializes to `y`. Then `f` is in the image of the stalk at `y`. -/
theorem exists_algebraMap_stalk_eq_of_ord_nonneg
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (y : X) {f : X.functionField}
    (h : ∀ x : X, coheight x = 1 → x ⤳ y → 0 ≤ ord f x) :
    ∃ s : X.presheaf.stalk y, algebraMap _ X.functionField s = f := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  exact exists_algebraMap_stalk_eq_of_ord_nonneg_of_isAffineOpen hX hU ⟨y, hyU⟩ h

/-- The algebraic Hartogs property on an open set. Let `X` be an integral scheme that is locally noetherian, with integrally closed stalks, and let `W` be a nonempty open set of `X`. A rational function `f` with `ord f x ≥ 0` at each point `x` of coheight one in `W` is the image of a section of `𝒪_X` on `W`. -/
theorem exists_germToFunctionField_eq_of_ord_nonneg
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (W : X.Opens) [Nonempty W]
    {f : X.functionField} (h : ∀ x : X, coheight x = 1 → x ∈ W → 0 ≤ ord f x) :
    ∃ t : Γ(X, W), X.germToFunctionField W t = f :=
  exists_germToFunctionField_eq W f fun w hw =>
    exists_algebraMap_stalk_eq_of_ord_nonneg hX w fun x hx hxw =>
      h x hx (hxw.mem_open W.isOpen hw)

/-- The image in the function field of a section on an open set `W` has `ord ≥ 0` at each point of coheight one in `W` with an integrally closed stalk. -/
theorem ord_germToFunctionField_nonneg (W : X.Opens) [Nonempty W] (t : Γ(X, W)) {x : X}
    (hx : coheight x = 1) (hxW : x ∈ W) [IsIntegrallyClosed (X.presheaf.stalk x)] :
    0 ≤ ord (X.germToFunctionField W t) x := by
  by_cases h0 : X.germToFunctionField W t = 0
  · simp [h0]
  exact (ord_nonneg_iff hx h0).mpr
    ⟨X.presheaf.germ W x hxW t, algebraMap_germ_eq_germToFunctionField (X := X) hxW t⟩

end AlgebraicGeometry.Scheme
