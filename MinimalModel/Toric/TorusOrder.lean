/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.Character

/-!
# The characters have no zeros or poles on the torus

The second part of step C2 of milestone S6. The character `χ^m` of `m ∈ M` is a unit of `k[M]`, the
ring of the torus chart `T_N = U_0` of `X_Σ`. So its image in the stalk of `X_Σ` at a point of the
torus is a unit, and the order of `χ^m` along a prime divisor of `X_Σ` that meets the torus is zero
(Cox, Little and Schenck, Section 4.1). With step C2b, the prime divisors that do not meet the torus
are the `D_ρ`, so `div χ^m` is supported on the `D_ρ`.

## Main results

* `Scheme.ord_algebraMap_of_isUnit`: on an integral locally noetherian scheme, the image in the
  function field of a unit of the stalk at `x` has order zero at `x`.
* `Fan.character_eq_algebraMap`: at a point `y` of the torus, `χ^m` is the image of a unit of the
  stalk of `X_Σ`.
* `Fan.ordAt_character_of_mem_torus`: `ord_P χ^m = 0` for a prime divisor `P` that meets the torus.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AddMonoidAlgebra

namespace MinimalModel.Toric

/-- On an integral locally noetherian scheme, the image in the function field of a unit of the
stalk at `x` has order zero at `x`. -/
theorem _root_.AlgebraicGeometry.Scheme.ord_algebraMap_of_isUnit {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] {x : X} {a : X.presheaf.stalk x} (ha : IsUnit a) :
    Scheme.ord (algebraMap (X.presheaf.stalk x) X.functionField a) x = 0 := by
  by_cases hx : Order.coheight x = 1
  · have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
    have hne : algebraMap (X.presheaf.stalk x) X.functionField a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha.ne_zero
    rw [Scheme.ord_eq_iff hx hne, ofAdd_zero]
    exact Ring.ordFrac_of_isUnit ha
  · exact Scheme.ord_eq_zero_of_coheight_neq_one hx _

variable {n : ℕ} (k : Type u) [Field k]

/-- A character `χ^m` is a unit of `k[M]`, with inverse `χ^{-m}`. -/
theorem isUnit_single_bot (m : Fin n → ℤ) :
    IsUnit (single (⟨m, mem_dualMonoid_bot m⟩ : dualMonoid (⊥ : PointedCone ℝ (NR n)))
      (1 : k)) := by
  refine IsUnit.of_mul_eq_one (single (⟨-m, mem_dualMonoid_bot _⟩ :
    dualMonoid (⊥ : PointedCone ℝ (NR n))) 1) ?_
  have h0 : (⟨m, mem_dualMonoid_bot m⟩ : dualMonoid (⊥ : PointedCone ℝ (NR n))) +
      ⟨-m, mem_dualMonoid_bot _⟩ = 0 := by
    apply Subtype.ext
    show m + -m = 0
    exact add_neg_cancel _
  rw [single_mul_single, mul_one, h0]
  rfl

namespace Fan

variable (F : Fan n) (hF : F.cones.Nonempty)

/-- The image in `X_Σ` of a point `y` of the torus `T_N`. -/
def torusPoint (y : affineToric k (⊥ : PointedCone ℝ (NR n))) : (F.toNormalVariety k hF).toScheme :=
  F.toricChart k (F.torusCone hF) y

/-- The germ of `χ^m` at a point `y` of the torus, as an element of the stalk of `X_Σ` at the image
of `y`. -/
def torusStalkChar (y : affineToric k (⊥ : PointedCone ℝ (NR n))) (m : Fin n → ℤ) :
    (F.toNormalVariety k hF).toScheme.presheaf.stalk (F.torusPoint k hF y) :=
  (stalkRingEquivOfIsOpenImmersion (F.toricChart k (F.torusCone hF)) y).symm
    ((affineToric k (⊥ : PointedCone ℝ (NR n))).presheaf.germ ⊤ y _root_.trivial
      ((Scheme.ΓSpecIso (CommRingCat.of
        (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))))).inv.hom
        (single ⟨m, mem_dualMonoid_bot m⟩ 1)))

/-- The germ of `χ^m` at a point of the torus is a unit. -/
theorem isUnit_torusStalkChar (y : affineToric k (⊥ : PointedCone ℝ (NR n))) (m : Fin n → ℤ) :
    IsUnit (F.torusStalkChar k hF y m) :=
  (((isUnit_single_bot k m).map _).map _).map _

/-- **At a point of the torus, `χ^m` is the image of a unit of the stalk of `X_Σ`.** -/
theorem character_eq_algebraMap (y : affineToric k (⊥ : PointedCone ℝ (NR n)))
    (m : Fin n → ℤ) :
    F.character k hF m = algebraMap ((F.toNormalVariety k hF).toScheme.presheaf.stalk
      (F.torusPoint k hF y)) (FF (F.toNormalVariety k hF))
      (F.torusStalkChar k hF y m) := by
  have := F.isIntegral_toricVariety k hF
  have : Nonempty (⊤ : (affineToric k (⊥ : PointedCone ℝ (NR n))).Opens) :=
    ⟨⟨y, _root_.trivial⟩⟩
  apply (functionFieldEquivOfIsOpenImmersion (F.toricChart k (F.torusCone hF))).injective
  refine (RingEquiv.apply_symm_apply _ _).trans ?_
  refine Eq.trans ?_ (functionFieldEquivOfIsOpenImmersion_algebraMap
    (F.toricChart k (F.torusCone hF)) y (F.torusStalkChar k hF y m)).symm
  refine Eq.trans ?_ (congrArg (algebraMap _ _) (RingEquiv.apply_symm_apply _ _).symm)
  exact (Scheme.algebraMap_germ_eq_germToFunctionField _ (U := ⊤) _root_.trivial _).symm

/-- **The order of a character along a prime divisor that meets the torus is zero.** If the generic
point of the prime divisor `P` of `X_Σ` lies in the torus chart, then `ord_P χ^m = 0`. -/
theorem ordAt_character_of_mem_torus (P : PrimeDivisor (F.toNormalVariety k hF))
    (hP : ∃ y, F.torusPoint k hF y = P.1) (m : Fin n → ℤ) :
    ordAt (F.character k hF m) P = 0 := by
  obtain ⟨y, hy⟩ := hP
  show Scheme.ord (F.character k hF m) P.1 = 0
  rw [← hy, F.character_eq_algebraMap k hF y m]
  exact Scheme.ord_algebraMap_of_isUnit (X := (F.toNormalVariety k hF).toScheme)
    (F.isUnit_torusStalkChar k hF y m)

end Fan

end MinimalModel.Toric
