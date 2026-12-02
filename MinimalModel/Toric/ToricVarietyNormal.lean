/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.OpenImmersionStalk
import MinimalModel.Statements.Basic
import MinimalModel.Toric.DualMonoidAlgebra
import MinimalModel.Toric.ToricVarietyIntegral

/-!
# The toric variety of a fan is normal

The first part of step A8 of the toric variety of a fan. Over a field `k`, the ring `k[S_σ]` of a rational polyhedral cone is an integrally closed domain (step A3, `MinimalModel.Toric.IsRationalPolyhedral.isIntegrallyClosed`), so each stalk of the chart `U_σ = Spec k[S_σ]`, a localization of `k[S_σ]`, is integrally closed. The charts are open immersions that cover `X_Σ`, so each stalk of `X_Σ` is integrally closed: `X_Σ` is a normal scheme (Cox, Little and Schenck, Theorem 3.1.5). As `X_Σ` is locally of finite type over the field `k`, it is also locally noetherian.

## Main results

* `isNormalScheme_affineToric`: the affine toric variety `U_σ` of a rational polyhedral cone is normal.
* `Fan.isNormalScheme_toricVariety`: the toric variety `X_Σ` of a fan is normal.
* `Fan.isLocallyNoetherian_toricVariety`: the toric variety `X_Σ` of a fan is locally noetherian.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace MinimalModel.Toric

variable {n : ℕ} (k : Type u) [Field k]

/-- **The affine toric variety `U_σ = Spec k[S_σ]` of a rational polyhedral cone is normal**: each
stalk is a localization of the integrally closed domain `k[S_σ]`. -/
theorem isNormalScheme_affineToric {σ : PointedCone ℝ (NR n)} (hσ : IsRationalPolyhedral σ) :
    IsNormalScheme (affineToric k σ) := by
  have := hσ.isIntegrallyClosed k
  have h : IsNormalScheme (Spec (CommRingCat.of (AddMonoidAlgebra k (dualMonoid σ)))) := by
    refine ⟨fun x => ?_⟩
    let p : PrimeSpectrum (AddMonoidAlgebra k (dualMonoid σ)) := x
    exact isIntegrallyClosed_of_isLocalization (R := AddMonoidAlgebra k (dualMonoid σ))
      ((Spec.structureSheaf (AddMonoidAlgebra k (dualMonoid σ))).presheaf.stalk p)
      p.asIdeal.primeCompl (Ideal.primeCompl_le_nonZeroDivisors _)
  exact h

namespace Fan

/-- **The toric variety of a fan is normal**: each point lies on a chart `U_σ`, an open immersion
from a normal scheme. -/
instance isNormalScheme_toricVariety (F : Fan n) : IsNormalScheme (F.toricVariety k) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨σ, y, rfl⟩ := F.exists_toricChart_eq k x
  have := (isNormalScheme_affineToric k (F.rational σ.1 σ.2)).isIntegrallyClosed_stalk y
  exact isIntegrallyClosed_stalk_of_isOpenImmersion (F.toricChart k σ) y

/-- The toric variety of a fan is locally noetherian, as it is locally of finite type over the
field `k`. -/
instance isLocallyNoetherian_toricVariety (F : Fan n) : IsLocallyNoetherian (F.toricVariety k) :=
  LocallyOfFiniteType.isLocallyNoetherian (F.toricVarietyHom k)

end Fan

end MinimalModel.Toric
