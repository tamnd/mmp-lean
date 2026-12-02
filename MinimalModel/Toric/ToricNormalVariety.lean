/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.ToricVarietyDimension
import MinimalModel.Toric.ToricVarietyNormal
import MinimalModel.Toric.ToricVarietySeparated

/-!
# The toric variety of a fan as a normal variety

The last part of step A8 of the toric variety of a fan. Over a field `k`, the toric variety `X_Σ` of a fan with a cone is an integral scheme (step A6), separated (step A7), of finite type over `k` (step A6), normal and locally noetherian (step A8, `MinimalModel/Toric/ToricVarietyNormal.lean`). So it is a normal variety over `k` in the sense of `MinimalModel.NormalVariety`. Its dimension is `n` (`MinimalModel/Toric/ToricVarietyDimension.lean`).

## Main results

* `Fan.toNormalVariety`: the toric variety `X_Σ` of a fan with a cone, as a normal variety over `k`.
* `Fan.toNormalVariety_dim`: it has dimension `n`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace MinimalModel.Toric.Fan

variable {n : ℕ} (k : Type u) [Field k]

/-- **The toric variety `X_Σ` of a fan with a cone, as a normal variety over `k`.** -/
def toNormalVariety (F : Fan n) (hF : F.cones.Nonempty) : NormalVariety k where
  toScheme := F.toricVariety k
  str := F.toricVarietyHom k
  isIntegral := F.isIntegral_toricVariety k hF

/-- **The toric variety of a fan with a cone has dimension `n`** as a normal variety. -/
theorem toNormalVariety_dim (F : Fan n) (hF : F.cones.Nonempty) :
    (F.toNormalVariety k hF).dim = n := by
  unfold NormalVariety.dim
  have h : topologicalKrullDim (F.toNormalVariety k hF).toScheme = n :=
    F.topologicalKrullDim_toricVariety k hF
  rw [h]
  first
  | rfl
  | simp
  | exact ENat.toNat_coe n

end MinimalModel.Toric.Fan
