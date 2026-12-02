/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.OrbitIdealRay
import MinimalModel.Toric.ToricNormalVariety
import MinimalModel.Toric.Divisor
import MinimalModel.ForMathlib.FunctionFieldOpenImmersion

/-!
# The prime divisor `D_ρ` of a ray

The third part of step C1 of milestone S6. Each ray `ρ` of a fan `Σ` gives a torus-invariant prime
divisor `D_ρ` of the toric variety `X_Σ` (Cox, Little and Schenck, Section 3.2 and Section 4.1). In
the chart `U_ρ = Spec k[S_ρ]`, it is the point with the orbit ideal `I_ρ`, the prime spanned by the
monomials `χ^m` with `⟨m, u_ρ⟩ ≠ 0`. This prime has height one (`height_orbitIdeal_ray`), so the
point has coheight one in `U_ρ`, and so in `X_Σ`, since the chart is an open immersion.

## Main results

* `orbitPoint k hτ`: the point of `U_σ` with the prime ideal `I_τ`, for cones `τ ≤ σ`.
* `coheight_orbitPoint_ray`: for a ray `cone(u)` of a rational polyhedral cone `σ`, with `u`
  primitive, this point has coheight one.
* `Fan.rayPoint`, `Fan.coheight_rayPoint`: the image of this point in `X_Σ` for a ray `ρ` of `Σ`, in
  the chart `U_ρ`, has coheight one.
* `Fan.rayDivisor`: the prime divisor `D_ρ` of the normal variety `X_Σ` for a ray `ρ` of `Σ`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Order

namespace MinimalModel.Toric

variable {n : ℕ} (k : Type u) [Field k]

/-- The point of the chart `U_σ = Spec k[S_σ]` with the prime ideal `I_τ`, for cones `τ ≤ σ`. It is
the generic point of the closure of the torus orbit `O(τ)` in `U_σ`. -/
def orbitPoint {σ τ : PointedCone ℝ (NR n)} (hτ : τ ≤ σ) : affineToric k σ :=
  (⟨orbitIdeal k hτ, inferInstance⟩ : PrimeSpectrum (AddMonoidAlgebra k (dualMonoid σ)))

/-- For a ray `cone(u)` of a rational polyhedral cone `σ`, with `u` primitive, the point of `U_σ`
with the prime `I_ρ` has coheight one: `I_ρ` has height one. -/
theorem coheight_orbitPoint_ray {σ : PointedCone ℝ (NR n)} {u : Fin n → ℤ}
    (hσ : IsRationalPolyhedral σ) (hρ : (latticeCone {u}).IsFaceOf σ) (hu : IsPrimitive u) :
    coheight (orbitPoint k hρ.le) = 1 :=
  (idealHeight_eq_coheight (CommRingCat.of (AddMonoidAlgebra k (dualMonoid σ)))
    (orbitPoint k hρ.le)).symm.trans (height_orbitIdeal_ray k hσ hρ hu)

namespace Fan

/-- A ray of a fan, as a cone of the fan. -/
abbrev rayCone (F : Fan n) (ρ : F.Ray) : F.Cone :=
  ⟨ρ.1, F.rays_subset ρ.2⟩

/-- The cone of the primitive generator of a ray is a face of the ray. -/
theorem isFaceOf_latticeCone_generator (F : Fan n) (ρ : F.Ray) :
    (latticeCone {F.generator ρ}).IsFaceOf ρ.1 := by
  rw [F.latticeCone_generator ρ]
  exact PointedCone.IsFaceOf.refl _

/-- The point of `X_Σ` of a ray `ρ`: the image of the point of `U_ρ` with the prime `I_ρ`. -/
def rayPoint (F : Fan n) (ρ : F.Ray) : F.toricVariety k :=
  F.toricChart k (F.rayCone ρ) (orbitPoint k (F.isFaceOf_latticeCone_generator ρ).le)

/-- The point of a ray has coheight one in `X_Σ`. -/
theorem coheight_rayPoint (F : Fan n) (ρ : F.Ray) : coheight (F.rayPoint k ρ) = 1 :=
  (coheight_isOpenImmersion (F.toricChart k (F.rayCone ρ)) _).trans
    (coheight_orbitPoint_ray k (F.rational _ (F.rays_subset ρ.2))
      (F.isFaceOf_latticeCone_generator ρ) (F.isPrimitive_generator ρ))

/-- **The torus-invariant prime divisor `D_ρ` of a ray `ρ`** of a fan with a cone, as a prime divisor
of the normal variety `X_Σ` (Cox, Little and Schenck, Section 4.1). -/
def rayDivisor (F : Fan n) (hF : F.cones.Nonempty) (ρ : F.Ray) :
    PrimeDivisor (F.toNormalVariety k hF) :=
  ⟨F.rayPoint k ρ, F.coheight_rayPoint k ρ⟩

theorem rayDivisor_coe (F : Fan n) (hF : F.cones.Nonempty) (ρ : F.Ray) :
    (F.rayDivisor k hF ρ).1 = F.rayPoint k ρ :=
  rfl

end Fan

end MinimalModel.Toric
