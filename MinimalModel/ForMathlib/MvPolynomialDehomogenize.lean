/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Localization.FractionRing
import MinimalModel.ForMathlib.MvPolynomialHomogeneous

/-!
# Dehomogenization of homogeneous polynomials

Let `q` be a homogeneous polynomial over a domain, and let `i` be a variable. When `Xᵢ = 1` in `q` gives zero, then `q` is zero (`MvPolynomial.IsHomogeneous.eq_zero_of_aeval_update_one`). This is the general form of `MvPolynomial.IsHomogeneous.eq_zero_of_aeval_X_one` for two variables.

The proof works in the fraction field `K` of the polynomial ring. Put `Xⱼ / Xᵢ` for each variable `Xⱼ` in the polynomial `q (Xᵢ = 1)`. The result is `q (Xⱼ / Xᵢ) = Xᵢ ^ (-d) q`, where `d` is the degree of `q`.

This is a general fact that is not in Mathlib. It can go upstream.
-/

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] [IsDomain R] [DecidableEq σ]

/-- A homogeneous polynomial `q` over a domain with `q = 0` when `Xᵢ = 1` is zero. -/
theorem IsHomogeneous.eq_zero_of_aeval_update_one {q : MvPolynomial σ R} {d : ℕ}
    (hq : q.IsHomogeneous d) (i : σ)
    (h : MvPolynomial.aeval (Function.update (MvPolynomial.X : σ → MvPolynomial σ R) i 1) q = 0) : q = 0 := by
  let K := FractionRing (MvPolynomial σ R)
  let x : σ → K := fun j => algebraMap (MvPolynomial σ R) K (MvPolynomial.X j)
  have hc : x i ≠ 0 := by
    simp only [x, ne_eq, IsFractionRing.to_map_eq_zero_iff, MvPolynomial.X_ne_zero, not_false_eq_true]
  have h1 := congrArg (MvPolynomial.aeval (fun j => x j * (x i)⁻¹)) h
  rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at h1
  have h2 : (fun j => MvPolynomial.aeval (fun j => x j * (x i)⁻¹) (Function.update (MvPolynomial.X : σ → MvPolynomial σ R) i 1 j)) =
      fun j => x j * (x i)⁻¹ := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, map_one, mul_inv_cancel₀ hc]
    · rw [Function.update_of_ne hj, MvPolynomial.aeval_X]
  have hx : MvPolynomial.aeval x q = algebraMap (MvPolynomial σ R) K q := by
    have he : (MvPolynomial.aeval x : MvPolynomial σ R →ₐ[R] K) = IsScalarTower.toAlgHom R (MvPolynomial σ R) K :=
      algHom_ext fun j => by rw [MvPolynomial.aeval_X, IsScalarTower.coe_toAlgHom']
    rw [he, IsScalarTower.coe_toAlgHom']
  rw [h2, hq.aeval_mul_const, hx] at h1
  have h3 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (inv_ne_zero hc))
  exact (IsFractionRing.to_map_eq_zero_iff).mp h3

end MvPolynomial
