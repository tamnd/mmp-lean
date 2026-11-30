/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Homogeneous components and the total degree of multivariate polynomials

This file has three facts about multivariate polynomials over a commutative ring.

* A homogeneous polynomial of degree `n` scales by `c ^ n` when all the variables are multiplied by `c` (`MvPolynomial.IsHomogeneous.aeval_mul_const`).
* The homogeneous component of a nonzero polynomial in the degree `totalDegree` is not zero (`MvPolynomial.homogeneousComponent_totalDegree_ne_zero`).
* A homogeneous polynomial `q` in two variables with `q (x, 1) = 0` is zero (`MvPolynomial.IsHomogeneous.eq_zero_of_aeval_X_one`).

Also, two associated polynomials over a domain have the same total degree (`MvPolynomial.totalDegree_eq_of_associated`).

These are general facts that are not in Mathlib. They can go upstream.
-/

open Finset

namespace MvPolynomial

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- A homogeneous polynomial of degree `n` scales by `c ^ n` when all the variables are multiplied by `c`. -/
theorem IsHomogeneous.aeval_mul_const {φ : MvPolynomial σ R} {n : ℕ} (hφ : φ.IsHomogeneous n)
    (x : σ → S) (c : S) :
    MvPolynomial.aeval (fun i => x i * c) φ = c ^ n * MvPolynomial.aeval x φ := by
  conv_lhs => rw [φ.as_sum]
  conv_rhs => rw [φ.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : (m.sum fun _ e => e) = n := by
    have h := hφ (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply] at h
    simpa using h
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hdeg, Finsupp.sum]
  ring

/-- The homogeneous component of a nonzero polynomial in the degree `totalDegree` is not zero. -/
theorem homogeneousComponent_totalDegree_ne_zero {φ : MvPolynomial σ R} (hφ : φ ≠ 0) :
    homogeneousComponent φ.totalDegree φ ≠ 0 := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image φ.support (fun s => s.sum fun _ e => e)
    (support_nonempty.mpr hφ)
  have hdeg : (m.sum fun _ e => e) = φ.totalDegree :=
    le_antisymm (le_totalDegree hm) (Finset.sup_le fun s hs => hmax s hs)
  intro h
  have h1 : (homogeneousComponent φ.totalDegree φ).coeff m = 0 := by rw [h]; rfl
  have hdeg' : m.degree = φ.totalDegree := by rw [Finsupp.degree]; exact hdeg
  simp only [coeff_homogeneousComponent, hdeg', ↓reduceIte] at h1
  exact mem_support_iff.mp hm h1

/-- A homogeneous polynomial `q` in two variables with `q (x, 1) = 0` is zero. -/
theorem IsHomogeneous.eq_zero_of_aeval_X_one {q : MvPolynomial (Fin 2) R} {n : ℕ}
    (hq : q.IsHomogeneous n) (h : MvPolynomial.aeval ![(Polynomial.X : Polynomial R), 1] q = 0) : q = 0 := by
  rw [← Polynomial.homogenize_eq_of_isHomogeneous hq h, Polynomial.homogenize_zero]

/-- Two associated polynomials over a domain have the same total degree. -/
theorem totalDegree_eq_of_associated {R : Type*} [CommRing R] [IsDomain R]
    {p q : MvPolynomial σ R} (h : Associated p q) : p.totalDegree = q.totalDegree := by
  by_cases hp : p = 0
  · rw [hp, (associated_zero_iff_eq_zero q).mp (hp ▸ h).symm]
  have hq : q ≠ 0 := fun hq => hp ((associated_zero_iff_eq_zero p).mp (hq ▸ h))
  exact le_antisymm (totalDegree_le_of_dvd_of_isDomain h.dvd hq)
    (totalDegree_le_of_dvd_of_isDomain h.symm.dvd hp)

end MvPolynomial
