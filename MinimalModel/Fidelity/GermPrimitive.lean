/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Basic
import MinimalModel.ForMathlib.GermPrimitive

/-!
# Fidelity: the primitive element of a prime germ

Checks F2 of spec 06.3 for `MinimalModel/ForMathlib/GermPrimitive.lean` on the cusp
`w ^ 2 = z ^ 3` in `ℂ{z, w}`, with `z = X (inl 0)` and `w = X (inr 0)`. This is the algebra
behind the local parametrization of a prime germ, which the global map from Cartier divisors to
Weil divisors needs. It does not state S59 `KahlerThreefoldMMP`.

* The ideal of a Weierstrass polynomial `P(z, w)` in `w` of positive degree is in normal position
  for the projection to `z` (`isNoetherNormalization_span_evalInl`), and it is prime when `P` is
  (`isPrime_span_evalInl`).
* F2: the cusp ideal `(w ^ 2 - z ^ 3)` is prime and in normal position with `d = 1`
  (`isPrime_cuspIdeal`, `isNoetherNormalization_cuspIdeal`). The minimal polynomial of `w` given
  by A3 is `X ^ 2 - z ^ 3`, of degree two, and its discriminant is `4 * z ^ 3`, a nonzero multiple
  of `z ^ 3` (`cusp_minpoly`). So the two sheets `w = ± z ^ (3 / 2)` meet only over `z = 0`.
-/

open ConvergentPowerSeries Polynomial

noncomputable section

namespace MinimalModel

variable {d : ℕ}

/-! ## Polynomials in one more variable -/

/-- The variables `Option (Fin d)` as `Fin d ⊕ Fin 1`: the new variable `none` is `inr 0`. -/
def optionSumEquiv (d : ℕ) : Option (Fin d) ≃ Fin d ⊕ Fin 1 where
  toFun o := o.elim (Sum.inr 0) Sum.inl
  invFun z := z.elim some fun _ => none
  left_inv o := by cases o <;> rfl
  right_inv z := by
    rcases z with k | k
    · rfl
    · rw [Fin.fin_one_eq_zero k]
      rfl

theorem linearForm_single_inr :
    linearForm (𝕜 := ℂ) (Sum.elim (0 : Fin d → ℂ) (Pi.single 0 1)) = X (Sum.inr (0 : Fin 1)) := by
  rw [← linearForm_single]
  congr 1
  ext k
  cases k <;> simp [Pi.single_apply]

theorem renameMatrix_optionSumEquiv :
    renameMatrix (𝕜 := ℂ) (optionSumEquiv d) = optionMatrix (Pi.single 0 1) := by
  ext o j
  rcases o with _ | k <;> rcases j with j | j <;>
    simp [renameMatrix, optionMatrix, optionSumEquiv, Pi.single_apply, Fin.fin_one_eq_zero]

/-- A polynomial evaluated at `w = X (inr 0)` is the renaming of its value at `X none`. -/
theorem evalInl_X_inr (P : (ConvergentPowerSeries (Fin d) ℂ)[X]) :
    evalInl (X (Sum.inr (0 : Fin 1))) P = rename (optionSumEquiv d) (evalOption P) := by
  rw [← linSubst_renameMatrix, renameMatrix_optionSumEquiv, linSubst_optionMatrix_evalOption,
    linearForm_single_inr]

theorem bijective_rename_optionSumEquiv :
    Function.Bijective (rename (𝕜 := ℂ) (optionSumEquiv d)) :=
  (renameEquiv (𝕜 := ℂ) (optionSumEquiv d)).bijective

theorem renameMatrix_some_mul :
    renameMatrix (𝕜 := ℂ) (Option.some : Fin d → Option (Fin d)) *
        renameMatrix (optionSumEquiv d) = renameMatrix Sum.inl := by
  ext k j
  rcases j with j | j <;> simp [renameMatrix, Matrix.mul_apply, Pi.single_apply, optionSumEquiv]

variable {P : (ConvergentPowerSeries (Fin d) ℂ)[X]}
  (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal (ConvergentPowerSeries (Fin d) ℂ)))
include hP

/-- The ideal of a Weierstrass polynomial `P` in `w` of positive degree is in normal position:
the series in `z` inject into the quotient, which is finite over them by Weierstrass division. -/
theorem isNoetherNormalization_span_evalInl (hdeg : 0 < P.natDegree) :
    IsNoetherNormalization (Ideal.span {evalInl (X (Sum.inr (0 : Fin 1))) P})
      (renameMatrix (Sum.inl : Fin d → Fin d ⊕ Fin 1)) := by
  set g := evalOption P
  have hbij := bijective_rename_optionSumEquiv (d := d)
  have hcomap : (Ideal.span {evalInl (X (Sum.inr (0 : Fin 1))) P}).comap
      (linSubst (renameMatrix (optionSumEquiv d))) = Ideal.span {g} := by
    rw [linSubst_renameMatrix, evalInl_X_inr, ← Set.image_singleton, ← Ideal.map_span,
      Ideal.comap_map_of_bijective _ hbij]
  rw [← renameMatrix_some_mul]
  refine IsNoetherNormalization.comp (AlgHom.Finite.of_surjective _
    ((Ideal.Quotient.mkₐ_surjective ℂ _).comp (by rw [linSubst_renameMatrix]; exact hbij.2))) ?_
  rw [hcomap, IsNoetherNormalization, linSubst_renameMatrix]
  refine ⟨(injective_iff_map_eq_zero _).2 fun f hf => ?_,
    finite_of_isRegularOfOrder _ (Ideal.mem_span_singleton_self g) (isRegularOfOrder_evalOption hP)⟩
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at hf
  have hC : rename Option.some f = evalOption (C f) := (eval₂_C _ _).symm
  rw [hC] at hf
  obtain ⟨q, hq⟩ := dvd_of_evalOption_dvd hP hf
  refine C_eq_zero.mp (by_contra fun h0 => ?_)
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact h0 hq
  have h := congrArg natDegree hq
  rw [natDegree_C, hP.monic.natDegree_mul' hq0] at h
  omega

/-- Weierstrass division: a prime Weierstrass polynomial stays prime as a series. -/
theorem prime_evalOption (hPp : Prime P) : Prime (evalOption P) := by
  have hreg := isRegularOfOrder_evalOption hP
  refine ⟨fun h => hreg.2 ?_, fun h => hPp.not_isUnit ?_, fun g h hgh => ?_⟩
  · rw [h, ZeroMemClass.coe_zero, map_zero]
  · exact isUnit_of_dvd_one (dvd_of_evalOption_dvd hP (by rw [map_one]; exact h.dvd))
  · obtain ⟨⟨q, r⟩, ⟨hrd, hg⟩, -⟩ := existsUnique_div hreg g
    obtain ⟨⟨q', r'⟩, ⟨hrd', hh⟩, -⟩ := existsUnique_div hreg h
    dsimp only at hrd hg hrd' hh
    obtain ⟨G, rfl⟩ := exists_evalOption_eq _ r hrd
    obtain ⟨H, rfl⟩ := exists_evalOption_eq _ r' hrd'
    have hGH : evalOption P ∣ evalOption (G * H) := by
      have : evalOption (G * H) = g * h - evalOption P *
          (q * q' * evalOption P + q * evalOption H + q' * evalOption G) := by
        rw [map_mul, hg, hh]
        ring
      rw [this]
      exact dvd_sub hgh (dvd_mul_right _ _)
    rcases hPp.2.2 G H (dvd_of_evalOption_dvd hP hGH) with hG | hH
    · left
      rw [hg]
      exact dvd_add (dvd_mul_left _ _) (map_dvd evalOption hG)
    · right
      rw [hh]
      exact dvd_add (dvd_mul_left _ _) (map_dvd evalOption hH)

/-- The ideal of a prime Weierstrass polynomial in `w` is prime. -/
theorem isPrime_span_evalInl (hPp : Prime P) :
    (Ideal.span {evalInl (X (Sum.inr (0 : Fin 1))) P}).IsPrime := by
  have h : Prime (evalInl (X (Sum.inr (0 : Fin 1))) P) := by
    rw [evalInl_X_inr]
    exact (MulEquiv.prime_iff (renameEquiv (𝕜 := ℂ) (optionSumEquiv d)).toMulEquiv).mpr
      (prime_evalOption hP hPp)
  exact (Ideal.span_singleton_prime h.ne_zero).mpr h

omit hP

/-! ## The cusp -/

/-- The cusp `w ^ 2 - z ^ 3` as a polynomial in `w` over `ℂ{z}`. -/
def cuspPoly : (ConvergentPowerSeries (Fin 1) ℂ)[X] := Polynomial.X ^ 2 - C (X 0 ^ 3)

/-- The ideal of the cusp `w ^ 2 = z ^ 3` in `ℂ{z, w}`. -/
def cuspIdeal : Ideal (ConvergentPowerSeries (Fin 1 ⊕ Fin 1) ℂ) :=
  Ideal.span {evalInl (X (Sum.inr (0 : Fin 1))) cuspPoly}

theorem evalInl_cuspPoly :
    evalInl (X (Sum.inr (0 : Fin 1))) cuspPoly =
      X (Sum.inr 0) ^ 2 - X (Sum.inl (0 : Fin 1)) ^ 3 := by
  have h : rename (𝕜 := ℂ) (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1) (X 0) = X (Sum.inl 0) := by
    rw [← linSubst_renameMatrix, linSubst_X, renameMatrix, linearForm_single]
  rw [cuspPoly, evalInl, coe_eval₂RingHom, eval₂_sub, eval₂_X_pow, eval₂_C, map_pow]
  change _ - rename Sum.inl (X 0) ^ 3 = _
  rw [h]

theorem coeff_cuspPoly (n : ℕ) :
    cuspPoly.coeff n = if n = 2 then 1 else if n = 0 then -X 0 ^ 3 else 0 := by
  rw [cuspPoly, coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> simp_all

theorem monic_cuspPoly : cuspPoly.Monic := monic_X_pow_sub_C _ two_ne_zero

theorem natDegree_cuspPoly : cuspPoly.natDegree = 2 := natDegree_X_pow_sub_C

theorem isDistinguishedAt_cuspPoly :
    cuspPoly.IsDistinguishedAt (IsLocalRing.maximalIdeal _) := by
  refine ⟨⟨fun {n} hn => ?_⟩, monic_cuspPoly⟩
  rw [natDegree_cuspPoly] at hn
  rw [mem_maximalIdeal_iff]
  interval_cases n <;> simp [coeff_cuspPoly, ConvergentPowerSeries.coe_X]

theorem prime_X_zero : Prime (X 0 : ConvergentPowerSeries (Fin 1) ℂ) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (irreducible_of_coeff_single_ne_zero (i := 0) (by simp [ConvergentPowerSeries.coe_X])
      (by simp [ConvergentPowerSeries.coe_X]))

/-- `z ^ 3` is not a square in `ℂ{z}`: if `r ^ 2 = z ^ 3` then `r = z * s` with `s ^ 2 = z`, but
`z` is irreducible. -/
theorem sq_ne_X_zero_pow_three (r : ConvergentPowerSeries (Fin 1) ℂ) : r ^ 2 ≠ X 0 ^ 3 := by
  intro h
  have hz := prime_X_zero
  obtain ⟨s, rfl⟩ : X 0 ∣ r := hz.dvd_of_dvd_pow (n := 2) ⟨X 0 ^ 2, by rw [h]; ring⟩
  have h2 : s * s = X 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hz.ne_zero)
    linear_combination h
  rcases hz.irreducible.isUnit_or_isUnit h2.symm with hs | hs <;>
    exact hz.not_isUnit (h2 ▸ hs.mul hs)

theorem irreducible_cuspPoly : Irreducible cuspPoly := by
  rw [Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three monic_cuspPoly
    natDegree_cuspPoly.ge (by rw [natDegree_cuspPoly]; norm_num)]
  refine Multiset.eq_zero_iff_forall_notMem.mpr fun r hr => ?_
  rw [mem_roots monic_cuspPoly.ne_zero, IsRoot, cuspPoly, eval_sub, eval_pow, eval_X, eval_C,
    sub_eq_zero] at hr
  exact sq_ne_X_zero_pow_three r hr

/-- F2: the cusp ideal is prime. -/
instance isPrime_cuspIdeal : cuspIdeal.IsPrime :=
  isPrime_span_evalInl isDistinguishedAt_cuspPoly
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp irreducible_cuspPoly)

/-- F2: the cusp is in normal position for the projection to `z`, with `d = 1`. -/
theorem isNoetherNormalization_cuspIdeal :
    IsNoetherNormalization cuspIdeal (renameMatrix (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1)) :=
  isNoetherNormalization_span_evalInl isDistinguishedAt_cuspPoly
    (by rw [natDegree_cuspPoly]; norm_num)

theorem discr_cuspPoly : cuspPoly.discr = 4 * X 0 ^ 3 := by
  rw [discr_of_degree_eq_two (by
    rw [degree_eq_natDegree monic_cuspPoly.ne_zero, natDegree_cuspPoly]; rfl)]
  simp only [coeff_cuspPoly]
  norm_num
  ring

theorem discr_cuspPoly_ne_zero : cuspPoly.discr ≠ 0 := by
  have : CharZero (ConvergentPowerSeries (Fin 1) ℂ) :=
    charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  rw [discr_cuspPoly]
  have h4 : (4 : ConvergentPowerSeries (Fin 1) ℂ) ≠ 0 := by
    exact_mod_cast (show (4 : ℕ) ≠ 0 by norm_num)
  exact mul_ne_zero h4 (pow_ne_zero 3 prime_X_zero.ne_zero)

/-- F2: the minimal polynomial of `w` modulo the cusp, given by A3, is `X ^ 2 - z ^ 3`. It has
degree two, the two sheets `w = ± z ^ (3 / 2)`, and its discriminant `4 * z ^ 3` is a nonzero
multiple of `z ^ 3`, so the sheets meet only over `z = 0`. -/
theorem cusp_minpoly :
    ∃ Q : (ConvergentPowerSeries (Fin 1) ℂ)[X],
      Q.IsDistinguishedAt (IsLocalRing.maximalIdeal _) ∧ Irreducible Q ∧
      (∀ G, evalInl (X (Sum.inr (0 : Fin 1))) G ∈ cuspIdeal ↔ Q ∣ G) ∧
      Q = cuspPoly ∧ Q.natDegree = 2 ∧ Q.discr = 4 * X 0 ^ 3 ∧ Q.discr ≠ 0 := by
  obtain ⟨Q, hQ, hirr, key⟩ :=
    exists_isDistinguishedAt_dvd_iff isNoetherNormalization_cuspIdeal (Pi.single 0 1)
  rw [linearForm_single_inr] at key
  have hQP : Q = cuspPoly := eq_of_monic_of_associated hQ.monic monic_cuspPoly
    (hirr.associated_of_dvd irreducible_cuspPoly ((key _).mp (Ideal.mem_span_singleton_self _)))
  subst hQP
  exact ⟨_, hQ, hirr, key, rfl, natDegree_cuspPoly, discr_cuspPoly, discr_cuspPoly_ne_zero⟩

end MinimalModel
