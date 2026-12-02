/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Perfect
import MinimalModel.ForMathlib.GermPrimitive

/-!
# Squarefree Weierstrass polynomials and the discriminant

Write `O'` for the convergent power series in the variables `τ` and `O` for those in the variables
`Option τ`, with `w = X none` the last variable. This file gives the algebra of step P7d of the plan
`docs/fidelity/S59-instance.md`: a squarefree series that is regular in `w` has a squarefree
Weierstrass polynomial `P`, and `P` and its derivative in `w` generate a nonzero series `δ` of `O'`.
This is the algebraic part of the proof that reducedness of a hypersurface is an open condition:
where `δ` does not vanish, the germs of `P` stay squarefree.

* **Gauss's lemma** (`Polynomial.Monic.squarefree_map_fraction`): a squarefree monic polynomial over
  an integrally closed domain stays squarefree over the fraction field. A factor over the fraction
  field of a monic polynomial is a constant times a monic polynomial over the ring.
* **The discriminant** (`Polynomial.discr_ne_zero_of_squarefree`,
  `Polynomial.exists_mul_add_derivative_mul_eq_C_of_squarefree`): in characteristic zero, a
  squarefree monic polynomial of positive degree over an integrally closed domain has a nonzero
  discriminant, and the Sylvester relation `P * A + P' * B = δ` holds with `δ ≠ 0`.
* **A squarefree Weierstrass polynomial**
  (`ConvergentPowerSeries.exists_squarefree_isDistinguishedAt_evalOption`,
  `ConvergentPowerSeries.exists_squarefree_weierstrass_discr`): a squarefree series `f` regular in
  `w` is `u * evalOption P` with `u` a unit and `P` a squarefree Weierstrass polynomial, and over a
  field of characteristic zero `P * A + P' * B = δ` for a nonzero `δ` in `O'`.
* **No factor in the base** (`ConvergentPowerSeries.eq_zero_of_dvd_rename_some`): a nonunit `g` that
  divides a series regular in `w` divides no nonzero series of `O'`. By Weierstrass preparation `g`
  is a unit times a Weierstrass polynomial of positive degree, and Weierstrass division by it is
  unique.
* **Squarefree persists** (`ConvergentPowerSeries.dvd_evalOption_derivative_of_mul_dvd`,
  `ConvergentPowerSeries.isUnit_of_mul_dvd_evalOption`): if `g * g` divides a polynomial `P` in `w`
  regular in `w`, then `g` divides `P'`. So if `P` is a Weierstrass polynomial, `g` divides `δ`,
  and so `g` is a unit.

The transfer of the relation `P * A + P' * B = δ` to the points near the origin is in
`MinimalModel/ForMathlib/SquarefreeNearby.lean`.
-/

open Polynomial

noncomputable section

namespace Polynomial

section Gauss

variable {R : Type*} [CommRing R] [IsIntegrallyClosed R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Gauss's lemma** for squarefree monic polynomials: a squarefree monic polynomial over an
integrally closed domain is squarefree over the fraction field. If `q * q` divides `P` over the
fraction field, then `q` is a constant times a monic polynomial `g` over the ring, and `g * g`
divides `P` over the ring. -/
theorem Monic.squarefree_map_fraction {P : R[X]} (hP : P.Monic) (hsq : Squarefree P) :
    Squarefree (P.map (algebraMap R K)) := by
  rintro q ⟨r, hr⟩
  have hq : q ∣ P.map (algebraMap R K) := ⟨q * r, by rw [hr, mul_assoc]⟩
  have hq0 : q ≠ 0 := ne_zero_of_dvd_ne_zero (hP.map _).ne_zero hq
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (K := K) hP hq
  set c := q.leadingCoeff with hcq
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  have hgm : g.Monic := by
    refine monic_of_injective (IsFractionRing.injective R K) ?_
    have : g.map (algebraMap R K) = q * C c⁻¹ := by
      rw [← hg, mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, mul_one]
    rw [this]
    exact monic_mul_leadingCoeff_inv hq0
  have hgg : g * g ∣ P := by
    refine hP.dvd_of_fraction_map_dvd_fraction_map (K := K) (hgm.mul hgm)
      ⟨C (c * c) * r, ?_⟩
    rw [hr, ← hg, Polynomial.map_mul, C_mul]
    ring
  rw [← hg]
  exact ((hsq g hgg).map (mapRingHom (algebraMap R K))).mul (isUnit_C.mpr hc.isUnit)

end Gauss

section Discriminant

variable {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CharZero R]

/-- In characteristic zero, a squarefree monic polynomial of positive degree over an integrally
closed domain has nonzero discriminant: it is squarefree over the fraction field (Gauss), so
separable, so it is coprime to its derivative there and the resultant with the derivative is
nonzero. -/
theorem discr_ne_zero_of_squarefree {Q : R[X]} (hQ : Q.Monic) (hdeg : 0 < Q.degree)
    (hsq : Squarefree Q) : Q.discr ≠ 0 := by
  let K := FractionRing R
  have hsep : (Q.map (algebraMap R K)).Separable :=
    PerfectField.separable_iff_squarefree.mpr (hQ.squarefree_map_fraction K hsq)
  intro h0
  have hres := resultant_deriv hdeg
  rw [h0, mul_zero] at hres
  have hmap := congrArg (algebraMap R K) hres
  rw [map_zero, ← resultant_map_map, ← derivative_map] at hmap
  have hn : (Q.map (algebraMap R K)).natDegree = Q.natDegree := hQ.natDegree_map _
  have hn' : (Q.map (algebraMap R K)).derivative.natDegree = Q.natDegree - 1 := by
    rw [natDegree_derivative, hn]
  rw [← hn', ← hn] at hmap
  exact (resultant_eq_zero_iff.mp hmap).2 hsep

/-- **The Sylvester relation** for a squarefree monic polynomial `Q` in characteristic zero: there
are `a`, `b` and a nonzero constant `δ` with `Q * a + Q' * b = δ`. For `Q` of positive degree, `δ`
is the discriminant; for `Q = 1`, it is `1`. -/
theorem exists_mul_add_derivative_mul_eq_C_of_squarefree {Q : R[X]} (hQ : Q.Monic)
    (hsq : Squarefree Q) : ∃ (a b : R[X]) (δ : R), δ ≠ 0 ∧ Q * a + derivative Q * b = C δ := by
  rcases Nat.eq_zero_or_pos Q.natDegree with h0 | hpos
  · refine ⟨1, 0, 1, one_ne_zero, ?_⟩
    rw [eq_one_of_monic_natDegree_zero hQ h0, derivative_one, mul_one, mul_zero, add_zero, C_1]
  · have hdeg : 0 < Q.degree := natDegree_pos_iff_degree_pos.mp hpos
    obtain ⟨a, b, h⟩ := exists_mul_add_derivative_mul_eq_C hQ hdeg dvd_rfl
    exact ⟨a, b, Q.discr, discr_ne_zero_of_squarefree hQ hdeg hsq, h⟩

end Discriminant

end Polynomial

namespace MvPowerSeries

variable {σ 𝕜 : Type*} [Fintype σ] [NormedField 𝕜]

/-- A divisor of a series regular in `X i` is regular in `X i`: if all the coefficients of
`X i ^ k` in `g` vanish, then so do those of each multiple of `g`. -/
theorem exists_isRegularOfOrder_of_dvd {i : σ} {d : ℕ} {f g : MvPowerSeries σ 𝕜}
    (hf : IsRegularOfOrder i d f) (hgf : g ∣ f) : ∃ e, IsRegularOfOrder i e g := by
  classical
  have hex : ∃ k, coeff (Finsupp.single i k) g ≠ 0 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    obtain ⟨q, rfl⟩ := hgf
    have hv := (vanishesBelow_one_iff.mpr h).mul (vanishesBelow_zero_left i q)
    exact hf.2 (hv _ (by simp))
  exact ⟨Nat.find hex, fun k hk => not_not.mp (Nat.find_min hex hk), Nat.find_spec hex⟩

end MvPowerSeries

namespace ConvergentPowerSeries

open MvPowerSeries (IsRegularOfOrder exists_isRegularOfOrder_of_dvd)

variable {τ 𝕜 : Type*} [Fintype τ] [NormedField 𝕜]

/-- A constant polynomial goes to the series of `O'` seen in `O`. -/
theorem evalOption_C (h : ConvergentPowerSeries τ 𝕜) :
    evalOption (C h) = rename Option.some h :=
  eval₂_C _ _

/-- **A squarefree Weierstrass polynomial.** A squarefree series `f` regular of order `d` in `w`
is `u * evalOption P` with `u` a unit and `P` a Weierstrass polynomial of degree `d` that is
squarefree as a polynomial over `O'`. A square factor `a * a` of `P` gives the square factor
`evalOption a * evalOption a` of `f`, so `evalOption a` is a unit, and then so is `a`, since
modulo the maximal ideal `P` is a power of `X`. -/
theorem exists_squarefree_isDistinguishedAt_evalOption {f : ConvergentPowerSeries (Option τ) 𝕜}
    (hf : Squarefree f) {d : ℕ} (hreg : IsRegularOfOrder none d (f : MvPowerSeries (Option τ) 𝕜)) :
    ∃ u : ConvergentPowerSeries (Option τ) 𝕜, ∃ P : (ConvergentPowerSeries τ 𝕜)[X],
      IsUnit u ∧ P.IsDistinguishedAt (IsLocalRing.maximalIdeal (ConvergentPowerSeries τ 𝕜)) ∧
      P.natDegree = d ∧ Squarefree P ∧ f = u * evalOption P := by
  obtain ⟨u, P, hu, hP, hd, rfl⟩ := exists_isDistinguishedAt_evalOption hreg
  refine ⟨u, P, hu, hP, hd, fun a ⟨b, hab⟩ => ?_, rfl⟩
  refine isUnit_of_dvd_of_isUnit_evalOption hP ⟨a * b, by rw [hab, mul_assoc]⟩ (hf _ ?_)
  exact ⟨u * evalOption b, by rw [hab, map_mul, map_mul]; ring⟩

/-- **A squarefree Weierstrass polynomial and its discriminant.** Over a field of characteristic
zero, a squarefree series `f` regular of order `d` in `w` is `u * evalOption P` with `u` a unit and
`P` a squarefree Weierstrass polynomial of degree `d`, and there are `A`, `B` and a nonzero series
`δ` in `O'` with `P * A + P' * B = δ`. The series `O'` are a UFD, so integrally closed, and `P` is
squarefree over their fraction field by Gauss's lemma, so coprime to its derivative there. -/
theorem exists_squarefree_weierstrass_discr [CharZero 𝕜]
    {f : ConvergentPowerSeries (Option τ) 𝕜} (hf : Squarefree f) {d : ℕ}
    (hreg : IsRegularOfOrder none d (f : MvPowerSeries (Option τ) 𝕜)) :
    ∃ u : ConvergentPowerSeries (Option τ) 𝕜, ∃ P A B : (ConvergentPowerSeries τ 𝕜)[X],
      ∃ δ : ConvergentPowerSeries τ 𝕜,
      IsUnit u ∧ P.IsDistinguishedAt (IsLocalRing.maximalIdeal (ConvergentPowerSeries τ 𝕜)) ∧
      P.natDegree = d ∧ Squarefree P ∧ f = u * evalOption P ∧ δ ≠ 0 ∧
      P * A + derivative P * B = C δ := by
  have : Infinite 𝕜 := Infinite.of_injective ((↑) : ℕ → 𝕜) Nat.cast_injective
  have : CharZero (ConvergentPowerSeries τ 𝕜) :=
    charZero_of_injective_algebraMap (algebraMap 𝕜 _).injective
  obtain ⟨u, P, hu, hP, hd, hsq, rfl⟩ := exists_squarefree_isDistinguishedAt_evalOption hf hreg
  obtain ⟨A, B, δ, hδ, h⟩ := exists_mul_add_derivative_mul_eq_C_of_squarefree hP.monic hsq
  exact ⟨u, P, A, B, δ, hu, hP, hd, hsq, rfl, hδ, h⟩

/-- **No factor in the base.** A nonunit `g` that divides a series `f` regular in `w` divides no
nonzero series `h` of `O'`. The series `g` is regular in `w` too, so by Weierstrass preparation it
is a unit times `evalOption G` with `G` a Weierstrass polynomial. Division by `G` is unique, so `G`
divides the constant `h` as a polynomial, and since `G` is monic and `g` is not a unit, `G` has
positive degree, so `h = 0`. -/
theorem eq_zero_of_dvd_rename_some {g f : ConvergentPowerSeries (Option τ) 𝕜} (hg : ¬IsUnit g)
    (hgf : g ∣ f) {d : ℕ} (hf : IsRegularOfOrder none d (f : MvPowerSeries (Option τ) 𝕜))
    {h : ConvergentPowerSeries τ 𝕜} (hgh : g ∣ rename Option.some h) : h = 0 := by
  obtain ⟨e, he⟩ := exists_isRegularOfOrder_of_dvd hf
    (map_dvd (MvPowerSeries.convergentSubalgebra (Option τ) 𝕜).val hgf)
  obtain ⟨u, G, hu, hG, -, rfl⟩ := exists_isDistinguishedAt_evalOption he
  by_contra h0
  have hGh : G ∣ C h := by
    refine dvd_of_evalOption_dvd hG ?_
    rw [evalOption_C]
    exact hu.mul_left_dvd.mp hgh
  have hdeg := natDegree_le_of_dvd hGh (C_ne_zero.mpr h0)
  rw [natDegree_C, Nat.le_zero] at hdeg
  apply hg
  rw [eq_one_of_monic_natDegree_zero hG.monic hdeg, map_one, mul_one]
  exact hu

/-- If `g * g` divides the series of a polynomial `P` in `w` that is regular in `w`, for instance
a Weierstrass polynomial, then `g` divides the derivative `P'` in `w`. The series `g` is a unit
times `evalOption G` for a Weierstrass polynomial `G`, and `G * G` divides `P` as a polynomial, so
`G` divides `P' = 2 G G' H + G * G * H'`. -/
theorem dvd_evalOption_derivative_of_mul_dvd {P : (ConvergentPowerSeries τ 𝕜)[X]} {d : ℕ}
    (hP : IsRegularOfOrder none d (evalOption P : MvPowerSeries (Option τ) 𝕜))
    {g : ConvergentPowerSeries (Option τ) 𝕜} (hg : g * g ∣ evalOption P) :
    g ∣ evalOption (derivative P) := by
  obtain ⟨e, he⟩ := exists_isRegularOfOrder_of_dvd hP
    (map_dvd (MvPowerSeries.convergentSubalgebra (Option τ) 𝕜).val (dvd_of_mul_right_dvd hg))
  obtain ⟨u, G, hu, hG, -, rfl⟩ := exists_isDistinguishedAt_evalOption he
  have hGG : G * G ∣ P := by
    refine dvd_of_evalOption_dvd (hG.mul hG) ?_
    rw [map_mul]
    refine (hu.mul hu).mul_left_dvd.mp ?_
    convert hg using 1
    ring
  obtain ⟨H, rfl⟩ := hGG
  refine hu.mul_left_dvd.mpr (map_dvd evalOption
    ⟨derivative G * H + derivative G * H + G * derivative H, ?_⟩)
  rw [derivative_mul, derivative_mul]
  ring

/-- **Squarefree persists.** If `P * A + P' * B = δ` with `δ ≠ 0` in `O'`, then each `g` with
`g * g` dividing the Weierstrass polynomial `P` is a unit: `g` divides `P` and `P'`, so it divides
the series `δ` of `O'`, and a nonunit divisor of a series regular in `w` divides no nonzero series
of `O'`. -/
theorem isUnit_of_mul_dvd_evalOption {P A B : (ConvergentPowerSeries τ 𝕜)[X]}
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal (ConvergentPowerSeries τ 𝕜)))
    {δ : ConvergentPowerSeries τ 𝕜} (hδ : δ ≠ 0) (hAB : P * A + derivative P * B = C δ)
    {g : ConvergentPowerSeries (Option τ) 𝕜} (hg : g * g ∣ evalOption P) : IsUnit g := by
  by_contra hu
  refine hδ (eq_zero_of_dvd_rename_some hu (dvd_of_mul_right_dvd hg)
    (isRegularOfOrder_evalOption hP) ?_)
  rw [← evalOption_C, ← hAB, map_add, map_mul, map_mul]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_of_mul_right_dvd hg) _)
    (dvd_mul_of_dvd_left
      (dvd_evalOption_derivative_of_mul_dvd (isRegularOfOrder_evalOption hP) hg) _)

/-- A Weierstrass polynomial `P` with `P * A + P' * B = δ` for a nonzero `δ` in `O'` is squarefree
as a series. -/
theorem squarefree_evalOption {P A B : (ConvergentPowerSeries τ 𝕜)[X]}
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal (ConvergentPowerSeries τ 𝕜)))
    {δ : ConvergentPowerSeries τ 𝕜} (hδ : δ ≠ 0) (hAB : P * A + derivative P * B = C δ) :
    Squarefree (evalOption P) :=
  fun _ hg => isUnit_of_mul_dvd_evalOption hP hδ hAB hg

end ConvergentPowerSeries
