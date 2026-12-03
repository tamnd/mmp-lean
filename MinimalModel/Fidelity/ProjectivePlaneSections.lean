/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectivePlaneDivisors
import MinimalModel.Surface.Sections
import MinimalModel.ForMathlib.MvPolynomialDegreeCount

/-!
# The sections of the divisors of the projective plane

This file is step B3a of milestone S5. It computes the space of sections `sections D` and its dimension `h0 D` for each divisor `D` of the projective plane `ℙ²` over a field `k`. Let `L` be the line `X₀ = 0`.

* A rational function on the affine plane with no pole is a polynomial (`MinimalModel.exists_algebraMap_plane_eq_of_ordAt_nonneg`). The proof writes the function as a reduced quotient `a / b`. A prime factor of `b` gives a pole.
* Let `d ≥ 0`. The sections of `d L` are the functions `planeFun f`, where `f` is a polynomial of total degree at most `d` on the chart `0` (`MinimalModel.mem_sections_planeLine_iff` and `MinimalModel.sections_planeLine_eq_map`). A section has no pole off `L`, so it is a polynomial `f` on the chart `0`. Its order along `L` is `-deg f`, so `deg f ≤ d`.
* Let `d < 0`. Then `d L` has no nonzero section (`MinimalModel.sections_planeLine_eq_bot`).
* So `h⁰(d L) = C(d + 2, 2)` (`MinimalModel.h0_planeLine`), and for each divisor `D` of degree `e`, `h⁰(D) = C(e + 2, 2)` when `e ≥ 0` and `h⁰(D) = 0` when `e < 0` (`MinimalModel.h0_projectivePlane`). The space of sections of each divisor is finite dimensional (`MinimalModel.finiteDimensional_sections_projectivePlane`).

This is Hartshorne, Algebraic Geometry, Proposition II.5.13 and Example II.7.1.1, for `n = 2`. The proof follows the proof for `ℙⁿ⁺¹` in `MinimalModel/Fidelity/ProjectiveSpaceSections.lean`. The count of the monomials is in `MinimalModel/ForMathlib/MvPolynomialDegreeCount.lean`.
-/

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## Functions with no pole on the affine plane -/

section NoPole

/-- A polynomial is regular at each point of the affine plane. -/
theorem algebraMap_plane_mem_stalkSubring (Q : (affinePlane k).toScheme) (a : PlaneRing k) :
    algebraMap (PlaneRing k) (FF (affinePlane k)) a ∈ stalkSubring Q :=
  ⟨algebraMap (PlaneRing k) ((affinePlane k).toScheme.presheaf.stalk Q) a,
    (IsScalarTower.algebraMap_apply (PlaneRing k)
      ((affinePlane k).toScheme.presheaf.stalk Q) (FF (affinePlane k)) a).symm⟩

/-- The order of a nonzero polynomial along a prime divisor of the affine plane is not negative. -/
theorem ordAt_algebraMap_plane_nonneg (Q : PrimeDivisor (affinePlane k)) {a : PlaneRing k}
    (ha : a ≠ 0) : 0 ≤ ordAt (algebraMap (PlaneRing k) (FF (affinePlane k)) a) Q :=
  (mem_stalkSubring_iff Q (algebraMap_plane_ne_zero ha)).mp
    (algebraMap_plane_mem_stalkSubring Q.1 a)

/-- A nonzero rational function on the affine plane with no pole is a polynomial. Write the function as a quotient `a / b` with `a` and `b` coprime. If `b` is not a unit, then a prime factor `q` of `b` gives the prime divisor `(q)`, and the function has a pole along it. -/
theorem exists_algebraMap_plane_eq_of_ordAt_nonneg {F : FF (affinePlane k)} (hF : F ≠ 0)
    (h : ∀ Q : PrimeDivisor (affinePlane k), 0 ≤ ordAt F Q) :
    ∃ f : PlaneRing k, algebraMap (PlaneRing k) (FF (affinePlane k)) f = F := by
  let a := IsFractionRing.num (PlaneRing k) F
  let b := IsFractionRing.den (PlaneRing k) F
  have hb0 : (b : PlaneRing k) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hfab : F = algebraMap _ (FF (affinePlane k)) a / algebraMap _ _ (b : PlaneRing k) :=
    (IsFractionRing.mk'_num_den' (PlaneRing k) F).symm
  have ha0 : a ≠ 0 := by
    intro ha
    apply hF
    rw [hfab, ha, map_zero, zero_div]
  by_cases hb : IsUnit (b : PlaneRing k)
  · refine ⟨a * ↑hb.unit⁻¹, ?_⟩
    rw [hfab, eq_div_iff (algebraMap_plane_ne_zero hb0), ← map_mul, mul_assoc,
      IsUnit.val_inv_mul, mul_one]
  · exfalso
    obtain ⟨q, hqi, hqb⟩ := WfDvdMonoid.exists_irreducible_factor hb hb0
    have hq : Prime q := hqi.prime
    let Q := primeDivisorOf hq
    have hspan : Ideal.span {q} = (toPlanePrime Q.1).asIdeal := rfl
    have hqa : a ∉ (toPlanePrime Q.1).asIdeal := by
      rw [← hspan, Ideal.mem_span_singleton]
      intro hqa
      exact hq.not_isUnit (IsFractionRing.num_den_reduced (PlaneRing k) F hqa hqb)
    obtain ⟨c, hc⟩ := hqb
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hc
      exact hb0 hc
    have hord := h Q
    rw [hfab, div_eq_mul_inv, ordAt_mul (algebraMap_plane_ne_zero ha0)
      (inv_ne_zero (algebraMap_plane_ne_zero hb0)), ← zpow_neg_one,
      ordAt_zpow (algebraMap_plane_ne_zero hb0), ordAt_algebraMap_plane_of_notMem hqa, hc,
      map_mul, ordAt_mul (algebraMap_plane_ne_zero hq.ne_zero) (algebraMap_plane_ne_zero hc0),
      ordAt_algebraMap_plane_of_span_eq hspan] at hord
    have := ordAt_algebraMap_plane_nonneg Q hc0
    omega

/-- A nonzero rational function on `ℙ²` with no pole off the line `X₀ = 0` is `planeFun f` for a polynomial `f` on the chart `0`. -/
theorem exists_planeFun_eq_of_ordAt_nonneg {φ : FF (projectivePlane k)} (hφ : φ ≠ 0)
    (h : ∀ Q : PrimeDivisor (affinePlane k), 0 ≤ ordAt φ (planeChartDivisor 0 Q)) :
    ∃ f : PlaneRing k, planeFun f = φ := by
  obtain ⟨f, hf⟩ := exists_algebraMap_plane_eq_of_ordAt_nonneg
    ((map_ne_zero (planeChartEquiv k 0)).mpr hφ) fun Q => by
      rw [← ordAt_planeChartDivisor]
      exact h Q
  exact ⟨f, by rw [planeFun, hf, RingEquiv.symm_apply_apply]⟩

end NoPole

/-! ## The sections of a multiple of a line -/

section Sections

/-- The function `planeFun 0` is zero. -/
theorem planeFun_zero : planeFun (0 : PlaneRing k) = 0 := by
  rw [planeFun, map_zero, map_zero]

/-- The map `f ↦ planeFun f` from the polynomials on the chart `0` to the function field of `ℙ²` is `k`-linear. -/
def planeFunLinearMap : PlaneRing k →ₗ[k] FF (projectivePlane k) where
  toFun := planeFun
  map_add' f g := by rw [planeFun, planeFun, planeFun, map_add, map_add]
  map_smul' c f := by
    rw [smul_eq_C_mul, planeFun_mul, planeFun_C, RingHom.id_apply, Algebra.smul_def]

/-- The linear map `planeFunLinearMap` is injective. -/
theorem planeFunLinearMap_injective : Function.Injective (planeFunLinearMap (k := k)) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
  by_contra hf0
  exact planeFun_ne_zero hf0 hf

/-- The coefficient of the divisor `d L` at the line `L : X₀ = 0` is `d`. -/
theorem smul_single_planeLine_apply_planeLine (d : ℤ) :
    (d • Finsupp.single (planeLine k 0) (1 : ℤ)) (planeLine k 0) = d := by
  rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- The coefficient of the divisor `d L` at a prime divisor of the chart `0` is zero. -/
theorem smul_single_planeLine_apply_planeChartDivisor (d : ℤ) (Q : PrimeDivisor (affinePlane k)) :
    (d • Finsupp.single (planeLine k 0) (1 : ℤ)) (planeChartDivisor 0 Q) = 0 := by
  rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (planeLine_zero_ne Q).symm, smul_zero]

/-- A nonzero section of `d L` is `planeFun f` for a nonzero polynomial `f` of total degree at most `d`. -/
theorem exists_planeFun_of_mem_sections {d : ℤ} {φ : FF (projectivePlane k)}
    (hφ : φ ∈ sections (d • Finsupp.single (planeLine k 0) 1)) (hφ0 : φ ≠ 0) :
    ∃ f : PlaneRing k, f ≠ 0 ∧ (f.totalDegree : ℤ) ≤ d ∧ planeFun f = φ := by
  rcases mem_sections_iff.mp hφ with h | h
  · exact absurd h hφ0
  obtain ⟨f, rfl⟩ := exists_planeFun_eq_of_ordAt_nonneg hφ0 fun Q => by
    have hQ := h (planeChartDivisor 0 Q)
    rwa [smul_single_planeLine_apply_planeChartDivisor, zero_add] at hQ
  have hf : f ≠ 0 := by
    rintro rfl
    exact hφ0 planeFun_zero
  have hL := h (planeLine k 0)
  rw [smul_single_planeLine_apply_planeLine, ordAt_planeFun_planeLine_zero hf] at hL
  exact ⟨f, hf, by omega, rfl⟩

/-- Let `d ≥ 0`. A rational function on `ℙ²` is a section of `d L` exactly when it is `planeFun f` for a polynomial `f` of total degree at most `d` on the chart `0`. -/
theorem mem_sections_planeLine_iff (d : ℕ) (φ : FF (projectivePlane k)) :
    φ ∈ sections ((d : ℤ) • Finsupp.single (planeLine k 0) 1) ↔
      ∃ f : PlaneRing k, f.totalDegree ≤ d ∧ planeFun f = φ := by
  constructor
  · intro hφ
    by_cases hφ0 : φ = 0
    · refine ⟨0, ?_, ?_⟩
      · rw [totalDegree_zero]
        exact Nat.zero_le d
      · rw [hφ0, planeFun_zero]
    obtain ⟨f, -, hfd, hfφ⟩ := exists_planeFun_of_mem_sections hφ hφ0
    exact ⟨f, by omega, hfφ⟩
  · rintro ⟨f, hfd, rfl⟩
    by_cases hf : f = 0
    · rw [hf, planeFun_zero]
      exact Submodule.zero_mem _
    refine mem_sections_iff.mpr (Or.inr fun P => ?_)
    rcases eq_planeLine_zero_or_exists P with rfl | ⟨Q, rfl⟩
    · rw [smul_single_planeLine_apply_planeLine, ordAt_planeFun_planeLine_zero hf]
      omega
    · rw [smul_single_planeLine_apply_planeChartDivisor, zero_add,
        ordAt_planeFun_planeChartDivisor]
      exact ordAt_algebraMap_plane_nonneg Q hf

/-- Let `d ≥ 0`. The space of sections of `d L` is the image of the polynomials of total degree at most `d` under `planeFun`. -/
theorem sections_planeLine_eq_map (d : ℕ) :
    sections ((d : ℤ) • Finsupp.single (planeLine k 0) 1) =
      (restrictTotalDegree (Fin 2) k d).map (planeFunLinearMap (k := k)) := by
  ext φ
  rw [mem_sections_planeLine_iff, Submodule.mem_map]
  constructor
  · rintro ⟨f, hfd, rfl⟩
    exact ⟨f, by rwa [mem_restrictTotalDegree], rfl⟩
  · rintro ⟨f, hfd, rfl⟩
    exact ⟨f, by rwa [mem_restrictTotalDegree] at hfd, rfl⟩

/-- Let `d < 0`. Then the divisor `d L` has no nonzero section. -/
theorem sections_planeLine_eq_bot {d : ℤ} (hd : d < 0) :
    sections (d • Finsupp.single (planeLine k 0) (1 : ℤ)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun φ hφ => ?_
  by_contra hφ0
  obtain ⟨f, -, hfd, -⟩ := exists_planeFun_of_mem_sections hφ hφ0
  omega

/-- Let `d ≥ 0`. The space of sections of `d L` has dimension `C(d + 2, 2)`, the number of monomials in two variables of total degree at most `d`. -/
theorem h0_planeLine (d : ℕ) :
    h0 ((d : ℤ) • Finsupp.single (planeLine k 0) (1 : ℤ)) = (d + 2).choose 2 := by
  rw [h0, sections_planeLine_eq_map]
  exact (Submodule.equivMapOfInjective _ planeFunLinearMap_injective _).finrank_eq.symm.trans
    (finrank_restrictTotalDegree k 1 d)

end Sections

/-! ## The sections of each divisor -/

section Divisors

/-- The space of sections of each divisor of `ℙ²` is finite dimensional. The divisor is linearly equivalent to `d L` for its degree `d`. -/
theorem finiteDimensional_sections_projectivePlane (D : Divisor ℤ (projectivePlane k)) :
    FiniteDimensional k (sections D) := by
  rw [← finiteDimensional_sections_sub_iff (isPrincipal_sub_planeDegree D), sub_sub_cancel]
  rcases lt_or_ge (planeDegree k D) 0 with hd | hd
  · rw [sections_planeLine_eq_bot hd]
    infer_instance
  · obtain ⟨d, hd'⟩ := Int.eq_ofNat_of_zero_le hd
    rw [hd', sections_planeLine_eq_map]
    infer_instance

/-- The dimension of the space of sections of a divisor `D` of `ℙ²` is `C(deg D + 2, 2)`. When `deg D < 0` both sides are zero: the space has no nonzero section, and the natural number `(deg D + 2).toNat` is at most `1`. This is Hartshorne, Algebraic Geometry, Proposition II.5.13, for `n = 2`. -/
theorem h0_projectivePlane (D : Divisor ℤ (projectivePlane k)) :
    h0 D = (planeDegree k D + 2).toNat.choose 2 := by
  rw [h0_eq_of_isPrincipal_sub (isPrincipal_sub_planeDegree D)]
  rcases lt_or_ge (planeDegree k D) 0 with hd | hd
  · rw [h0, sections_planeLine_eq_bot hd, finrank_bot]
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  · obtain ⟨d, hd'⟩ := Int.eq_ofNat_of_zero_le hd
    rw [hd', h0_planeLine, show ((d : ℤ) + 2).toNat = d + 2 by omega]

end Divisors

end MinimalModel
