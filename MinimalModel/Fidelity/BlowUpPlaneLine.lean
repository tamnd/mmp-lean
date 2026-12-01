/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.BlowUpPlaneCanonical

/-!
# The chart at the vertex `E ∩ F` of `F₁` and a line `C₂` of `F₁`

This file gives the chart `3` of the blow-up `F₁` of `ℙ²` at a point, and a line `C₂` of `F₁` with its class and its intersection numbers. Let `a, b, c, e` be the Cox coordinates of `F₁`, let `E = {e = 0}` be the exceptional curve, let `F = {c = 0}` be the fibre, and let `D_a = {a = 0}` and `D_b = {b = 0}`.

* The chart `3`: its coordinates are `P₀ = b e / a` and `P₁ = c / b`. With the coordinates `T₀ = a / (c e)` and `T₁ = b / c` of the chart `0`, `T₀ P₀ P₁ = 1` and `T₁ P₁ = 1` (`blowUpCoord_zero_mul_three`, `blowUpCoord_one_mul_three`). So `dT₀ ∧ dT₁ = P₀⁻² P₁⁻³ dP₀ ∧ dP₁` (`blowUpForm_zero_eq_three`). The curve `E` is the line `P₀ = 0` and the curve `F` is the line `P₁ = 0` of the chart `3`.
* A divisor `m E + n F` is principal only for `m = n = 0` (`eq_zero_of_isDivOn_blowUp`). A rational function with this divisor has no zero and no pole on the chart `0`, so it is a constant. Hence the class of a prime divisor is the unique `(a, b)` with `P - a E - b F` principal (`blowUpClass_eq_of_isPrincipal`).
* The line `C₂` (`blowUpLine`): the closure of the line `T₀ = T₁` of the chart `0`. It is the strict transform of a line of `ℙ²` that does not pass through the blown-up point, so it does not meet `E`. The divisor of `T₀ - T₁` is `C₂ - E - F` (`isDivOn_blowUpLine`), so the class of `C₂` is `(1, 1)` (`blowUpClass_blowUpLine`). Its local equations are `T₀ - T₁` in the chart `0`, `R₀ - 1` in the chart `1`, `1 - S₀ S₁` in the chart `2` and `1 - P₀` in the chart `3`. The divisors of these functions are `C₂ - E - F`, `C₂ - E - D_b`, `C₂ - D_a` and `C₂ - D_a`, and `E`, `D_a`, `D_b` do not meet the chart of the function.
* The curve `D_a` (`blowUpACurve`) has the class `(1, 1)`. Its degrees are `L(D_a) = 2` and `F(D_a) = 1`.
* Let `k` have characteristic zero. Then `C₂ · E = 0`, `C₂ · F = 1` and `C₂ · D_a = 1` (`dot_blowUpLine_exceptional`, `dot_blowUpLine_fibre`, `dot_blowUpLine_blowUpACurve`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order MvPolynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The chart `3` -/

section Chart

/-- With the coordinates `T₀, T₁` of the chart `0` and `P₀, P₁` of the chart `3`, `T₁ P₁ = 1`. -/
theorem blowUpCoord_one_mul_three :
    (blowUpPlaneChart k 0).coord 1 * (blowUpPlaneChart k 3).coord 1 = 1 := by
  rw [blowUpCoord_one_eq_two, mul_comm]
  exact fn_three_mul_fn_two

/-- With the coordinates `T₀, T₁` of the chart `0` and `P₀, P₁` of the chart `3`, `T₀ P₀ P₁ = 1`. -/
theorem blowUpCoord_zero_mul_three :
    (blowUpPlaneChart k 0).coord 0 * ((blowUpPlaneChart k 3).coord 0 * (blowUpPlaneChart k 3).coord 1) =
      1 := by
  have h1 := blowUpCoord_zero_mul_one (k := k)
  have h2 := blowUpCoord_one_mul_one (k := k)
  have h3 := fn_three_mul_fn_one (k := k)
  have h4 := blowUpCoord_one_mul_three (k := k)
  unfold PlaneChart.coord at h1 h2 h4 ⊢
  linear_combination (-(blowUpPlaneChart k 0).fn (X 0) * (blowUpPlaneChart k 3).fn (X 0) *
    (blowUpPlaneChart k 3).fn (X 1)) * h2 + ((blowUpPlaneChart k 3).fn (X 0) *
    (blowUpPlaneChart k 3).fn (X 1) * (blowUpPlaneChart k 0).fn (X 1)) * h1 +
    ((blowUpPlaneChart k 3).fn (X 1) * (blowUpPlaneChart k 0).fn (X 1)) * h3 + h4

/-- With the coordinates `T₀, T₁` of the chart `0` and `P₀, P₁` of the chart `3`, `dT₀ ∧ dT₁ = P₀⁻² P₁⁻³ dP₀ ∧ dP₁`. -/
theorem blowUpForm_zero_eq_three :
    (blowUpPlaneChart k 0).form (blowUpPlane_dim k) =
      (((blowUpPlaneChart k 3).coord 0)⁻¹ ^ 2 * ((blowUpPlaneChart k 3).coord 1)⁻¹ ^ 3) •
        (blowUpPlaneChart k 3).form (blowUpPlane_dim k) := by
  have hT1 : (blowUpPlaneChart k 0).coord 1 = ((blowUpPlaneChart k 3).coord 1)⁻¹ :=
    eq_inv_of_mul_eq_one_left blowUpCoord_one_mul_three
  have hT0 : (blowUpPlaneChart k 0).coord 0 =
      ((blowUpPlaneChart k 3).coord 0)⁻¹ * ((blowUpPlaneChart k 3).coord 1)⁻¹ := by
    rw [eq_inv_of_mul_eq_one_left blowUpCoord_zero_mul_three, mul_inv]
  have hD0 : KaehlerDifferential.D k _ ((blowUpPlaneChart k 0).coord 0) =
      (-((blowUpPlaneChart k 3).coord 0)⁻¹ ^ 2 * ((blowUpPlaneChart k 3).coord 1)⁻¹) •
          KaehlerDifferential.D k _ ((blowUpPlaneChart k 3).coord 0) +
        (-((blowUpPlaneChart k 3).coord 0)⁻¹ * ((blowUpPlaneChart k 3).coord 1)⁻¹ ^ 2) •
          KaehlerDifferential.D k _ ((blowUpPlaneChart k 3).coord 1) := by
    rw [hT0, Derivation.leibniz, Derivation.leibniz_inv, Derivation.leibniz_inv]
    module
  have hD1 : KaehlerDifferential.D k _ ((blowUpPlaneChart k 0).coord 1) =
      (0 : FF (blowUpPlane k)) • KaehlerDifferential.D k _ ((blowUpPlaneChart k 3).coord 0) +
        (-((blowUpPlaneChart k 3).coord 1)⁻¹ ^ 2) •
          KaehlerDifferential.D k _ ((blowUpPlaneChart k 3).coord 1) := by
    rw [hT1, Derivation.leibniz_inv, zero_smul, zero_add]
  rw [PlaneChart.form, PlaneChart.form, PlaneChart.surfaceWedge_eq, PlaneChart.surfaceWedge_eq, hD0, hD1,
    AlternatingMap.map_vecCons_two]
  congr 1
  ring

/-- The exceptional curve `E` is the line `P₀ = 0` of the chart `3`. -/
theorem blowUpChartDivisor_three_zero : blowUpChartDivisor 3 (coordDivisor k 0) = blowUpExceptional k :=
  blowUpChartDivisor_coord_eq 3 0

/-- The fibre `F` is the line `P₁ = 0` of the chart `3`. -/
theorem blowUpChartDivisor_three_one : blowUpChartDivisor 3 (coordDivisor k 1) = blowUpFibre k :=
  blowUpChartDivisor_coord_eq 3 1

end Chart

/-! ## The class of a prime divisor is unique -/

section Unique

/-- Let `y` be a nonzero rational function on the affine plane with no pole. Then the denominator of `y` is a unit. -/
private theorem isUnit_den_of_ordAt_eq_zero {y : FF (affinePlane k)} (hy : y ≠ 0)
    (h : ∀ Q, ordAt y Q = 0) : IsUnit (IsFractionRing.den (PlaneRing k) y : PlaneRing k) := by
  by_contra hu
  set d := (IsFractionRing.den (PlaneRing k) y : PlaneRing k)
  have hd0 : d ≠ 0 := nonZeroDivisors.coe_ne_zero _
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hu hd0
  have hpp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  have hmem : ∀ a, a ∈ (toPlanePrime (primeDivisorOf hpp).1).asIdeal ↔ p ∣ a := fun a => by
    rw [toPlanePrime_primeDivisorOf, Ideal.mem_span_singleton]
  obtain ⟨n, r, hr, hdr⟩ := WfDvdMonoid.max_power_factor hd0 hp
  have hn : n ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hdr
    exact hr (hdr ▸ hpd)
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hd0 (by rw [hdr, mul_zero])
  have hdm : algebraMap (PlaneRing k) (FF (affinePlane k)) d ≠ 0 := algebraMap_plane_ne_zero hd0
  have hnum : ordAt (algebraMap (PlaneRing k) (FF (affinePlane k))
      (IsFractionRing.num (PlaneRing k) y)) (primeDivisorOf hpp) = 0 :=
    ordAt_algebraMap_plane_of_notMem fun hm =>
      hp.not_isUnit (IsFractionRing.num_den_reduced (PlaneRing k) y ((hmem _).mp hm) hpd)
  have hden : ordAt (algebraMap (PlaneRing k) (FF (affinePlane k)) d) (primeDivisorOf hpp) = n := by
    rw [hdr, map_mul, map_pow, ordAt_mul (pow_ne_zero _ (algebraMap_plane_ne_zero hpp.ne_zero))
      (algebraMap_plane_ne_zero hr0), ← zpow_natCast,
      ordAt_zpow (algebraMap_plane_ne_zero hpp.ne_zero),
      ordAt_algebraMap_plane_of_span_eq (toPlanePrime_primeDivisorOf hpp).symm,
      ordAt_algebraMap_plane_of_notMem (mt (hmem r).mp hr), mul_one, add_zero]
  have hyd := (div_eq_iff hdm).mp (IsFractionRing.mk'_num_den' (PlaneRing k) y)
  have h1 := congrArg (ordAt · (primeDivisorOf hpp)) hyd
  rw [hnum, ordAt_mul hy hdm, h, hden, zero_add] at h1
  exact hn (by exact_mod_cast h1.symm)

/-- A nonzero rational function on the affine plane with no zero and no pole is a constant. -/
private theorem exists_eq_C_of_ordAt_eq_zero {y : FF (affinePlane k)} (hy : y ≠ 0)
    (h : ∀ Q, ordAt y Q = 0) :
    ∃ c : k, algebraMap (PlaneRing k) (FF (affinePlane k)) (C c) = y := by
  have hd := isUnit_den_of_ordAt_eq_zero hy h
  have hn : IsUnit (IsFractionRing.num (PlaneRing k) y) :=
    (IsFractionRing.associated_num_den_inv y hy).isUnit_iff.mpr
      (isUnit_den_of_ordAt_eq_zero (inv_ne_zero hy) fun Q => by
        rw [← zpow_neg_one, ordAt_zpow hy, h Q, mul_zero])
  obtain ⟨a, -, ha⟩ := isUnit_iff_eq_C_of_isReduced.mp hn
  obtain ⟨b, -, hb⟩ := isUnit_iff_eq_C_of_isReduced.mp hd
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact nonZeroDivisors.coe_ne_zero _ (hb.trans C_0)
  have hdm : algebraMap (PlaneRing k) (FF (affinePlane k)) (C b) ≠ 0 :=
    algebraMap_plane_ne_zero (C_ne_zero.mpr hb0)
  refine ⟨a / b, ?_⟩
  rw [← IsFractionRing.mk'_num_den' (PlaneRing k) y, ha, hb, eq_div_iff hdm, ← map_mul, ← C_mul,
    div_mul_cancel₀ a hb0]

/-- The divisor `m E + n F` is principal only for `m = n = 0`. -/
theorem eq_zero_of_isDivOn_blowUp {m n : ℤ} {χ : FF (blowUpPlane k)}
    (h : IsDivOn (m • Finsupp.single (blowUpExceptional k) 1 + n • Finsupp.single (blowUpFibre k) 1)
      χ Set.univ) : m = 0 ∧ n = 0 := by
  have hEF := blowUpExceptional_ne_blowUpFibre (k := k)
  have hx : blowUpChartEquiv k 0 χ ≠ 0 := fun h0 => h.1 ((blowUpChartEquiv k 0).injective
    (h0.trans (map_zero _).symm))
  obtain ⟨c, hc⟩ := exists_eq_C_of_ordAt_eq_zero hx fun Q => by
    rw [← ordAt_blowUpChartDivisor, ← h.2 _ trivial]
    simp [blowUpExceptional_ne Q, blowUpFibre_ne Q]
  have hχ : χ = algebraMap k (FF (blowUpPlane k)) c := by
    rw [← (blowUpPlaneChart k 0).fn_C c, PlaneChart.fn, blowUpPlaneChart_equiv, hc,
      RingEquiv.symm_apply_apply]
  have hE := h.2 (blowUpExceptional k) trivial
  have hF := h.2 (blowUpFibre k) trivial
  rw [hχ, ordAt_algebraMap] at hE hF
  simp [hEF, hEF.symm] at hE hF
  exact ⟨hE, hF⟩

/-- Let `P - a E - b F` be principal. Then the class of `P` is `(a, b)`. -/
theorem blowUpClass_eq_of_isPrincipal {P : PrimeDivisor (blowUpPlane k)} {a b : ℤ}
    (h : IsPrincipal (Finsupp.single P 1 - a • Finsupp.single (blowUpExceptional k) 1 -
      b • Finsupp.single (blowUpFibre k) 1)) : blowUpClass P = (a, b) := by
  obtain ⟨φ, hφ⟩ := isPrincipal_single_sub_blowUpClass P
  obtain ⟨ψ, hψ⟩ := h
  have h2 := hφ.mul (hψ.zpow (-1))
  have hD : (Finsupp.single P 1 : Divisor ℤ (blowUpPlane k)) - (blowUpClass P).1 • Finsupp.single (blowUpExceptional k) 1 -
      (blowUpClass P).2 • Finsupp.single (blowUpFibre k) 1 + (-1 : ℤ) • (Finsupp.single P 1 -
        a • Finsupp.single (blowUpExceptional k) 1 - b • Finsupp.single (blowUpFibre k) 1) =
      (a - (blowUpClass P).1) • Finsupp.single (blowUpExceptional k) 1 +
        (b - (blowUpClass P).2) • Finsupp.single (blowUpFibre k) 1 := by
    module
  rw [hD] at h2
  have h1 := eq_zero_of_isDivOn_blowUp h2
  exact Prod.ext (by linarith [h1.1]) (by linarith [h1.2])

end Unique

/-! ## The line `C₂` -/

section Line

/-- The polynomial `T₀ - T₁` is prime. -/
theorem prime_X_zero_sub_X_one : Prime (X 0 - X 1 : PlaneRing k) := by
  let e : PlaneRing k ≃ₐ[k] PlaneRing k :=
    AlgEquiv.ofAlgHom (aeval ![X 0 - X 1, X 1]) (aeval ![X 0 + X 1, X 1])
      (algHom_ext fun i => by fin_cases i <;> simp) (algHom_ext fun i => by fin_cases i <;> simp)
  have he : e (X 0) = X 0 - X 1 := by simp [e]
  rw [← he]
  exact (MulEquiv.prime_iff e).mpr X_prime

variable (k) in
/-- The line `C₂` of `F₁`: the closure of the line `T₀ = T₁` of the chart `0`. It is the strict transform of the line `X₀ = X₁` of `ℙ²`, which does not pass through the blown-up point. -/
def blowUpLine : PrimeDivisor (blowUpPlane k) :=
  blowUpChartDivisor 0 (primeDivisorOf prime_X_zero_sub_X_one)

/-- A polynomial is not in the line `Tₗ = 0` when it does not vanish at a point of this line. -/
private theorem ordAt_coordDivisor_eq_zero {f : PlaneRing k} {l : Fin 2} (x : Fin 2 → k) (hx : x l = 0)
    (hf : eval x f ≠ 0) : ordAt (algebraMap (PlaneRing k) (FF (affinePlane k)) f) (coordDivisor k l) = 0 :=
  ordAt_algebraMap_plane_of_notMem fun h => hf (by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp h
    rw [eval_mul, eval_X, hx, zero_mul])

/-- With the coordinates of the chart `3`, `(T₀ - T₁) P₀ P₁ = 1 - P₀`. -/
private theorem blowUpFun_line_mul_three :
    blowUpFun (X 0 - X 1 : PlaneRing k) * (blowUpPlaneChart k 3).fn (X 0 * X 1) =
      (blowUpPlaneChart k 3).fn (1 - X 0) := by
  have h0 := blowUpCoord_zero_mul_three (k := k)
  have h1 := blowUpCoord_one_mul_three (k := k)
  change (blowUpPlaneChart k 0).fnHom _ * (blowUpPlaneChart k 3).fnHom _ =
    (blowUpPlaneChart k 3).fnHom _
  unfold PlaneChart.coord at h0 h1
  simp only [map_sub, map_mul, map_one, PlaneChart.fnHom_apply]
  linear_combination h0 - (blowUpPlaneChart k 3).fn (X 0) * h1

/-- The order of `T₀ - T₁` along `E` and along `F` is `-1`. -/
private theorem ordAt_blowUpFun_line (l : Fin 2) :
    ordAt (blowUpFun (X 0 - X 1 : PlaneRing k)) (blowUpChartDivisor 3 (coordDivisor k l)) = -1 := by
  have hne : blowUpFun (X 0 - X 1 : PlaneRing k) ≠ 0 :=
    (blowUpPlaneChart k 0).fn_ne_zero prime_X_zero_sub_X_one.ne_zero
  have hX : ∀ i : Fin 2, algebraMap (PlaneRing k) (FF (affinePlane k)) (X i) ≠ 0 :=
    fun i => algebraMap_plane_ne_zero (X_ne_zero i)
  have h := congrArg (ordAt · ((blowUpPlaneChart k 3).divisor (coordDivisor k l)))
    blowUpFun_line_mul_three
  have hsum : ordAt (algebraMap (PlaneRing k) (FF (affinePlane k)) (X 0)) (coordDivisor k l) +
      ordAt (algebraMap (PlaneRing k) (FF (affinePlane k)) (X 1)) (coordDivisor k l) = 1 := by
    obtain rfl | rfl : l = 0 ∨ l = 1 := by fin_cases l <;> simp
    · rw [ordAt_algebraMap_plane_of_span_eq (p := X 0) (Q := coordDivisor k 0) rfl,
        ordAt_coordDivisor_eq_zero (f := X 1) ![0, 1] rfl (by simp), add_zero]
    · rw [ordAt_algebraMap_plane_of_span_eq (p := X 1) (Q := coordDivisor k 1) rfl,
        ordAt_coordDivisor_eq_zero (f := X 0) ![1, 0] rfl (by simp), zero_add]
  rw [ordAt_mul hne ((blowUpPlaneChart k 3).fn_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))),
    PlaneChart.ordAt_fn_divisor, PlaneChart.ordAt_fn_divisor, map_mul, ordAt_mul (hX 0) (hX 1), hsum,
    ordAt_coordDivisor_eq_zero (f := 1 - X 0) 0 rfl (by simp)] at h
  change ordAt _ ((blowUpPlaneChart k 3).divisor (coordDivisor k l)) = -1
  omega

/-- The divisor of `T₀ - T₁` is `C₂ - E - F`. -/
theorem isDivOn_blowUpLine :
    IsDivOn (Finsupp.single (blowUpLine k) 1 - Finsupp.single (blowUpExceptional k) 1 -
      Finsupp.single (blowUpFibre k) 1) (blowUpFun (X 0 - X 1 : PlaneRing k)) Set.univ := by
  have h := isDivOn_blowUpFun (Q := primeDivisorOf (prime_X_zero_sub_X_one (k := k))) rfl
  rw [← blowUpChartDivisor_three_zero, ← blowUpChartDivisor_three_one, ordAt_blowUpFun_line,
    ordAt_blowUpFun_line, blowUpChartDivisor_three_zero, blowUpChartDivisor_three_one] at h
  convert h using 1
  rw [neg_one_smul, neg_one_smul, sub_eq_add_neg, sub_eq_add_neg]
  rfl

/-- The class of `C₂` is `(1, 1)`. -/
theorem blowUpClass_blowUpLine : blowUpClass (blowUpLine k) = (1, 1) :=
  blowUpClass_eq_of_isPrincipal ⟨_, by simpa only [one_smul] using isDivOn_blowUpLine⟩

/-- The torus divisor `T n` in terms of `D_a`, `D_b`, `F` and `E`. -/
theorem blowUpTorus_eq (n : Fin 4 → ℤ) :
    blowUpTorus k n = n 0 • Finsupp.single (blowUpTorusPrime k 0) 1 +
      n 1 • Finsupp.single (blowUpTorusPrime k 1) 1 + n 2 • Finsupp.single (blowUpFibre k) 1 +
      n 3 • Finsupp.single (blowUpExceptional k) 1 := by
  rw [blowUpTorus, Fin.sum_univ_four]
  rfl

/-- Let `(T₀ - T₁) xᵐ / sⱼ = f` on the chart `j`. Then the divisor of `f` is `C₂ - E - F + T m - T sⱼ`. -/
private theorem isDivOn_blowUpLine_mul (j : Fin 4) (i : Fin 5) {f : PlaneRing k}
    (hf : blowUpFun (X 0 - X 1 : PlaneRing k) * (blowUpPlaneChart k j).fn (torusMono k j (blowUpGen i).1) =
      (blowUpPlaneChart k j).fn f) :
    IsDivOn (Finsupp.single (blowUpLine k) 1 - Finsupp.single (blowUpExceptional k) 1 -
      Finsupp.single (blowUpFibre k) 1 + (blowUpTorus k (fun x => ((blowUpGen i).1 x : ℤ)) -
        blowUpTorus k (fun x => (blowUpGenVec j.castSucc x : ℤ)))) ((blowUpPlaneChart k j).fn f)
      Set.univ := by
  rw [← hf]
  exact isDivOn_blowUpLine.mul (isDivOn_torusMono j (blowUpDeg_gen i))

/-- The local equation of `C₂` in the chart `1` is `R₀ - 1`: its divisor is `C₂ - E - D_b`, and `E` and `D_b` do not meet the chart `1`. -/
theorem isDivOn_blowUpLine_one :
    IsDivOn (Finsupp.single (blowUpLine k) 1 - Finsupp.single (blowUpExceptional k) 1 -
      Finsupp.single (blowUpTorusPrime k 1) 1) ((blowUpPlaneChart k 1).fn (X 0 - 1)) Set.univ := by
  have h1 := blowUpCoord_zero_mul_one (k := k)
  have h2 := blowUpCoord_one_mul_one (k := k)
  unfold PlaneChart.coord at h1 h2
  have hD : Finsupp.single (blowUpLine k) 1 - Finsupp.single (blowUpExceptional k) 1 -
      Finsupp.single (blowUpTorusPrime k 1) 1 = Finsupp.single (blowUpLine k) 1 -
      Finsupp.single (blowUpExceptional k) 1 - Finsupp.single (blowUpFibre k) 1 +
      (blowUpTorus k (fun x => ((blowUpGen 4).1 x : ℤ)) -
        blowUpTorus k (fun x => (blowUpGenVec (1 : Fin 4).castSucc x : ℤ))) := by
    rw [blowUpTorus_eq, blowUpTorus_eq, blowUpGen_val, show (1 : Fin 4).castSucc = 1 from rfl]
    simp only [blowUpGenVec, Matrix.cons_val, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
    module
  rw [hD]
  refine isDivOn_blowUpLine_mul 1 4 ?_
  · change (blowUpPlaneChart k 0).fnHom _ * (blowUpPlaneChart k 1).fnHom (X 0 ^ 0 * X 1 ^ 1) =
      (blowUpPlaneChart k 1).fnHom _
    simp only [map_sub, map_one, pow_zero, pow_one, one_mul,
      PlaneChart.fnHom_apply]
    linear_combination h1 - h2

/-- The local equation of `C₂` in the chart `2` is `1 - S₀ S₁`: its divisor is `C₂ - D_a`, and `D_a` does not meet the chart `2`. -/
theorem isDivOn_blowUpLine_two :
    IsDivOn (Finsupp.single (blowUpLine k) 1 - Finsupp.single (blowUpTorusPrime k 0) 1)
      ((blowUpPlaneChart k 2).fn (1 - X 0 * X 1)) Set.univ := by
  have h1 := blowUpCoord_zero_mul_two (k := k)
  have h2 := blowUpCoord_one_eq_two (k := k)
  unfold PlaneChart.coord at h1 h2
  have hD : Finsupp.single (blowUpLine k) 1 - Finsupp.single (blowUpTorusPrime k 0) 1 =
      Finsupp.single (blowUpLine k) 1 - Finsupp.single (blowUpExceptional k) 1 -
      Finsupp.single (blowUpFibre k) 1 + (blowUpTorus k (fun x => ((blowUpGen 0).1 x : ℤ)) -
        blowUpTorus k (fun x => (blowUpGenVec (2 : Fin 4).castSucc x : ℤ))) := by
    rw [blowUpTorus_eq, blowUpTorus_eq, blowUpGen_val, show (2 : Fin 4).castSucc = 2 from rfl]
    simp only [blowUpGenVec, Matrix.cons_val, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
    module
  rw [hD]
  refine isDivOn_blowUpLine_mul 2 0 ?_
  · change (blowUpPlaneChart k 0).fnHom _ * (blowUpPlaneChart k 2).fnHom (X 0 ^ 1 * X 1 ^ 0) =
      (blowUpPlaneChart k 2).fnHom _
    simp only [map_sub, map_mul, map_one, pow_zero, pow_one, mul_one,
      PlaneChart.fnHom_apply]
    rw [h2] at ⊢
    linear_combination h1

/-- The local equation of `C₂` in the chart `3` is `1 - P₀`: its divisor is `C₂ - D_a`, and `D_a` does not meet the chart `3`. -/
theorem isDivOn_blowUpLine_three :
    IsDivOn (Finsupp.single (blowUpLine k) 1 - Finsupp.single (blowUpTorusPrime k 0) 1)
      ((blowUpPlaneChart k 3).fn (1 - X 0)) Set.univ := by
  have hD : Finsupp.single (blowUpLine k) 1 - Finsupp.single (blowUpTorusPrime k 0) 1 =
      Finsupp.single (blowUpLine k) 1 - Finsupp.single (blowUpExceptional k) 1 -
      Finsupp.single (blowUpFibre k) 1 + (blowUpTorus k (fun x => ((blowUpGen 4).1 x : ℤ)) -
        blowUpTorus k (fun x => (blowUpGenVec (3 : Fin 4).castSucc x : ℤ))) := by
    rw [blowUpTorus_eq, blowUpTorus_eq, blowUpGen_val, show (3 : Fin 4).castSucc = 3 from rfl]
    simp only [blowUpGenVec, Matrix.cons_val, Nat.cast_zero, Nat.cast_one]
    module
  rw [hD]
  refine isDivOn_blowUpLine_mul 3 4 ?_
  · rw [← blowUpFun_line_mul_three]
    congr 2
    change (X 0 : PlaneRing k) ^ 1 * X 1 ^ 1 = X 0 * X 1
    rw [pow_one, pow_one]

/-- The divisor `D_a` has the class `(1, 1)`: the divisor of `T₀` is `D_a - E - F`. -/
theorem blowUpClass_blowUpTorusPrime_zero : blowUpClass (blowUpTorusPrime k 0) = (1, 1) := by
  have h := isDivOn_torusMono (k := k) 0 (blowUpDeg_gen 2)
  have hD : blowUpTorus k (fun x => ((blowUpGen 2).1 x : ℤ)) -
      blowUpTorus k (fun x => (blowUpGenVec (0 : Fin 4).castSucc x : ℤ)) =
      Finsupp.single (blowUpTorusPrime k 0) 1 - (1 : ℤ) • Finsupp.single (blowUpExceptional k) 1 -
        (1 : ℤ) • Finsupp.single (blowUpFibre k) 1 := by
    rw [blowUpTorus_eq, blowUpTorus_eq, blowUpGen_val, show (0 : Fin 4).castSucc = 0 from rfl]
    simp only [blowUpGenVec, Matrix.cons_val, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
    module
  rw [hD] at h
  exact blowUpClass_eq_of_isPrincipal ⟨_, h⟩

end Line

/-! ## The curve `D_a` and the intersection numbers of `C₂` -/

section Dot

/-- The divisor `D_a` has height one. -/
theorem height_blowUpTorusPrime_zero : height (blowUpTorusPrime k 0).1 = 1 :=
  (blowUpPlaneChart k 0).height_divisor_coord height_genericPoint_blowUpPlane 0

variable (k) in
/-- The divisor `D_a = {a = 0}` as a curve of `F₁`. -/
def blowUpACurve : Curve (blowUpPlane k) :=
  ⟨(blowUpTorusPrime k 0).1, height_blowUpTorusPrime_zero⟩

/-- The curve `D_a` is in the charts `0` and `1` only. -/
theorem eq_of_mem_range_blowUpACurve {j : Fin 4}
    (h : (blowUpACurve k).1 ∈ Set.range (blowUpChart k j)) : j = 0 ∨ j = 1 := by
  have hj := (blowUpTorusPrime_mem_iff (k := k) j 0).mp h
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

/-- The first chart of `D_a` is the chart `0`. -/
theorem blowUpFirstChart_blowUpACurve : blowUpFirstChart (blowUpACurve k).1 = 0 := by
  have h0 : (blowUpACurve k).1 ∈ Set.range (blowUpChart k 0) :=
    (blowUpTorusPrime_mem_iff (k := k) 0 0).mpr rfl
  rw [blowUpFirstChart, ite_eq_left h0]

/-- The curve `D_a` is the line `R₀ = 0` of the chart `1`. -/
theorem blowUpACurve_eq : (blowUpACurve k).1 = blowUpChart k 1 (coordDivisor k 0).1 :=
  (congrArg Subtype.val (blowUpChartDivisor_coord_eq (k := k) 1 0)).symm

/-- With the coordinates `T₀, T₁` of the chart `0` and `R₀, R₁` of the chart `1`, `R₁ T₁ = 1`. -/
private theorem fn_one_mul_fn_zero : (blowUpPlaneChart k 1).fn (X 1) * (blowUpPlaneChart k 0).fn (X 1) = 1 := by
  rw [mul_comm]
  exact blowUpCoord_one_mul_one

/-- The intersection number of `D_a` with `E + 2 F` is two. -/
theorem blowUpLDeg_blowUpACurve : blowUpLDeg (blowUpACurve k) = 2 := by
  have h₁ : torusMono k 0 (blowUpGenVec (0 : Fin 4).castSucc) = 1 := by
    change (X 0 : PlaneRing k) ^ 0 * X 1 ^ 0 = 1
    rw [pow_zero, pow_zero, one_mul]
  have h₃ : torusMono k 1 (blowUpGenVec (0 : Fin 4).castSucc) = X 1 ^ 2 := by
    change (X 0 : PlaneRing k) ^ 0 * X 1 ^ 2 = X 1 ^ 2
    rw [pow_zero, one_mul]
  rw [blowUpLDeg, blowUpFirstChart_blowUpACurve]
  exact_mod_cast blowUpCurveDegree_eq_of_coord 2 (by decide) blowUpACurve_eq
    (fun j h => eq_of_mem_range_blowUpACurve h) h₁ h₃ fn_one_mul_fn_zero

/-- The intersection number of `D_a` with `F` is one. -/
theorem blowUpFDeg_blowUpACurve : blowUpFDeg (blowUpACurve k) = 1 := by
  have h₁ : torusMono k 0 (blowUpFibreVec 0) = 1 := by
    change (X 0 : PlaneRing k) ^ 0 * X 1 ^ 0 = 1
    rw [pow_zero, pow_zero, one_mul]
  have h₃ : torusMono k 1 (blowUpFibreVec 0) = X 1 ^ 1 := by
    change (X 0 : PlaneRing k) ^ 0 * X 1 ^ 1 = X 1 ^ 1
    rw [pow_zero, one_mul]
  rw [blowUpFDeg, blowUpFirstChart_blowUpACurve]
  exact_mod_cast blowUpCurveDegree_eq_of_coord 1 (by decide) blowUpACurve_eq
    (fun j h => eq_of_mem_range_blowUpACurve h) h₁ h₃ fn_one_mul_fn_zero

/-- Let `k` have characteristic zero. The intersection number of `C₂` with a curve `C` is `L(C) - F(C)`. -/
theorem dot_blowUpLine [CharZero k] (C : Curve (blowUpPlane k)) :
    (blowUpIntersectionData k).dot (Divisor.toReal (Finsupp.single (blowUpLine k) 1)) C =
      blowUpLDeg C - blowUpFDeg C := by
  obtain ⟨hE, hF⟩ := blowUpClassInt_single (blowUpLine k) 1
  rw [blowUpIntersectionData_dot, blowUpClassE_toReal, blowUpClassF_toReal, hE, hF,
    blowUpClass_blowUpLine]
  push_cast
  ring

/-- Let `k` have characteristic zero. Then `C₂ · E = 0`. -/
theorem dot_blowUpLine_exceptional [CharZero k] :
    (blowUpIntersectionData k).dot (Divisor.toReal (Finsupp.single (blowUpLine k) 1))
      (blowUpECurve k) = 0 := by
  rw [dot_blowUpLine, blowUpLDeg_blowUpECurve, blowUpFDeg_blowUpECurve, sub_self]

/-- Let `k` have characteristic zero. Then `C₂ · F = 1`. -/
theorem dot_blowUpLine_fibre [CharZero k] :
    (blowUpIntersectionData k).dot (Divisor.toReal (Finsupp.single (blowUpLine k) 1))
      (blowUpFCurve k) = 1 := by
  rw [dot_blowUpLine, blowUpLDeg_blowUpFCurve, blowUpFDeg_blowUpFCurve]
  norm_num

/-- Let `k` have characteristic zero. Then `C₂ · D_a = 1`. -/
theorem dot_blowUpLine_blowUpACurve [CharZero k] :
    (blowUpIntersectionData k).dot (Divisor.toReal (Finsupp.single (blowUpLine k) 1))
      (blowUpACurve k) = 1 := by
  rw [dot_blowUpLine, blowUpLDeg_blowUpACurve, blowUpFDeg_blowUpACurve]
  norm_num

end Dot

end MinimalModel
