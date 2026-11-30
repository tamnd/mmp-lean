/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.BlowUpPlaneDivisors
import MinimalModel.Fidelity.PlaneChart

/-!
# The torus divisors of the blow-up of the projective plane

This file studies the four torus divisors of the blow-up `F₁` of `ℙ²` at a point (`MinimalModel.blowUpPlane`), and shows that `F₁` is projective.

* The charts of `F₁` are charts in the sense of `MinimalModel.PlaneChart` (`MinimalModel.blowUpPlaneChart`).
* The torus divisors `a = 0`, `b = 0`, `c = 0` and `e = 0` in the Cox coordinates (`MinimalModel.blowUpTorusPrime`). The divisor `c = 0` is the fibre `F`, and the divisor `e = 0` is the exceptional curve `E`. Each coordinate line of each chart is a torus divisor (`MinimalModel.blowUpChartDivisor_coord_eq`).
* A vector `n` of exponents gives the divisor `T n = ∑ nₓ Dₓ` (`MinimalModel.blowUpTorus`). On the chart `c`, it is the divisor of a monomial (`MinimalModel.ordAt_fn_torusMono`).
* Let `m` be an exponent vector of degree one, and let `sⱼ` be the vertex of the chart `j`. Then `T m - T sⱼ` is the divisor of the rational function `xᵐ / x^sⱼ` (`MinimalModel.isDivOn_torusMono`).
* The divisor `T s₀ = E + 2 F` is ample (`MinimalModel.isRelAmple_blowUpTorus`), so `F₁` is projective (`MinimalModel.isProjective_blowUpPlane`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order HomogeneousLocalization AddMonoidAlgebra

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The charts and the monomials -/

section Charts

variable (k) in
/-- The chart `c` of `F₁` as a chart `𝔸² ⟶ F₁`. -/
def blowUpPlaneChart (c : Fin 4) : PlaneChart (blowUpPlane k) where
  hom := blowUpChart k c
  comp_str := blowUpChart_comp_BlP2Str k c

theorem blowUpPlaneChart_divisor (c : Fin 4) :
    (blowUpPlaneChart k c).divisor = blowUpChartDivisor c :=
  rfl

theorem blowUpPlaneChart_equiv (c : Fin 4) :
    (blowUpPlaneChart k c).equiv = blowUpChartEquiv k c :=
  rfl

/-- The coordinate `uₗ` of the chart `c` is the exponent of index `blowUpIdx c l`. -/
theorem blowUpAwayChart_u (c : Fin 4) (l : Fin 2) (m : blowUpMonoid) :
    (blowUpAwayChart c).u l m = m.1 (blowUpIdx c l) :=
  rfl

theorem blowUpGen_val (i : Fin 5) : (blowUpGen i).1 = blowUpGenVec i :=
  rfl

variable (k) in
/-- The monomial `T₀ ^ n_{i₀} T₁ ^ n_{i₁}` of the chart `c` of an exponent vector `n`, where `i₀` and `i₁` are the indices of the coordinates of the chart. -/
def torusMono (c : Fin 4) (n : Fin 4 → ℕ) : PlaneRing k :=
  MvPolynomial.X 0 ^ n (blowUpIdx c 0) * MvPolynomial.X 1 ^ n (blowUpIdx c 1)

theorem torusMono_ne_zero (c : Fin 4) (n : Fin 4 → ℕ) : torusMono k c n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero 0)) (pow_ne_zero _ (MvPolynomial.X_ne_zero 1))

/-- The dehomogenization of the monomial `xᵐ` in the chart `c` is `torusMono k c m`. -/
theorem monomial_expMap_eq_torusMono (c : Fin 4) (m : blowUpMonoid) :
    MvPolynomial.monomial ((blowUpAwayChart c).expMap m) (1 : k) = torusMono k c m.1 := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, AwayChart.expMap_apply,
    AwayChart.expMap_apply]
  rfl

/-- The monomial `torusMono k c n` is not in the prime ideal of a point `y` of the chart `c` in the range of the chart `c'`, when `n ≤ s'` for the vertex `s'` of the chart `c'`. -/
theorem torusMono_notMem {c c' : Fin 4} {y : (affinePlane k).toScheme}
    (hy : blowUpChart k c y ∈ Set.range (blowUpChart k c')) {n : Fin 4 → ℕ}
    (hn : n ≤ blowUpGenVec c'.castSucc) : torusMono k c n ∉ (toPlanePrime y).asIdeal := by
  rw [blowUpChart_mem_range_iff, monomial_expMap_eq_torusMono, blowUpGen_val] at hy
  refine fun h => hy ?_
  have hd : torusMono k c n ∣ torusMono k c (blowUpGenVec c'.castSucc) :=
    mul_dvd_mul (pow_dvd_pow _ (hn _)) (pow_dvd_pow _ (hn _))
  exact Ideal.mem_of_dvd _ hd h

end Charts

/-! ## The transition maps -/

section Transition

variable (k) in
/-- The vertex `s` of the chart `c`, as an element of the Cox ring. -/
abbrev blowUpS (c : Fin 4) : BlowUpRing k :=
  single (blowUpGen c.castSucc) 1

theorem blowUpS_mem (c : Fin 4) : blowUpS k c ∈ blowUpGrading k 1 :=
  (blowUpAwayChart c).single_s_mem

variable (k) in
/-- The ring `R_(s s')` of the open set where the vertices of the charts `c` and `c'` do not vanish. -/
abbrev BlowUpAway2 (c c' : Fin 4) : Type u :=
  Away (blowUpGrading k) (blowUpS k c * blowUpS k c')

instance (c c' : Fin 4) : IsDomain (BlowUpAway2 k c c') := by
  have hne : blowUpS k c * blowUpS k c' ≠ 0 :=
    mul_ne_zero (single_ne_zero.mpr one_ne_zero) (single_ne_zero.mpr one_ne_zero)
  have : IsDomain (Localization.Away (blowUpS k c * blowUpS k c')) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  exact Function.Injective.isDomain (algebraMap (BlowUpAway2 k c c') (Localization.Away _))
    fun a b h => val_injective _ h

variable (k) in
/-- The open immersion of `Spec R_(s s')` into `F₁`. -/
def blowUpι2 (c c' : Fin 4) : Spec (CommRingCat.of (BlowUpAway2 k c c')) ⟶ BlP2 k :=
  Proj.awayι (blowUpGrading k) (blowUpS k c * blowUpS k c')
    (SetLike.mul_mem_graded (blowUpS_mem c) (blowUpS_mem c')) (by norm_num)

instance (c c' : Fin 4) : IsOpenImmersion (blowUpι2 k c c') := by
  unfold blowUpι2
  infer_instance

/-- Let `g : R_(s₀) → R_(s s')` be the restriction map, where `s₀` is the vertex of the chart `c₀`. Then the function field of `F₁` and the function field of the chart `c₀` map to the function field of `Spec R_(s s')` in the same way, and a polynomial `a` goes to the class of `g a`. -/
theorem exists_blowUpChartEquiv_transition (c₀ c c' : Fin 4)
    (g : Away (blowUpGrading k) (blowUpS k c₀) →+* BlowUpAway2 k c c')
    (hg : Spec.map (CommRingCat.ofHom g) ≫
      Proj.awayι (blowUpGrading k) (blowUpS k c₀) (blowUpS_mem c₀) one_pos = blowUpι2 k c c') :
    ∃ e : FF (affinePlane k) ≃+* (Spec (CommRingCat.of (BlowUpAway2 k c c'))).functionField,
      (∀ φ : FF (blowUpPlane k),
        functionFieldEquivOfIsOpenImmersion (blowUpι2 k c c') φ = e (blowUpChartEquiv k c₀ φ)) ∧
      ∀ a : PlaneRing k, e (algebraMap (PlaneRing k) (FF (affinePlane k)) a) =
        (Spec (CommRingCat.of (BlowUpAway2 k c c'))).presheaf.germ ⊤ (genericPoint _) trivial
          ((Scheme.ΓSpecIso (CommRingCat.of (BlowUpAway2 k c c'))).inv.hom
            (g ((blowUpAwayChart c₀).awayEquiv a))) := by
  let φJ : CommRingCat.of (PlaneRing k) ⟶ CommRingCat.of (BlowUpAway2 k c c') :=
    CommRingCat.ofHom (g.comp ((blowUpAwayChart c₀).awayEquiv (k := k)).toRingHom)
  let J : Spec (CommRingCat.of (BlowUpAway2 k c c')) ⟶ (affinePlane k).toScheme := Spec.map φJ
  have hJ : J ≫ blowUpChart k c₀ = blowUpι2 k c c' := by
    rw [← hg]
    change Spec.map φJ ≫ Spec.map (blowUpChartRingIso k c₀).hom ≫ _ = _
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    change g ((blowUpAwayChart c₀).awayEquiv ((blowUpAwayChart c₀).awayEquiv.symm a)) = g a
    rw [RingEquiv.apply_symm_apply]
  have : IsOpenImmersion (J ≫ blowUpChart k c₀) := by
    rw [hJ]
    infer_instance
  have : IsOpenImmersion J := IsOpenImmersion.of_comp J (blowUpChart k c₀)
  refine ⟨functionFieldEquivOfIsOpenImmersion J, fun φ => ?_, fun a => ?_⟩
  · exact (functionFieldEquivOfIsOpenImmersion_congr _ hJ.symm φ).trans
      (functionFieldEquivOfIsOpenImmersion_comp (blowUpChart k c₀) J φ)
  · refine (functionFieldEquivOfIsOpenImmersion_germ_top J
      ((Scheme.ΓSpecIso (CommRingCat.of (PlaneRing k))).inv.hom a)).trans ?_
    congr 1
    exact (congrArg (fun f => f.hom a) (Scheme.ΓSpecIso_inv_naturality φJ)).symm

/-- The monomial `torusMono k c m` is the class of `xᵐ / s` in `R_(s)`, for an exponent vector `m` of degree one. -/
theorem awayEquiv_torusMono (c : Fin 4) {m : blowUpMonoid} (hm : blowUpDeg m = 1) :
    (blowUpAwayChart c).awayEquiv (torusMono k c m.1) =
      Away.mk (blowUpGrading k) (blowUpS_mem c) 1 (single m 1)
        (single_mem_gradeBy_of_eq blowUpDeg (by rw [hm, smul_eq_mul, mul_one]) 1) := by
  rw [← monomial_expMap_eq_torusMono, ← AwayChart.dehomogenize_single, ← AwayChart.awayToMv_mk,
    ← AwayChart.awayEquiv_symm_apply, RingEquiv.apply_symm_apply]
  rfl

/-- Let `m` be an exponent vector of degree one, and let `s` be the vertex of the chart `c`. Then `(xᵐ / s) (s / s') = xᵐ / s'` in the function field, where `s'` is the vertex of the chart `c'`. -/
theorem fn_torusMono_mul (c c' : Fin 4) {m : blowUpMonoid} (hm : blowUpDeg m = 1) :
    (blowUpPlaneChart k c).fn (torusMono k c m.1) *
        (blowUpPlaneChart k c').fn (torusMono k c' (blowUpGenVec c.castSucc)) =
      (blowUpPlaneChart k c').fn (torusMono k c' m.1) := by
  obtain ⟨e, h, hc⟩ := exists_blowUpChartEquiv_transition (k := k) c c c'
    (awayMap (blowUpGrading k) (blowUpS_mem c') rfl)
    (Proj.SpecMap_awayMap_awayι (blowUpGrading k) (f_deg := blowUpS_mem c) (hm := one_pos)
      (g_deg := blowUpS_mem c') (hx := rfl))
  obtain ⟨e', h', hc'⟩ := exists_blowUpChartEquiv_transition (k := k) c' c c'
    (awayMap (blowUpGrading k) (blowUpS_mem c) (mul_comm _ _))
    (Proj.SpecMap_awayMap_awayι (blowUpGrading k) (f_deg := blowUpS_mem c') (hm := one_pos)
      (g_deg := blowUpS_mem c) (hx := mul_comm _ _))
  let F : FF (blowUpPlane k) ≃+* (Spec (CommRingCat.of (BlowUpAway2 k c c'))).functionField :=
    functionFieldEquivOfIsOpenImmersion (blowUpι2 k c c')
  have hF : ∀ a, F ((blowUpPlaneChart k c).fn a) =
      e (algebraMap (PlaneRing k) (FF (affinePlane k)) a) := fun a =>
    (h _).trans (congrArg e (RingEquiv.apply_symm_apply _ _))
  have hF' : ∀ a, F ((blowUpPlaneChart k c').fn a) =
      e' (algebraMap (PlaneRing k) (FF (affinePlane k)) a) := fun a =>
    (h' _).trans (congrArg e' (RingEquiv.apply_symm_apply _ _))
  apply F.injective
  rw [map_mul, hF, hF', hF', hc, hc', hc', ← map_mul, ← map_mul, ← blowUpGen_val, awayEquiv_torusMono c hm,
    awayEquiv_torusMono c' (blowUpDeg_gen c.castSucc), awayEquiv_torusMono c' hm]
  congr 2
  apply val_injective
  simp only [val_mul, awayMap_mk, Away.val_mk, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [Submonoid.coe_mul, OneMemClass.coe_one, pow_one]; ring⟩

end Transition

/-! ## The torus divisors -/

section Torus

/-- The chart of the torus divisor `x`. -/
def blowUpHome : Fin 4 → Fin 4 := ![0, 0, 1, 2]

/-- The index of the coordinate of the torus divisor `x` in its chart. -/
def blowUpHomeL : Fin 4 → Fin 2 := ![0, 1, 1, 0]

variable (k) in
/-- The torus divisor `x = 0` of `F₁`, for the Cox coordinates `a, b, c, e` of index `0, 1, 2, 3`. -/
def blowUpTorusPrime (x : Fin 4) : PrimeDivisor (blowUpPlane k) :=
  blowUpChartDivisor (blowUpHome x) (coordDivisor k (blowUpHomeL x))

/-- The torus divisor `c = 0` is the fibre `F`. -/
theorem blowUpTorusPrime_two : blowUpTorusPrime k 2 = blowUpFibre k :=
  rfl

/-- The torus divisor `e = 0` is the exceptional curve `E`. -/
theorem blowUpTorusPrime_three : blowUpTorusPrime k 3 = blowUpExceptional k :=
  rfl

/-- The torus divisor `x = 0` is in the chart `c` exactly when the vertex of the chart `c` has the exponent `0` at `x`. -/
theorem blowUpTorusPrime_mem_iff (c x : Fin 4) :
    (blowUpTorusPrime k x).1 ∈ Set.range (blowUpChart k c) ↔ blowUpGenVec c.castSucc x = 0 := by
  rw [blowUpTorusPrime, blowUpChartDivisor_coord_mem_iff, blowUpAwayChart_u, blowUpGen_val]
  have h : blowUpIdx (blowUpHome x) (blowUpHomeL x) = x := by
    fin_cases x <;> rfl
  rw [h]

/-- The four torus divisors are distinct. -/
theorem blowUpTorusPrime_injective : Function.Injective (blowUpTorusPrime k) := by
  intro x y h
  have key : ∀ c : Fin 4, blowUpGenVec c.castSucc x = 0 ↔ blowUpGenVec c.castSucc y = 0 :=
    fun c => by rw [← blowUpTorusPrime_mem_iff (k := k), ← blowUpTorusPrime_mem_iff (k := k), h]
  revert key
  fin_cases x <;> fin_cases y <;> decide

/-- The line `Tₗ = 0` of the chart `c` is the torus divisor of index `blowUpIdx c l`. -/
theorem blowUpChartDivisor_coord_eq (c : Fin 4) (l : Fin 2) :
    blowUpChartDivisor c (coordDivisor k l) = blowUpTorusPrime k (blowUpIdx c l) := by
  let other : Fin 4 → Fin 4 := ![2, 1, 0, 0]
  have hc : (blowUpChartDivisor c (coordDivisor k l)).1 ∈
      Set.range (blowUpChart k (blowUpHome (blowUpIdx c l))) := by
    rw [blowUpChartDivisor_coord_mem_iff, blowUpAwayChart_u, blowUpGen_val]
    fin_cases c <;> fin_cases l <;> decide
  have hP : (blowUpChartDivisor c (coordDivisor k l)).1 ∉
      Set.range (blowUpChart k (other (blowUpIdx c l))) := by
    rw [blowUpChartDivisor_coord_mem_iff, blowUpAwayChart_u, blowUpGen_val]
    fin_cases c <;> fin_cases l <;> decide
  obtain ⟨m, hm, hPm⟩ := exists_eq_blowUpChartDivisor_coord hc hP
  rw [hPm, blowUpTorusPrime]
  congr 2
  rw [blowUpAwayChart_u, blowUpGen_val] at hm
  revert hm
  fin_cases c <;> fin_cases l <;> fin_cases m <;> decide

/-- The coefficient of the torus divisor `x` at the prime divisor `Q` of the chart `c`. It is the coefficient of the line `Tₗ = 0` at `Q` when `x` has index `l` in the chart `c`, and `0` when `x` is not a coordinate of the chart `c`. -/
theorem single_blowUpTorusPrime_apply (c : Fin 4) (Q : PrimeDivisor (affinePlane k)) (x : Fin 4) :
    Finsupp.single (blowUpTorusPrime k x) (1 : ℤ) (blowUpChartDivisor c Q) =
      ∑ l : Fin 2, if blowUpIdx c l = x then Finsupp.single (coordDivisor k l) (1 : ℤ) Q else 0 := by
  classical
  have hinj : blowUpIdx c 0 ≠ blowUpIdx c 1 := by
    fin_cases c <;> decide
  by_cases h : blowUpTorusPrime k x = blowUpChartDivisor c Q
  · obtain ⟨l, rfl⟩ : ∃ l, blowUpIdx c l = x := by
      have hm := (blowUpTorusPrime_mem_iff c x).mp (by rw [h]; exact ⟨Q.1, rfl⟩)
      revert hm
      fin_cases c <;> fin_cases x <;> decide
    have hQ : Q = coordDivisor k l :=
      blowUpChartDivisor_injective c (h.symm.trans (blowUpChartDivisor_coord_eq c l).symm)
    subst hQ
    rw [h, Finsupp.single_eq_same, Fin.sum_univ_two]
    fin_cases l
    · simp [hinj.symm]
    · simp [hinj]
  · rw [Finsupp.single_eq_of_ne' h]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    split_ifs with hl
    · refine Finsupp.single_eq_of_ne' fun hQ => h ?_
      rw [← hl, ← hQ, blowUpChartDivisor_coord_eq]
    · rfl

variable (k) in
/-- The torus divisor `T n = ∑ nₓ Dₓ` of an integer vector `n`, where `Dₓ` is the torus divisor `x = 0`. -/
def blowUpTorus (n : Fin 4 → ℤ) : Divisor ℤ (blowUpPlane k) :=
  ∑ x, n x • Finsupp.single (blowUpTorusPrime k x) 1

theorem blowUpTorus_apply (n : Fin 4 → ℤ) (P : PrimeDivisor (blowUpPlane k)) :
    blowUpTorus k n P = ∑ x, n x * Finsupp.single (blowUpTorusPrime k x) 1 P := by
  rw [blowUpTorus, Finsupp.finsetSum_apply]
  rfl

/-- On the chart `c`, the torus divisor `T n` is the divisor of the monomial `torusMono k c n`. -/
theorem ordAt_fn_torusMono (c : Fin 4) (n : Fin 4 → ℕ) (Q : PrimeDivisor (affinePlane k)) :
    ordAt ((blowUpPlaneChart k c).fn (torusMono k c n)) (blowUpChartDivisor c Q) =
      blowUpTorus k (fun x => (n x : ℤ)) (blowUpChartDivisor c Q) := by
  have hX : ∀ l : Fin 2, algebraMap (PlaneRing k) (FF (affinePlane k)) (MvPolynomial.X l) ≠ 0 :=
    fun l => algebraMap_plane_ne_zero (MvPolynomial.X_ne_zero l)
  have hord : ∀ l : Fin 2, ordAt (algebraMap (PlaneRing k) (FF (affinePlane k))
      (MvPolynomial.X l)) Q = Finsupp.single (coordDivisor k l) 1 Q := fun l =>
    ((isDivOn_algebraMap_plane (Q := coordDivisor k l) (p := MvPolynomial.X l) rfl).2 Q
      trivial).symm
  rw [← blowUpPlaneChart_divisor, PlaneChart.ordAt_fn_divisor, torusMono, map_mul, map_pow,
    map_pow, ordAt_mul (pow_ne_zero _ (hX 0)) (pow_ne_zero _ (hX 1)), ← zpow_natCast,
    ← zpow_natCast, ordAt_zpow (hX 0), ordAt_zpow (hX 1), hord, hord, blowUpPlaneChart_divisor,
    blowUpTorus_apply]
  simp_rw [single_blowUpTorusPrime_apply, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm, Fin.sum_univ_two]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Let `m` be an exponent vector of degree one, and let `sⱼ` be the vertex of the chart `j`. Then `T m - T sⱼ` is the divisor of the rational function `xᵐ / x^sⱼ`. -/
theorem isDivOn_torusMono (j : Fin 4) {m : blowUpMonoid} (hm : blowUpDeg m = 1) :
    IsDivOn (blowUpTorus k (fun x => (m.1 x : ℤ)) -
      blowUpTorus k (fun x => (blowUpGenVec j.castSucc x : ℤ)))
      ((blowUpPlaneChart k j).fn (torusMono k j m.1)) Set.univ := by
  refine ⟨(blowUpPlaneChart k j).fn_ne_zero (torusMono_ne_zero j m.1), fun P _ => ?_⟩
  obtain ⟨c, hc⟩ := exists_mem_range_blowUpChart k P.1
  obtain ⟨Q, rfl⟩ := exists_eq_blowUpChartDivisor c hc
  have h := fn_torusMono_mul (k := k) j c hm
  have h1 := (blowUpPlaneChart k j).fn_ne_zero (torusMono_ne_zero j m.1)
  have h2 := (blowUpPlaneChart k c).fn_ne_zero (torusMono_ne_zero c (blowUpGenVec j.castSucc))
  have h3 := congrArg (fun φ => ordAt φ (blowUpChartDivisor c Q)) h
  rw [ordAt_mul h1 h2, ordAt_fn_torusMono, ordAt_fn_torusMono] at h3
  rw [Finsupp.sub_apply, ← h3]
  ring

end Torus

/-! ## Linear equivalences -/

section LinEquiv

/-- The coefficient of `T n` at the torus divisor `x` is `nₓ`. -/
theorem blowUpTorus_apply_prime (n : Fin 4 → ℤ) (x : Fin 4) :
    blowUpTorus k n (blowUpTorusPrime k x) = n x := by
  classical
  rw [blowUpTorus_apply, Finset.sum_eq_single x (fun y _ hy => by
    rw [Finsupp.single_eq_of_ne' fun h => hy (blowUpTorusPrime_injective h), mul_zero])
    (fun h => absurd (Finset.mem_univ x) h), Finsupp.single_eq_same, mul_one]

/-- The torus divisor of an exponent vector is effective. -/
theorem blowUpTorus_nonneg (n : Fin 4 → ℕ) (P : PrimeDivisor (blowUpPlane k)) :
    0 ≤ blowUpTorus k (fun x => (n x : ℤ)) P := by
  classical
  rw [blowUpTorus_apply]
  refine Finset.sum_nonneg fun x _ => mul_nonneg (Int.natCast_nonneg _) ?_
  rw [Finsupp.single_apply]
  split_ifs <;> norm_num

/-- The torus divisor is additive in the exponent vector. -/
theorem blowUpTorus_add (n m : Fin 4 → ℤ) :
    blowUpTorus k (n + m) = blowUpTorus k n + blowUpTorus k m := by
  simp only [blowUpTorus, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- The torus divisor commutes with integer multiples of the exponent vector. -/
theorem blowUpTorus_zsmul (a : ℤ) (n : Fin 4 → ℤ) :
    blowUpTorus k (a • n) = a • blowUpTorus k n := by
  simp only [blowUpTorus, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- The torus divisor of a basis vector is the torus prime divisor. -/
theorem blowUpTorus_piSingle (x : Fin 4) :
    blowUpTorus k (Pi.single x 1) = Finsupp.single (blowUpTorusPrime k x) 1 := by
  classical
  simp only [blowUpTorus, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The torus divisor `T s₀` of the vertex `s₀ = c² e` of the chart `0` is `E + 2 F`. -/
theorem blowUpTorus_gen_zero :
    blowUpTorus k (fun x => (blowUpGenVec 0 x : ℤ)) =
      Finsupp.single (blowUpExceptional k) 1 + (2 : ℤ) • Finsupp.single (blowUpFibre k) 1 := by
  have h : (fun x => (blowUpGenVec 0 x : ℤ)) = Pi.single 3 1 + (2 : ℤ) • Pi.single 2 1 := by
    funext x
    fin_cases x <;> rfl
  rw [h, blowUpTorus_add, blowUpTorus_zsmul, blowUpTorus_piSingle, blowUpTorus_piSingle,
    blowUpTorusPrime_two, blowUpTorusPrime_three]

/-- Let `sᵢ` and `sⱼ` be the vertices of the charts `i` and `j`. Then `T sᵢ - T sⱼ` is principal. -/
theorem isPrincipal_blowUpTorus_gen_sub (i j : Fin 4) :
    IsPrincipal (blowUpTorus k (fun x => (blowUpGenVec i.castSucc x : ℤ)) -
      blowUpTorus k (fun x => (blowUpGenVec j.castSucc x : ℤ))) := by
  have h := isDivOn_torusMono (k := k) j (blowUpDeg_gen i.castSucc)
  rw [blowUpGen_val] at h
  exact ⟨_, h⟩

/-- The torus divisors `b = 0` and `c = 0` are linearly equivalent: their difference is the divisor of `b / c`. -/
theorem isPrincipal_blowUpTorusPrime_one_sub :
    IsPrincipal (Finsupp.single (blowUpTorusPrime k 1) 1 - Finsupp.single (blowUpFibre k) 1) := by
  have h : (fun x => (blowUpGenVec (3 : Fin 4).castSucc x : ℤ)) =
      (fun x => (blowUpGenVec (2 : Fin 4).castSucc x : ℤ)) + (Pi.single 1 1 - Pi.single 2 1) := by
    funext x
    fin_cases x <;> rfl
  have hs : ∀ n m : Fin 4 → ℤ, blowUpTorus k (n - m) = blowUpTorus k n - blowUpTorus k m :=
    fun n m => by simp only [blowUpTorus, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have h' := isPrincipal_blowUpTorus_gen_sub (k := k) 3 2
  rwa [h, blowUpTorus_add, add_sub_cancel_left, hs, blowUpTorus_piSingle, blowUpTorus_piSingle,
    blowUpTorusPrime_two] at h'

end LinEquiv

/-! ## Ampleness -/

section Ample

/-- A point `y` of `F₁` is in the range of the chart `i` exactly when no torus divisor with a positive exponent in the vertex `sᵢ` specializes to `y`. -/
theorem mem_range_blowUpChart_iff_forall (i : Fin 4) (y : (blowUpPlane k).toScheme) :
    y ∈ Set.range (blowUpChart k i) ↔ ∀ P : PrimeDivisor (blowUpPlane k), P.1 ⤳ y →
      blowUpTorus k (fun x => (blowUpGenVec i.castSucc x : ℤ)) P = 0 := by
  classical
  refine ⟨fun hy P hP => ?_, fun h => ?_⟩
  · rw [blowUpTorus_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : blowUpTorusPrime k x = P
    · have hm : (blowUpTorusPrime k x).1 ∈ Set.range (blowUpChart k i) := by
        rw [hx]
        exact hP.mem_open (blowUpChart k i).opensRange.isOpen hy
      rw [(blowUpTorusPrime_mem_iff i x).mp hm, Nat.cast_zero, zero_mul]
    · rw [Finsupp.single_eq_of_ne' hx, mul_zero]
  · by_contra hy
    obtain ⟨c, y', rfl⟩ := exists_mem_range_blowUpChart k y
    have hy' : blowUpChart k c y' ∉ Set.range (blowUpChart k i) := hy
    rw [blowUpChart_mem_range_iff, not_not] at hy'
    clear hy
    have := (toPlanePrime y').isPrime
    obtain ⟨l, hl, hX⟩ := MvPolynomial.exists_X_mem_of_monomial_mem hy'
    have hle : (toPlanePrime (coordDivisor k l).1).asIdeal ≤ (toPlanePrime y').asIdeal := by
      change Ideal.span {MvPolynomial.X l} ≤ _
      rw [Ideal.span_singleton_le_iff_mem]
      exact hX
    have hsp : (blowUpChartDivisor c (coordDivisor k l)).1 ⤳ blowUpChart k c y' :=
      ((PrimeSpectrum.le_iff_specializes (toPlanePrime (coordDivisor k l).1)
        (toPlanePrime y')).mp hle).map (blowUpChart k c).continuous
    have h0 := h _ hsp
    rw [blowUpChartDivisor_coord_eq, blowUpTorus_apply_prime, Nat.cast_eq_zero] at h0
    rw [AwayChart.expMap_apply, blowUpAwayChart_u, blowUpGen_val] at hl
    exact hl h0

/-- The divisor `T s₀ = E + 2 F` is ample relative to the structure morphism `F₁ → Spec k`. Near a point of the chart `i`, the section `xˢⁱ / xˢ⁰` of `T s₀` has the divisor `T sᵢ`, and its nonvanishing locus is the chart `i`. -/
theorem isRelAmple_blowUpTorus :
    IsRelAmple (blowUpTorus k (fun x => (blowUpGenVec 0 x : ℤ))) (blowUpPlane k).str := by
  have : IsAffine (affinePlane k).toScheme :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (PlaneRing k))))
  refine ⟨isCartier_blowUpPlane _, fun V _ => ⟨isCartier_blowUpPlane _, fun x hx => ?_⟩⟩
  have hW : ∀ y, y ∈ (blowUpPlane k).str ⁻¹ᵁ V := fun y => by
    change (blowUpPlane k).str y ∈ V
    rw [Subsingleton.elim ((blowUpPlane k).str y) ((blowUpPlane k).str x)]
    exact hx
  obtain ⟨i, hi⟩ := exists_mem_range_blowUpChart k x
  have hN : nonvanishing (blowUpTorus k (fun x => (blowUpGenVec i.castSucc x : ℤ)))
      ((blowUpPlane k).str ⁻¹ᵁ V) = Set.range (blowUpChart k i) := by
    ext y
    exact (and_iff_right (hW y)).trans (mem_range_blowUpChart_iff_forall i y).symm
  have hφ := isDivOn_torusMono (k := k) 0 (blowUpDeg_gen i.castSucc)
  rw [blowUpGen_val] at hφ
  refine ⟨1, one_pos, (blowUpPlaneChart k 0).fn (torusMono k 0 (blowUpGenVec i.castSucc)),
    blowUpTorus k (fun x => (blowUpGenVec i.castSucc x : ℤ)), ?_,
    fun P _ => blowUpTorus_nonneg _ P, ?_, (blowUpChart k i).opensRange,
    isAffineOpen_opensRange _, ?_⟩
  · rw [Nat.cast_one, one_smul]
    exact hφ.mono (Set.subset_univ _)
  · rw [hN]
    exact hi
  · rw [hN]
    rfl

/-- The blow-up `F₁` of `ℙ²` at a point is projective. -/
theorem isProjective_blowUpPlane : IsProjective (blowUpPlane k) :=
  ⟨isProper_blowUpPlane k, _, isRelAmple_blowUpTorus⟩

end Ample

end MinimalModel
