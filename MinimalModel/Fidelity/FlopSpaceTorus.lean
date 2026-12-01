/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.AffineSpaceDivisors
import MinimalModel.Fidelity.FlopSpaceChart
import MinimalModel.ForMathlib.MvPolynomialMonomial

/-!
# The torus divisors of the small resolution of the projective quadric cone

This file studies the five torus divisors of the small resolution `X` of the projective quadric cone (`MinimalModel.flopSpace`), through the six charts `𝔸³` of `MinimalModel/Fidelity/FlopSpaceChart.lean`, and shows that `X` is projective. The method is the method of `MinimalModel/Fidelity/BlowUpPlaneTorus.lean` for the blow-up `F₁` of `ℙ²`.

* Let `Uᵢ` be the open set where the lattice point `i` of the polytope `P` does not vanish (`MinimalModel.flopOpen`). For a vertex `c`, the open set `U_c` is the range of the chart `c`.
* The torus divisors `Dₓ` are the five facets of `P` (`MinimalModel.flopTorusPrime`). Each coordinate plane of each chart is a torus divisor (`MinimalModel.flopChartDivisor_coord_eq`).
* A vector `n` gives the divisor `T n = ∑ nₓ Dₓ` (`MinimalModel.flopTorus`). On the chart `c`, it is the divisor of the monomial with the exponents of `n` at the three coordinates of the chart (`MinimalModel.ordAt_fn_flopMono`). Let `m` be an exponent vector of degree one. Then `T m - T s_c` is the divisor of the rational function `xᵐ / x^s_c`, where `s_c` is the vertex of the chart `c` (`MinimalModel.isDivOn_flopMono`).
* A point `y` is in the chart `c` exactly when no torus divisor through `y` has a positive coefficient in `T s_c` (`MinimalModel.mem_flopOpen_iff_forall`).
* The divisor `T s₀ = 2 D₃ + D₄` of the vertex `(0, 0, 0)` is ample (`MinimalModel.isRelAmple_flopTorus`), so `X` is projective (`MinimalModel.isProjective_flopSpace`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order HomogeneousLocalization AddMonoidAlgebra

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The charts and the prime divisors -/

section Charts

variable (k) in
/-- The open set `Uᵢ` of `X` where the lattice point `i` of `P` does not vanish. -/
def flopOpen (i : Fin 8) : (FlopX k).Opens :=
  Proj.basicOpen (flopGrading k) (single (flopGen i) (1 : k))

/-- The range of the chart at the vertex `c` is `U_c`. -/
theorem mem_range_flopChart_iff (c : Fin 6) (x : FlopX k) :
    x ∈ Set.range (flopChart k c) ↔ x ∈ flopOpen k (flopVertex c) := by
  change x ∈ ((flopChart k c).opensRange : Set (FlopX k)) ↔ _
  rw [opensRange_flopChart]
  rfl

/-- The six open sets `U_c` of the vertices cover `X`. -/
theorem exists_mem_flopOpen (x : FlopX k) : ∃ c, x ∈ flopOpen k (flopVertex c) := by
  obtain ⟨c, hc⟩ := exists_mem_range_flopChart k x
  exact ⟨c, (mem_range_flopChart_iff c x).mp hc⟩

/-- The open set `U_c` of a vertex is affine: it is the range of the chart `c`. -/
theorem isAffineOpen_flopOpen (c : Fin 6) : IsAffineOpen (flopOpen k (flopVertex c)) := by
  have : IsAffine (affineSpace k 3).toScheme :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (SpaceRing k 3))))
  rw [flopOpen, ← opensRange_flopChart]
  exact isAffineOpen_opensRange _

/-- The preimage of `Uᵢ` under the chart `c` is the open set where the monomial `∏ Tₗ ^ (uₗ gᵢ)` does not vanish. -/
theorem flopChart_preimage_basicOpen (c : Fin 6) (i : Fin 8) :
    flopChart k c ⁻¹ᵁ flopOpen k i =
      PrimeSpectrum.basicOpen ((flopAwayChart c).dehomogenize (single (flopGen i) (1 : k))) := by
  change flopChartSpec k c ⁻¹ᵁ _ = _
  rw [flopChartSpec, Scheme.Hom.comp_preimage, flopOpen,
    Proj.awayι_preimage_basicOpen (flopGrading k) (flopAwayChart c).single_s_mem one_pos
      (single_flopGen_mem k i) one_pos, SpecMap_preimage_basicOpen]
  congr 1
  change ((flopAwayChart c).awayEquiv (k := k)).symm _ = _
  rw [AwayChart.awayEquiv_symm_apply, AwayChart.awayToMv_mk, pow_one]

/-- A point of the chart `c` is in `Uᵢ` exactly when the monomial `∏ Tₗ ^ (uₗ gᵢ)` is not in its prime ideal. -/
theorem flopChart_mem_iff (c : Fin 6) (i : Fin 8) (y : (affineSpace k 3).toScheme) :
    flopChart k c y ∈ flopOpen k i ↔
      MvPolynomial.monomial ((flopAwayChart c).expMap (flopGen i)) (1 : k) ∉
        (AffSpace.toPrime y).asIdeal := by
  change y ∈ flopChart k c ⁻¹ᵁ flopOpen k i ↔ _
  rw [flopChart_preimage_basicOpen, AwayChart.dehomogenize_single]
  rfl

/-- Let `y` be a point of the chart `c` that is not in `Uᵢ`. Then a coordinate plane `Tₗ = 0` of the chart `c`, where the lattice point `i` has a positive exponent `uₗ`, specializes to `y`. -/
theorem exists_specializes_flopChartDivisor_coord {c : Fin 6} {i : Fin 8}
    {y : (affineSpace k 3).toScheme} (hy : flopChart k c y ∉ flopOpen k i) :
    ∃ l, flopGenVec i (flopIdx c l) ≠ 0 ∧
      ((flopSpaceChart k c).divisor (AffSpace.coordDivisor k 3 l)).1 ⤳ flopChart k c y := by
  rw [flopChart_mem_iff, not_not] at hy
  have := (AffSpace.toPrime y).isPrime
  obtain ⟨l, hl, hX⟩ := MvPolynomial.exists_X_mem_of_monomial_mem hy
  refine ⟨l, fun h0 => hl ?_, ?_⟩
  · rw [AwayChart.expMap_apply]
    exact h0
  have hle : (AffSpace.toPrime (AffSpace.coordDivisor k 3 l).1).asIdeal ≤
      (AffSpace.toPrime y).asIdeal := by
    change Ideal.span {MvPolynomial.X l} ≤ _
    rw [Ideal.span_singleton_le_iff_mem]
    exact hX
  exact ((PrimeSpectrum.le_iff_specializes (AffSpace.toPrime (AffSpace.coordDivisor k 3 l).1)
    (AffSpace.toPrime y)).mp hle).map (flopChart k c).continuous

/-- Let `P` be a prime divisor in the chart `c` and not in `Uᵢ`. Then `P` is a coordinate plane `Tₗ = 0` of the chart `c`, where the lattice point `i` has a positive exponent `uₗ`. -/
theorem exists_eq_flopChartDivisor_coord {c : Fin 6} {i : Fin 8} {P : PrimeDivisor (flopSpace k)}
    (hc : P.1 ∈ Set.range (flopChart k c)) (hP : P.1 ∉ flopOpen k i) :
    ∃ l, flopGenVec i (flopIdx c l) ≠ 0 ∧
      P = (flopSpaceChart k c).divisor (AffSpace.coordDivisor k 3 l) := by
  obtain ⟨Q, rfl⟩ := (flopSpaceChart k c).exists_eq_divisor hc
  obtain ⟨l, hl, hsp⟩ := exists_specializes_flopChartDivisor_coord (y := Q.1) hP
  exact ⟨l, hl, (PrimeDivisor.eq_of_specializes hsp).symm⟩

/-- The coordinate plane `Tₗ = 0` of the chart `c` is in `Uᵢ` exactly when the lattice point `i` has the exponent `uₗ = 0`. -/
theorem flopChartDivisor_coord_mem_iff (c : Fin 6) (l : Fin 3) (i : Fin 8) :
    ((flopSpaceChart k c).divisor (AffSpace.coordDivisor k 3 l)).1 ∈ flopOpen k i ↔
      flopGenVec i (flopIdx c l) = 0 := by
  change flopChart k c (AffSpace.coordDivisor k 3 l).1 ∈ _ ↔ _
  rw [flopChart_mem_iff]
  change _ ∉ Ideal.span {MvPolynomial.X l} ↔ _
  rw [MvPolynomial.monomial_mem_span_X_iff, not_not, AwayChart.expMap_apply]
  rfl

end Charts

/-! ## The torus divisors -/

section Torus

/-- The chart of the torus divisor `x`. -/
def flopHome : Fin 5 → Fin 6 := ![0, 0, 0, 1, 2]

/-- The index of the coordinate of the torus divisor `x` in its chart. -/
def flopHomeL : Fin 5 → Fin 3 := ![0, 1, 2, 2, 2]

/-- A vertex of `P` off the facet `x`, with a positive exponent at `x` only among the coordinates of the chart of `x`. -/
def flopOther : Fin 5 → Fin 8 := ![4, 1, 2, 0, 0]

variable (k) in
/-- The torus divisor `Dₓ` of `X`, the facet `x` of `P`. The facets `0`, `1`, `2`, `3` and `4` are `z = 0`, `x = 0`, `y = 0`, `x + z = 2` and `y + z = 1`. -/
def flopTorusPrime (x : Fin 5) : PrimeDivisor (flopSpace k) :=
  (flopSpaceChart k (flopHome x)).divisor (AffSpace.coordDivisor k 3 (flopHomeL x))

/-- The torus divisor `Dₓ` is in `Uᵢ` exactly when the lattice point `i` is on the facet `x`. -/
theorem flopTorusPrime_mem_iff (i : Fin 8) (x : Fin 5) :
    (flopTorusPrime k x).1 ∈ flopOpen k i ↔ flopGenVec i x = 0 := by
  rw [flopTorusPrime, flopChartDivisor_coord_mem_iff]
  have h : flopIdx (flopHome x) (flopHomeL x) = x := by
    fin_cases x <;> rfl
  rw [h]

/-- The five torus divisors are distinct. -/
theorem flopTorusPrime_injective : Function.Injective (flopTorusPrime k) := by
  intro x y h
  have key : ∀ i : Fin 8, flopGenVec i x = 0 ↔ flopGenVec i y = 0 :=
    fun i => by rw [← flopTorusPrime_mem_iff (k := k), ← flopTorusPrime_mem_iff (k := k), h]
  revert key
  fin_cases x <;> fin_cases y <;> decide

/-- The coordinate plane `Tₗ = 0` of the chart `c` is the torus divisor of index `flopIdx c l`. -/
theorem flopChartDivisor_coord_eq (c : Fin 6) (l : Fin 3) :
    (flopSpaceChart k c).divisor (AffSpace.coordDivisor k 3 l) = flopTorusPrime k (flopIdx c l) := by
  have hc : ((flopSpaceChart k c).divisor (AffSpace.coordDivisor k 3 l)).1 ∈
      Set.range (flopChart k (flopHome (flopIdx c l))) := by
    refine (mem_range_flopChart_iff _ _).mpr ((flopChartDivisor_coord_mem_iff _ _ _).mpr ?_)
    fin_cases c <;> fin_cases l <;> decide
  have hP : ((flopSpaceChart k c).divisor (AffSpace.coordDivisor k 3 l)).1 ∉
      flopOpen k (flopOther (flopIdx c l)) := by
    rw [flopChartDivisor_coord_mem_iff]
    fin_cases c <;> fin_cases l <;> decide
  obtain ⟨m, hm, hPm⟩ := exists_eq_flopChartDivisor_coord hc hP
  rw [hPm, flopTorusPrime]
  congr 2
  revert hm
  fin_cases c <;> fin_cases l <;> fin_cases m <;> decide

/-- Let `y` be a point of the chart `c` that is not in `Uᵢ`. Then a torus divisor `Dₓ` with a positive exponent at `x` of the lattice point `i` specializes to `y`. -/
theorem exists_specializes_flopTorusPrime {c : Fin 6} {i : Fin 8} {y : FlopX k}
    (hc : y ∈ Set.range (flopChart k c)) (hy : y ∉ flopOpen k i) :
    ∃ l, flopGenVec i (flopIdx c l) ≠ 0 ∧ (flopTorusPrime k (flopIdx c l)).1 ⤳ y := by
  obtain ⟨y, rfl⟩ := hc
  obtain ⟨l, hl, hsp⟩ := exists_specializes_flopChartDivisor_coord hy
  rw [flopChartDivisor_coord_eq] at hsp
  exact ⟨l, hl, hsp⟩

/-- The coefficient of the torus divisor `x` at the prime divisor `Q` of the chart `c`. It is the coefficient of the plane `Tₗ = 0` at `Q` when `x` has index `l` in the chart `c`, and `0` when `x` is not a coordinate of the chart `c`. -/
theorem single_flopTorusPrime_apply (c : Fin 6) (Q : PrimeDivisor (affineSpace k 3)) (x : Fin 5) :
    Finsupp.single (flopTorusPrime k x) (1 : ℤ) ((flopSpaceChart k c).divisor Q) =
      ∑ l : Fin 3, if flopIdx c l = x then
        Finsupp.single (AffSpace.coordDivisor k 3 l) (1 : ℤ) Q else 0 := by
  classical
  have hinj : Function.Injective (flopIdx c) := by
    fin_cases c <;> decide
  by_cases h : flopTorusPrime k x = (flopSpaceChart k c).divisor Q
  · obtain ⟨l, rfl⟩ : ∃ l, flopIdx c l = x := by
      have hm := (flopTorusPrime_mem_iff (flopVertex c) x).mp (by
        rw [h]
        exact (mem_range_flopChart_iff c _).mp ⟨Q.1, rfl⟩)
      revert hm
      fin_cases c <;> fin_cases x <;> decide
    have hQ : Q = AffSpace.coordDivisor k 3 l :=
      (flopSpaceChart k c).divisor_injective (h.symm.trans (flopChartDivisor_coord_eq c l).symm)
    subst hQ
    rw [h, Finsupp.single_eq_same, Finset.sum_eq_single l
      (fun l' _ hl' => by rw [if_neg fun h' => hl' (hinj h')])
      (fun h' => absurd (Finset.mem_univ l) h'), if_pos rfl, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne' h]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    split_ifs with hl
    · refine Finsupp.single_eq_of_ne' fun hQ => h ?_
      rw [← hl, ← hQ, flopChartDivisor_coord_eq]
    · rfl

variable (k) in
/-- The torus divisor `T n = ∑ nₓ Dₓ` of an integer vector `n`. -/
def flopTorus (n : Fin 5 → ℤ) : Divisor ℤ (flopSpace k) :=
  ∑ x, n x • Finsupp.single (flopTorusPrime k x) 1

theorem flopTorus_apply (n : Fin 5 → ℤ) (P : PrimeDivisor (flopSpace k)) :
    flopTorus k n P = ∑ x, n x * Finsupp.single (flopTorusPrime k x) 1 P := by
  rw [flopTorus, Finsupp.finsetSum_apply]
  rfl

/-- The coefficient of `T n` at the torus divisor `x` is `nₓ`. -/
theorem flopTorus_apply_prime (n : Fin 5 → ℤ) (x : Fin 5) :
    flopTorus k n (flopTorusPrime k x) = n x := by
  classical
  rw [flopTorus_apply, Finset.sum_eq_single x (fun y _ hy => by
    rw [Finsupp.single_eq_of_ne' fun h => hy (flopTorusPrime_injective h), mul_zero])
    (fun h => absurd (Finset.mem_univ x) h), Finsupp.single_eq_same, mul_one]

/-- The torus divisor of an exponent vector is effective. -/
theorem flopTorus_nonneg (n : Fin 5 → ℕ) (P : PrimeDivisor (flopSpace k)) :
    0 ≤ flopTorus k (fun x => (n x : ℤ)) P := by
  classical
  rw [flopTorus_apply]
  refine Finset.sum_nonneg fun x _ => mul_nonneg (Int.natCast_nonneg _) ?_
  rw [Finsupp.single_apply]
  split_ifs <;> norm_num

/-- The torus divisor `T gᵢ` of the lattice point `i` vanishes on `Uᵢ`. -/
theorem flopTorus_gen_eq_zero (i : Fin 8) {P : PrimeDivisor (flopSpace k)}
    (hP : P.1 ∈ flopOpen k i) : flopTorus k (fun x => (flopGenVec i x : ℤ)) P = 0 := by
  classical
  rw [flopTorus_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : flopTorusPrime k x = P
  · have hm : (flopTorusPrime k x).1 ∈ flopOpen k i := by
      rw [hx]
      exact hP
    rw [(flopTorusPrime_mem_iff i x).mp hm, Nat.cast_zero, zero_mul]
  · rw [Finsupp.single_eq_of_ne' hx, mul_zero]

end Torus

/-! ## The monomials and the transition maps -/

section Transition

variable (k) in
/-- The monomial `T₀ ^ n_{i₀} T₁ ^ n_{i₁} T₂ ^ n_{i₂}` of the chart `c` of an exponent vector `n`, where `i₀`, `i₁` and `i₂` are the indices of the coordinates of the chart. -/
def flopMono (c : Fin 6) (n : Fin 5 → ℕ) : SpaceRing k 3 :=
  MvPolynomial.X 0 ^ n (flopIdx c 0) * MvPolynomial.X 1 ^ n (flopIdx c 1) *
    MvPolynomial.X 2 ^ n (flopIdx c 2)

theorem flopMono_ne_zero (c : Fin 6) (n : Fin 5 → ℕ) : flopMono k c n ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero 0))
    (pow_ne_zero _ (MvPolynomial.X_ne_zero 1))) (pow_ne_zero _ (MvPolynomial.X_ne_zero 2))

/-- The dehomogenization of the monomial `xᵐ` in the chart `c` is `flopMono k c m`. -/
theorem monomial_expMap_eq_flopMono (c : Fin 6) (m : flopMonoid) :
    MvPolynomial.monomial ((flopAwayChart c).expMap m) (1 : k) = flopMono k c m.1 := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, AwayChart.expMap_apply,
    AwayChart.expMap_apply, AwayChart.expMap_apply]
  rfl

/-- On the chart `c`, the torus divisor `T n` is the divisor of the monomial `flopMono k c n`. -/
theorem ordAt_fn_flopMono (c : Fin 6) (n : Fin 5 → ℕ) (Q : PrimeDivisor (affineSpace k 3)) :
    ordAt ((flopSpaceChart k c).fn (flopMono k c n)) ((flopSpaceChart k c).divisor Q) =
      flopTorus k (fun x => (n x : ℤ)) ((flopSpaceChart k c).divisor Q) := by
  have hX : ∀ l : Fin 3,
      algebraMap (SpaceRing k 3) (FF (affineSpace k 3)) (MvPolynomial.X l) ≠ 0 :=
    fun l => AffSpace.algebraMap_ne_zero (MvPolynomial.X_ne_zero l)
  have hord : ∀ l : Fin 3, ordAt (algebraMap (SpaceRing k 3) (FF (affineSpace k 3))
      (MvPolynomial.X l)) Q = Finsupp.single (AffSpace.coordDivisor k 3 l) 1 Q := fun l =>
    ((AffSpace.isDivOn_algebraMap (Q := AffSpace.coordDivisor k 3 l) (p := MvPolynomial.X l)
      rfl).2 Q trivial).symm
  rw [SpaceChart.ordAt_fn_divisor, flopMono, map_mul, map_mul, map_pow, map_pow, map_pow,
    ordAt_mul (mul_ne_zero (pow_ne_zero _ (hX 0)) (pow_ne_zero _ (hX 1))) (pow_ne_zero _ (hX 2)),
    ordAt_mul (pow_ne_zero _ (hX 0)) (pow_ne_zero _ (hX 1)), ← zpow_natCast, ← zpow_natCast,
    ← zpow_natCast, ordAt_zpow (hX 0), ordAt_zpow (hX 1), ordAt_zpow (hX 2), hord, hord, hord,
    flopTorus_apply]
  simp_rw [single_flopTorusPrime_apply, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm, Fin.sum_univ_three]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable (k) in
/-- The vertex `s` of the chart `c`, as an element of `R`. -/
abbrev flopS (c : Fin 6) : FlopRing k :=
  single (flopGen (flopVertex c)) 1

theorem flopS_mem (c : Fin 6) : flopS k c ∈ flopGrading k 1 :=
  (flopAwayChart c).single_s_mem

variable (k) in
/-- The ring `R_(s s')` of the open set where the vertices of the charts `c` and `c'` do not vanish. -/
abbrev FlopAway2 (c c' : Fin 6) : Type u :=
  Away (flopGrading k) (flopS k c * flopS k c')

instance (c c' : Fin 6) : IsDomain (FlopAway2 k c c') := by
  have hne : flopS k c * flopS k c' ≠ 0 :=
    mul_ne_zero (single_ne_zero.mpr one_ne_zero) (single_ne_zero.mpr one_ne_zero)
  have : IsDomain (Localization.Away (flopS k c * flopS k c')) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  exact Function.Injective.isDomain (algebraMap (FlopAway2 k c c') (Localization.Away _))
    fun a b h => val_injective _ h

variable (k) in
/-- The open immersion of `Spec R_(s s')` into `X`. -/
def flopι2 (c c' : Fin 6) : Spec (CommRingCat.of (FlopAway2 k c c')) ⟶ FlopX k :=
  Proj.awayι (flopGrading k) (flopS k c * flopS k c')
    (SetLike.mul_mem_graded (flopS_mem c) (flopS_mem c')) (by norm_num)

instance (c c' : Fin 6) : IsOpenImmersion (flopι2 k c c') := by
  unfold flopι2
  infer_instance

/-- Let `g : R_(s₀) → R_(s s')` be the restriction map, where `s₀` is the vertex of the chart `c₀`. Then the function field of `X` and the function field of the chart `c₀` map to the function field of `Spec R_(s s')` in the same way, and a polynomial `a` goes to the class of `g a`. -/
theorem exists_flopChartEquiv_transition (c₀ c c' : Fin 6)
    (g : Away (flopGrading k) (flopS k c₀) →+* FlopAway2 k c c')
    (hg : Spec.map (CommRingCat.ofHom g) ≫
      Proj.awayι (flopGrading k) (flopS k c₀) (flopS_mem c₀) one_pos = flopι2 k c c') :
    ∃ e : FF (affineSpace k 3) ≃+* (Spec (CommRingCat.of (FlopAway2 k c c'))).functionField,
      (∀ φ : FF (flopSpace k), functionFieldEquivOfIsOpenImmersion (flopι2 k c c') φ =
        e ((flopSpaceChart k c₀).equiv φ)) ∧
      ∀ a : SpaceRing k 3, e (algebraMap (SpaceRing k 3) (FF (affineSpace k 3)) a) =
        (Spec (CommRingCat.of (FlopAway2 k c c'))).presheaf.germ ⊤ (genericPoint _) trivial
          ((Scheme.ΓSpecIso (CommRingCat.of (FlopAway2 k c c'))).inv.hom
            (g ((flopAwayChart c₀).awayEquiv a))) := by
  let φJ : CommRingCat.of (SpaceRing k 3) ⟶ CommRingCat.of (FlopAway2 k c c') :=
    CommRingCat.ofHom (g.comp ((flopAwayChart c₀).awayEquiv (k := k)).toRingHom)
  let J : Spec (CommRingCat.of (FlopAway2 k c c')) ⟶ (affineSpace k 3).toScheme := Spec.map φJ
  have hJ : J ≫ flopChart k c₀ = flopι2 k c c' := by
    rw [← hg]
    change Spec.map φJ ≫ Spec.map (flopChartRingIso k c₀).hom ≫ _ = _
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    change g ((flopAwayChart c₀).awayEquiv ((flopAwayChart c₀).awayEquiv.symm a)) = g a
    rw [RingEquiv.apply_symm_apply]
  have : IsOpenImmersion (J ≫ flopChart k c₀) := by
    rw [hJ]
    infer_instance
  have : IsOpenImmersion J := IsOpenImmersion.of_comp J (flopChart k c₀)
  refine ⟨functionFieldEquivOfIsOpenImmersion J, fun φ => ?_, fun a => ?_⟩
  · exact (functionFieldEquivOfIsOpenImmersion_congr _ hJ.symm φ).trans
      (functionFieldEquivOfIsOpenImmersion_comp (flopChart k c₀) J φ)
  · refine (functionFieldEquivOfIsOpenImmersion_germ_top J
      ((Scheme.ΓSpecIso (CommRingCat.of (SpaceRing k 3))).inv.hom a)).trans ?_
    congr 1
    exact (congrArg (fun f => f.hom a) (Scheme.ΓSpecIso_inv_naturality φJ)).symm

/-- The monomial `flopMono k c m` is the class of `xᵐ / s` in `R_(s)`, for an exponent vector `m` of degree one. -/
theorem awayEquiv_flopMono (c : Fin 6) {m : flopMonoid} (hm : flopDeg m = 1) :
    (flopAwayChart c).awayEquiv (flopMono k c m.1) =
      Away.mk (flopGrading k) (flopS_mem c) 1 (single m 1)
        (single_mem_gradeBy_of_eq flopDeg (by rw [hm, smul_eq_mul, mul_one]) 1) := by
  rw [← monomial_expMap_eq_flopMono, ← AwayChart.dehomogenize_single, ← AwayChart.awayToMv_mk,
    ← AwayChart.awayEquiv_symm_apply, RingEquiv.apply_symm_apply]
  rfl

/-- Let `m` be an exponent vector of degree one, and let `s` be the vertex of the chart `c`. Then `(xᵐ / s) (s / s') = xᵐ / s'` in the function field, where `s'` is the vertex of the chart `c'`. -/
theorem fn_flopMono_mul (c c' : Fin 6) {m : flopMonoid} (hm : flopDeg m = 1) :
    (flopSpaceChart k c).fn (flopMono k c m.1) *
        (flopSpaceChart k c').fn (flopMono k c' (flopGenVec (flopVertex c))) =
      (flopSpaceChart k c').fn (flopMono k c' m.1) := by
  obtain ⟨e, h, hc⟩ := exists_flopChartEquiv_transition (k := k) c c c'
    (awayMap (flopGrading k) (flopS_mem c') rfl)
    (Proj.SpecMap_awayMap_awayι (flopGrading k) (f_deg := flopS_mem c) (hm := one_pos)
      (g_deg := flopS_mem c') (hx := rfl))
  obtain ⟨e', h', hc'⟩ := exists_flopChartEquiv_transition (k := k) c' c c'
    (awayMap (flopGrading k) (flopS_mem c) (mul_comm _ _))
    (Proj.SpecMap_awayMap_awayι (flopGrading k) (f_deg := flopS_mem c') (hm := one_pos)
      (g_deg := flopS_mem c) (hx := mul_comm _ _))
  let F : FF (flopSpace k) ≃+* (Spec (CommRingCat.of (FlopAway2 k c c'))).functionField :=
    functionFieldEquivOfIsOpenImmersion (flopι2 k c c')
  have hF : ∀ a, F ((flopSpaceChart k c).fn a) =
      e (algebraMap (SpaceRing k 3) (FF (affineSpace k 3)) a) := fun a =>
    (h _).trans (congrArg e ((flopSpaceChart k c).equiv_fn a))
  have hF' : ∀ a, F ((flopSpaceChart k c').fn a) =
      e' (algebraMap (SpaceRing k 3) (FF (affineSpace k 3)) a) := fun a =>
    (h' _).trans (congrArg e' ((flopSpaceChart k c').equiv_fn a))
  apply F.injective
  rw [map_mul, hF, hF', hF', hc, hc', hc', ← map_mul, ← map_mul, ← flopGen_val,
    awayEquiv_flopMono c hm, awayEquiv_flopMono c' (flopDeg_gen (flopVertex c)),
    awayEquiv_flopMono c' hm]
  congr 2
  apply val_injective
  simp only [val_mul, awayMap_mk, Away.val_mk, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [Submonoid.coe_mul, OneMemClass.coe_one, pow_one]; ring⟩

/-- Let `m` be an exponent vector of degree one, and let `s_j` be the vertex of the chart `j`. Then `T m - T s_j` is the divisor of the rational function `xᵐ / x^s_j`. -/
theorem isDivOn_flopMono (j : Fin 6) {m : flopMonoid} (hm : flopDeg m = 1) :
    IsDivOn (flopTorus k (fun x => (m.1 x : ℤ)) -
      flopTorus k (fun x => (flopGenVec (flopVertex j) x : ℤ)))
      ((flopSpaceChart k j).fn (flopMono k j m.1)) Set.univ := by
  refine ⟨(flopSpaceChart k j).fn_ne_zero (flopMono_ne_zero j m.1), fun P _ => ?_⟩
  obtain ⟨c, hc⟩ := exists_mem_range_flopChart k P.1
  obtain ⟨Q, rfl⟩ := (flopSpaceChart k c).exists_eq_divisor hc
  have h := fn_flopMono_mul (k := k) j c hm
  have h1 := (flopSpaceChart k j).fn_ne_zero (flopMono_ne_zero j m.1)
  have h2 := (flopSpaceChart k c).fn_ne_zero (flopMono_ne_zero c (flopGenVec (flopVertex j)))
  have h3 : ordAt ((flopSpaceChart k j).fn (flopMono k j m.1) *
      (flopSpaceChart k c).fn (flopMono k c (flopGenVec (flopVertex j))))
      ((flopSpaceChart k c).divisor Q) =
      ordAt ((flopSpaceChart k c).fn (flopMono k c m.1)) ((flopSpaceChart k c).divisor Q) := by
    rw [h]
  rw [ordAt_mul h1 h2, ordAt_fn_flopMono, ordAt_fn_flopMono] at h3
  rw [Finsupp.sub_apply, ← h3]
  ring

end Transition

/-! ## Ampleness -/

section Ample

variable (k) in
/-- The rational function `x^gᵢ / x^gᵢ'` of two lattice points `i` and `i'`, through the chart `0`. -/
def flopRatio (i i' : Fin 8) : FF (flopSpace k) :=
  (flopSpaceChart k 0).fn (flopMono k 0 (flopGenVec i)) *
    (flopSpaceChart k 0).fn (flopMono k 0 (flopGenVec i')) ^ (-1 : ℤ)

/-- The divisor of `x^gᵢ / x^gᵢ'` is `T gᵢ - T gᵢ'`. -/
theorem isDivOn_flopRatio (i i' : Fin 8) :
    IsDivOn (flopTorus k (fun x => (flopGenVec i x : ℤ)) -
      flopTorus k (fun x => (flopGenVec i' x : ℤ))) (flopRatio k i i') Set.univ := by
  have h := isDivOn_flopMono (k := k) 0 (flopDeg_gen i)
  have h' := isDivOn_flopMono (k := k) 0 (flopDeg_gen i')
  rw [flopGen_val] at h h'
  have h'' := h.mul (h'.zpow (-1))
  rw [neg_smul, one_smul, ← sub_eq_add_neg, sub_sub_sub_cancel_right] at h''
  exact h''

/-- A point `y` of `X` is in `Uᵢ` exactly when no torus divisor with a positive exponent in the lattice point `gᵢ` specializes to `y`. -/
theorem mem_flopOpen_iff_forall (i : Fin 8) (y : (flopSpace k).toScheme) :
    y ∈ flopOpen k i ↔ ∀ P : PrimeDivisor (flopSpace k), P.1 ⤳ y →
      flopTorus k (fun x => (flopGenVec i x : ℤ)) P = 0 := by
  refine ⟨fun hy P hP => flopTorus_gen_eq_zero i (hP.mem_open (flopOpen k i).isOpen hy),
    fun h => ?_⟩
  by_contra hy
  obtain ⟨c, hc⟩ := exists_mem_range_flopChart k y
  obtain ⟨l, hl, hsp⟩ := exists_specializes_flopTorusPrime hc hy
  have h0 := h _ hsp
  rw [flopTorus_apply_prime, Nat.cast_eq_zero] at h0
  exact hl h0

/-- The divisor `T s₀ = 2 D₃ + D₄` of the vertex `(0, 0, 0)` is Cartier: on the chart `c`, it is the divisor of `x^s₀ / x^s_c`. -/
theorem isCartier_flopTorus :
    IsCartier (flopTorus k (fun x => (flopGenVec 0 x : ℤ))) := fun x => by
  obtain ⟨c, hc⟩ := exists_mem_flopOpen x
  have h := isDivOn_flopRatio (k := k) 0 (flopVertex c)
  refine ⟨flopOpen k (flopVertex c), hc, flopRatio k 0 (flopVertex c), h.1, fun P hP => ?_⟩
  rw [← h.2 P trivial, Finsupp.sub_apply, flopTorus_gen_eq_zero (flopVertex c) hP, sub_zero]

/-- The divisor `T s₀ = 2 D₃ + D₄` of the vertex `(0, 0, 0)` is ample relative to the structure morphism `X → Spec k`. Near a point of the chart `c`, the section `x^s_c / x^s₀` of `T s₀` has the divisor `T s_c`, and its nonvanishing locus is the chart `c`. -/
theorem isRelAmple_flopTorus :
    IsRelAmple (flopTorus k (fun x => (flopGenVec 0 x : ℤ))) (flopSpace k).str := by
  refine ⟨isCartier_flopTorus, fun V _ => ⟨isCartier_flopTorus, fun x hx => ?_⟩⟩
  have hW : ∀ y, y ∈ (flopSpace k).str ⁻¹ᵁ V := fun y => by
    change (flopSpace k).str y ∈ V
    rw [Subsingleton.elim ((flopSpace k).str y) ((flopSpace k).str x)]
    exact hx
  obtain ⟨c, hc⟩ := exists_mem_flopOpen x
  have hN : nonvanishing (flopTorus k (fun x => (flopGenVec (flopVertex c) x : ℤ)))
      ((flopSpace k).str ⁻¹ᵁ V) = (flopOpen k (flopVertex c) : Set (flopSpace k).toScheme) := by
    ext y
    exact (and_iff_right (hW y)).trans (mem_flopOpen_iff_forall (flopVertex c) y).symm
  refine ⟨1, one_pos, flopRatio k (flopVertex c) 0,
    flopTorus k (fun x => (flopGenVec (flopVertex c) x : ℤ)), ?_, fun P _ => flopTorus_nonneg _ P,
    ?_, flopOpen k (flopVertex c), isAffineOpen_flopOpen c, hN.symm⟩
  · rw [Nat.cast_one, one_smul]
    exact (isDivOn_flopRatio (flopVertex c) 0).mono (Set.subset_univ _)
  · rw [hN]
    exact hc

/-- The small resolution `X` of the projective quadric cone is projective. -/
theorem isProjective_flopSpace : IsProjective (flopSpace k) :=
  ⟨isProper_flopSpace k, _, isRelAmple_flopTorus⟩

end Ample

end MinimalModel
