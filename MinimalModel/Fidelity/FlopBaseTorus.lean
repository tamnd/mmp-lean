/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.AffineSpaceDivisors
import MinimalModel.Fidelity.FlopBase
import MinimalModel.Fidelity.SpaceChart
import MinimalModel.ForMathlib.MvPolynomialMonomial

/-!
# The torus divisors of the projective quadric cone

This file studies the five torus divisors of the projective cone `Z` given by `xy = zw` in `ℙ⁴` (`MinimalModel.flopBase`), and shows that `Z` is projective. The method is the method of `MinimalModel/Fidelity/BlowUpPlaneTorus.lean` for the blow-up `F₁` of `ℙ²`, with the charts `𝔸³` at the four base vertices of the pyramid `Q` and the chart at the apex.

* Let `Uᵢ` be the open set where the vertex `i` of `Q` does not vanish (`MinimalModel.flopBaseOpen`). The open set `U₄` at the apex is the range of the conifold chart, and the other four are the ranges of the charts `𝔸³`.
* The torus divisors `Dₓ` are the five facets of `Q` (`MinimalModel.flopBaseTorusPrime`). Each coordinate plane of each chart `𝔸³` is a torus divisor (`MinimalModel.flopBaseChartDivisor_coord_eq`).
* Let `y` be a point of `Z` in no chart `𝔸³`. Then `y` is in the conifold chart, and its prime ideal contains the four generators of the conifold. The facets `x = 0` and `x + z = 1` specialize to `y` (`MinimalModel.specializes_flopBaseTorusPrime_of_forall`): the prime ideals of the faces `v₀ = 0` and `v₂ = 0` of the conifold (`MinimalModel.conifoldFace`) are in the prime ideal of `y`. So each prime divisor of `Z` is in a chart `𝔸³` (`MinimalModel.exists_mem_range_flopBaseChart_primeDivisor`).
* A vector `n` gives the divisor `T n = ∑ nₓ Dₓ` (`MinimalModel.flopBaseTorus`). Let `m` be an exponent vector of degree one. Then `T m - T sⱼ` is the divisor of the rational function `xᵐ / x^sⱼ`, where `sⱼ` is the vertex of the chart `j` (`MinimalModel.isDivOn_flopBaseMono`).
* A point `y` is in `Uᵢ` exactly when no torus divisor through `y` has a positive coefficient in `T sᵢ` (`MinimalModel.mem_flopBaseOpen_iff_forall`).
* The divisor `T s₄ = D₀` of the apex, the base `z = 0` of `Q`, is ample (`MinimalModel.isRelAmple_flopBaseTorus`), so `Z` is projective (`MinimalModel.isProjective_flopBase`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order HomogeneousLocalization AddMonoidAlgebra

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The charts and the prime divisors -/

section Charts

variable (k) in
/-- The open set `Uᵢ` of `Z` where the vertex `i` of `Q` does not vanish. -/
def flopBaseOpen (i : Fin 5) : (FlopZ k).Opens :=
  Proj.basicOpen (flopBaseGrading k) (single (flopBaseGen i) (1 : k))

/-- The range of the chart at the base vertex `c` is `U_c`. -/
theorem mem_range_flopBaseChart_iff (c : Fin 4) (x : FlopZ k) :
    x ∈ Set.range (flopBaseChart k c) ↔ x ∈ flopBaseOpen k c.castSucc := by
  change x ∈ ((flopBaseChart k c).opensRange : Set (FlopZ k)) ↔ _
  rw [opensRange_flopBaseChart]
  rfl

/-- The range of the chart at the apex is `U₄`. -/
theorem mem_range_flopBaseApexChart_iff (x : FlopZ k) :
    x ∈ Set.range (flopBaseApexChart k) ↔ x ∈ flopBaseOpen k 4 := by
  change x ∈ ((flopBaseApexChart k).opensRange : Set (FlopZ k)) ↔ _
  rw [opensRange_flopBaseApexChart]
  rfl

/-- The five open sets `Uᵢ` cover `Z`. -/
theorem exists_mem_flopBaseOpen (x : FlopZ k) : ∃ i, x ∈ flopBaseOpen k i := by
  rcases exists_mem_range_flopBaseChart k x with ⟨c, hc⟩ | h
  · exact ⟨c.castSucc, (mem_range_flopBaseChart_iff c x).mp hc⟩
  · exact ⟨4, (mem_range_flopBaseApexChart_iff x).mp h⟩

/-- Each open set `Uᵢ` is affine: it is the range of a chart with an affine source. -/
theorem isAffineOpen_flopBaseOpen (i : Fin 5) : IsAffineOpen (flopBaseOpen k i) := by
  by_cases h : i = 4
  · subst h
    rw [flopBaseOpen, ← opensRange_flopBaseApexChart]
    exact isAffineOpen_opensRange _
  · have hc : flopBaseVertex ⟨i, by omega⟩ = i := Fin.ext rfl
    have : IsAffine (affineSpace k 3).toScheme :=
      inferInstanceAs (IsAffine (Spec (CommRingCat.of (SpaceRing k 3))))
    rw [flopBaseOpen, ← hc, ← opensRange_flopBaseChart]
    exact isAffineOpen_opensRange _

/-- The chart at the base vertex `c` is a morphism over `k`. -/
theorem flopBaseChart_comp_FlopZStr (c : Fin 4) :
    flopBaseChart k c ≫ FlopZStr k = (affineSpace k 3).str := by
  change flopBaseChartSpec k c ≫ FlopZStr k =
    Spec.map (CommRingCat.ofHom (algebraMap k (SpaceRing k 3)))
  rw [flopBaseChartSpec, FlopZStr, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  change ((flopBaseAwayChart c).awayEquiv (k := k)).symm ((flopBaseAwayChart c).awayConst a) =
    MvPolynomial.C a
  rw [RingEquiv.symm_apply_eq, AwayChart.awayEquiv_C]

variable (k) in
/-- The chart `𝔸³ ⟶ Z` at the base vertex `c`, as a chart of the normal variety `Z`. -/
def flopBaseSpaceChart (c : Fin 4) : SpaceChart 3 (flopBase k) where
  hom := flopBaseChart k c
  isOpenImmersion := inferInstanceAs (IsOpenImmersion (flopBaseChart k c))
  comp_str := flopBaseChart_comp_FlopZStr c

/-- The preimage of `Uᵢ` under the chart `c` is the open set where the monomial `∏ Tₗ ^ (uₗ gᵢ)` does not vanish. -/
theorem flopBaseChart_preimage_basicOpen (c : Fin 4) (i : Fin 5) :
    flopBaseChart k c ⁻¹ᵁ flopBaseOpen k i =
      PrimeSpectrum.basicOpen
        ((flopBaseAwayChart c).dehomogenize (single (flopBaseGen i) (1 : k))) := by
  change flopBaseChartSpec k c ⁻¹ᵁ _ = _
  rw [flopBaseChartSpec, Scheme.Hom.comp_preimage, flopBaseOpen,
    Proj.awayι_preimage_basicOpen (flopBaseGrading k) (flopBaseAwayChart c).single_s_mem one_pos
      (single_flopBaseGen_mem k i) one_pos, SpecMap_preimage_basicOpen]
  congr 1
  change ((flopBaseAwayChart c).awayEquiv (k := k)).symm _ = _
  rw [AwayChart.awayEquiv_symm_apply, AwayChart.awayToMv_mk, pow_one]

/-- A point of the chart `c` is in `Uᵢ` exactly when the monomial `∏ Tₗ ^ (uₗ gᵢ)` is not in its prime ideal. -/
theorem flopBaseChart_mem_iff (c : Fin 4) (i : Fin 5) (y : (affineSpace k 3).toScheme) :
    flopBaseChart k c y ∈ flopBaseOpen k i ↔
      MvPolynomial.monomial ((flopBaseAwayChart c).expMap (flopBaseGen i)) (1 : k) ∉
        (AffSpace.toPrime y).asIdeal := by
  change y ∈ flopBaseChart k c ⁻¹ᵁ flopBaseOpen k i ↔ _
  rw [flopBaseChart_preimage_basicOpen, AwayChart.dehomogenize_single]
  rfl

/-- Let `y` be a point of the chart `c` that is not in `Uᵢ`. Then a coordinate plane `Tₗ = 0` of the chart `c`, where the vertex `i` has a positive exponent `uₗ`, specializes to `y`. -/
theorem exists_specializes_flopBaseChartDivisor_coord {c : Fin 4} {i : Fin 5}
    {y : (affineSpace k 3).toScheme} (hy : flopBaseChart k c y ∉ flopBaseOpen k i) :
    ∃ l, flopBaseGenVec i (flopBaseIdx c l) ≠ 0 ∧
      ((flopBaseSpaceChart k c).divisor (AffSpace.coordDivisor k 3 l)).1 ⤳ flopBaseChart k c y := by
  rw [flopBaseChart_mem_iff, not_not] at hy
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
    (AffSpace.toPrime y)).mp hle).map (flopBaseChart k c).continuous

/-- Let `P` be a prime divisor in the chart `c` and not in `Uᵢ`. Then `P` is a coordinate plane `Tₗ = 0` of the chart `c`, where the vertex `i` has a positive exponent `uₗ`. -/
theorem exists_eq_flopBaseChartDivisor_coord {c : Fin 4} {i : Fin 5} {P : PrimeDivisor (flopBase k)}
    (hc : P.1 ∈ Set.range (flopBaseChart k c)) (hP : P.1 ∉ flopBaseOpen k i) :
    ∃ l, flopBaseGenVec i (flopBaseIdx c l) ≠ 0 ∧
      P = (flopBaseSpaceChart k c).divisor (AffSpace.coordDivisor k 3 l) := by
  obtain ⟨Q, rfl⟩ := (flopBaseSpaceChart k c).exists_eq_divisor hc
  obtain ⟨l, hl, hsp⟩ := exists_specializes_flopBaseChartDivisor_coord (y := Q.1) hP
  exact ⟨l, hl, (PrimeDivisor.eq_of_specializes hsp).symm⟩

/-- The coordinate plane `Tₗ = 0` of the chart `c` is in `Uᵢ` exactly when the vertex `i` has the exponent `uₗ = 0`. -/
theorem flopBaseChartDivisor_coord_mem_iff (c : Fin 4) (l : Fin 3) (i : Fin 5) :
    ((flopBaseSpaceChart k c).divisor (AffSpace.coordDivisor k 3 l)).1 ∈ flopBaseOpen k i ↔
      flopBaseGenVec i (flopBaseIdx c l) = 0 := by
  change flopBaseChart k c (AffSpace.coordDivisor k 3 l).1 ∈ _ ↔ _
  rw [flopBaseChart_mem_iff]
  change _ ∉ Ideal.span {MvPolynomial.X l} ↔ _
  rw [MvPolynomial.monomial_mem_span_X_iff, not_not, AwayChart.expMap_apply]
  rfl

end Charts

/-! ## The torus divisors -/

section Torus

/-- The chart of the torus divisor `x`. -/
def flopBaseHome : Fin 5 → Fin 4 := ![0, 0, 0, 1, 2]

/-- The index of the coordinate of the torus divisor `x` in its chart. -/
def flopBaseHomeL : Fin 5 → Fin 3 := ![0, 1, 2, 2, 2]

/-- A vertex of `Q` off the facet `x`, with a positive exponent at `x` only among the coordinates of the chart of `x`. -/
def flopBaseOther : Fin 5 → Fin 5 := ![4, 1, 2, 0, 0]

variable (k) in
/-- The torus divisor `Dₓ` of `Z`, the facet `x` of `Q`. The facets `0`, `1`, `2`, `3` and `4` are `z = 0`, `x = 0`, `y = 0`, `x + z = 1` and `y + z = 1`. -/
def flopBaseTorusPrime (x : Fin 5) : PrimeDivisor (flopBase k) :=
  (flopBaseSpaceChart k (flopBaseHome x)).divisor (AffSpace.coordDivisor k 3 (flopBaseHomeL x))

/-- The torus divisor `Dₓ` is in `Uᵢ` exactly when the vertex `i` is on the facet `x`. -/
theorem flopBaseTorusPrime_mem_iff (i x : Fin 5) :
    (flopBaseTorusPrime k x).1 ∈ flopBaseOpen k i ↔ flopBaseGenVec i x = 0 := by
  rw [flopBaseTorusPrime, flopBaseChartDivisor_coord_mem_iff]
  have h : flopBaseIdx (flopBaseHome x) (flopBaseHomeL x) = x := by
    fin_cases x <;> rfl
  rw [h]

/-- The five torus divisors are distinct. -/
theorem flopBaseTorusPrime_injective : Function.Injective (flopBaseTorusPrime k) := by
  intro x y h
  have key : ∀ i : Fin 5, flopBaseGenVec i x = 0 ↔ flopBaseGenVec i y = 0 :=
    fun i => by rw [← flopBaseTorusPrime_mem_iff (k := k), ← flopBaseTorusPrime_mem_iff (k := k), h]
  revert key
  fin_cases x <;> fin_cases y <;> decide

/-- The coordinate plane `Tₗ = 0` of the chart `c` is the torus divisor of index `flopBaseIdx c l`. -/
theorem flopBaseChartDivisor_coord_eq (c : Fin 4) (l : Fin 3) :
    (flopBaseSpaceChart k c).divisor (AffSpace.coordDivisor k 3 l) =
      flopBaseTorusPrime k (flopBaseIdx c l) := by
  have hc : ((flopBaseSpaceChart k c).divisor (AffSpace.coordDivisor k 3 l)).1 ∈
      Set.range (flopBaseChart k (flopBaseHome (flopBaseIdx c l))) := by
    refine (mem_range_flopBaseChart_iff _ _).mpr
      ((flopBaseChartDivisor_coord_mem_iff _ _ _).mpr ?_)
    fin_cases c <;> fin_cases l <;> decide
  have hP : ((flopBaseSpaceChart k c).divisor (AffSpace.coordDivisor k 3 l)).1 ∉
      flopBaseOpen k (flopBaseOther (flopBaseIdx c l)) := by
    rw [flopBaseChartDivisor_coord_mem_iff]
    fin_cases c <;> fin_cases l <;> decide
  obtain ⟨m, hm, hPm⟩ := exists_eq_flopBaseChartDivisor_coord hc hP
  rw [hPm, flopBaseTorusPrime]
  congr 2
  revert hm
  fin_cases c <;> fin_cases l <;> fin_cases m <;> decide

/-- Let `y` be a point of the chart `c` that is not in `Uᵢ`. Then a torus divisor `Dₓ` with a positive exponent at `x` of the vertex `i` specializes to `y`. -/
theorem exists_specializes_flopBaseTorusPrime {c : Fin 4} {i : Fin 5} {y : FlopZ k}
    (hc : y ∈ Set.range (flopBaseChart k c)) (hy : y ∉ flopBaseOpen k i) :
    ∃ l, flopBaseGenVec i (flopBaseIdx c l) ≠ 0 ∧
      (flopBaseTorusPrime k (flopBaseIdx c l)).1 ⤳ y := by
  obtain ⟨y, rfl⟩ := hc
  obtain ⟨l, hl, hsp⟩ := exists_specializes_flopBaseChartDivisor_coord hy
  rw [flopBaseChartDivisor_coord_eq] at hsp
  exact ⟨l, hl, hsp⟩

/-- The coefficient of the torus divisor `x` at the prime divisor `Q` of the chart `c`. It is the coefficient of the plane `Tₗ = 0` at `Q` when `x` has index `l` in the chart `c`, and `0` when `x` is not a coordinate of the chart `c`. -/
theorem single_flopBaseTorusPrime_apply (c : Fin 4) (Q : PrimeDivisor (affineSpace k 3))
    (x : Fin 5) :
    Finsupp.single (flopBaseTorusPrime k x) (1 : ℤ) ((flopBaseSpaceChart k c).divisor Q) =
      ∑ l : Fin 3, if flopBaseIdx c l = x then
        Finsupp.single (AffSpace.coordDivisor k 3 l) (1 : ℤ) Q else 0 := by
  classical
  have hinj : Function.Injective (flopBaseIdx c) := by
    fin_cases c <;> decide
  by_cases h : flopBaseTorusPrime k x = (flopBaseSpaceChart k c).divisor Q
  · obtain ⟨l, rfl⟩ : ∃ l, flopBaseIdx c l = x := by
      have hm := (flopBaseTorusPrime_mem_iff c.castSucc x).mp (by
        rw [h]
        exact (mem_range_flopBaseChart_iff c _).mp ⟨Q.1, rfl⟩)
      revert hm
      fin_cases c <;> fin_cases x <;> decide
    have hQ : Q = AffSpace.coordDivisor k 3 l :=
      (flopBaseSpaceChart k c).divisor_injective (h.symm.trans (flopBaseChartDivisor_coord_eq c l).symm)
    subst hQ
    rw [h, Finsupp.single_eq_same, Finset.sum_eq_single l
      (fun l' _ hl' => by rw [if_neg fun h' => hl' (hinj h')])
      (fun h' => absurd (Finset.mem_univ l) h'), if_pos rfl, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne' h]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    split_ifs with hl
    · refine Finsupp.single_eq_of_ne' fun hQ => h ?_
      rw [← hl, ← hQ, flopBaseChartDivisor_coord_eq]
    · rfl

variable (k) in
/-- The torus divisor `T n = ∑ nₓ Dₓ` of an integer vector `n`. -/
def flopBaseTorus (n : Fin 5 → ℤ) : Divisor ℤ (flopBase k) :=
  ∑ x, n x • Finsupp.single (flopBaseTorusPrime k x) 1

theorem flopBaseTorus_apply (n : Fin 5 → ℤ) (P : PrimeDivisor (flopBase k)) :
    flopBaseTorus k n P = ∑ x, n x * Finsupp.single (flopBaseTorusPrime k x) 1 P := by
  rw [flopBaseTorus, Finsupp.finsetSum_apply]
  rfl

/-- The coefficient of `T n` at the torus divisor `x` is `nₓ`. -/
theorem flopBaseTorus_apply_prime (n : Fin 5 → ℤ) (x : Fin 5) :
    flopBaseTorus k n (flopBaseTorusPrime k x) = n x := by
  classical
  rw [flopBaseTorus_apply, Finset.sum_eq_single x (fun y _ hy => by
    rw [Finsupp.single_eq_of_ne' fun h => hy (flopBaseTorusPrime_injective h), mul_zero])
    (fun h => absurd (Finset.mem_univ x) h), Finsupp.single_eq_same, mul_one]

/-- The torus divisor of an exponent vector is effective. -/
theorem flopBaseTorus_nonneg (n : Fin 5 → ℕ) (P : PrimeDivisor (flopBase k)) :
    0 ≤ flopBaseTorus k (fun x => (n x : ℤ)) P := by
  classical
  rw [flopBaseTorus_apply]
  refine Finset.sum_nonneg fun x _ => mul_nonneg (Int.natCast_nonneg _) ?_
  rw [Finsupp.single_apply]
  split_ifs <;> norm_num

/-- The torus divisor `T sᵢ` of the vertex `i` vanishes on `Uᵢ`. -/
theorem flopBaseTorus_gen_eq_zero (i : Fin 5) {P : PrimeDivisor (flopBase k)}
    (hP : P.1 ∈ flopBaseOpen k i) :
    flopBaseTorus k (fun x => (flopBaseGenVec i x : ℤ)) P = 0 := by
  classical
  rw [flopBaseTorus_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : flopBaseTorusPrime k x = P
  · have hm : (flopBaseTorusPrime k x).1 ∈ flopBaseOpen k i := by
      rw [hx]
      exact hP
    rw [(flopBaseTorusPrime_mem_iff i x).mp hm, Nat.cast_zero, zero_mul]
  · rw [Finsupp.single_eq_of_ne' hx, mul_zero]

end Torus

/-! ## The chart at the apex -/

section Apex

/-- The map `S → N` forgets the exponent `w₀`. -/
theorem flopBaseApexπ_val (w : flopBaseMonoid) (j : Fin 4) : (flopBaseApexπ w).1 j = w.1 j.succ := by
  fin_cases j <;> rfl

/-- The four base vertices go to the four generators of the conifold. -/
theorem exists_flopBaseApexπ_eq_conifoldGen (i : Fin 4) :
    ∃ c : Fin 4, flopBaseApexπ (flopBaseGen c.castSucc) = conifoldGen i := by
  fin_cases i
  · exact ⟨3, Subtype.ext (funext fun j => by fin_cases j <;> rfl)⟩
  · exact ⟨0, Subtype.ext (funext fun j => by fin_cases j <;> rfl)⟩
  · exact ⟨1, Subtype.ext (funext fun j => by fin_cases j <;> rfl)⟩
  · exact ⟨2, Subtype.ext (funext fun j => by fin_cases j <;> rfl)⟩

/-- A point of the conifold `Spec k[N]`, seen as a prime ideal of `k[N]`. -/
def toConifoldPrime (q : Spec (CommRingCat.of (ConifoldRing k))) : PrimeSpectrum (ConifoldRing k) :=
  q

/-- The preimage of `Uᵢ` under the chart at the apex is the open set where the monomial of `π gᵢ` does not vanish. -/
theorem flopBaseApexChart_preimage_basicOpen (i : Fin 5) :
    flopBaseApexChart k ⁻¹ᵁ flopBaseOpen k i =
      PrimeSpectrum.basicOpen (single (flopBaseApexπ (flopBaseGen i)) (1 : k)) := by
  rw [flopBaseApexChart, Scheme.Hom.comp_preimage, flopBaseOpen,
    Proj.awayι_preimage_basicOpen (flopBaseGrading k) flopBaseApexAwayChart.single_s_mem one_pos
      (single_flopBaseGen_mem k i) one_pos, SpecMap_preimage_basicOpen]
  congr 1
  change (flopBaseApexAwayChart.awayEquiv (k := k)) _ = _
  rw [AwayMonoidChart.awayEquiv_apply, AwayMonoidChart.awayTo_mk, pow_one,
    AwayMonoidChart.dehomogenize_single]
  rfl

/-- A point of the chart at the apex is in `Uᵢ` exactly when the monomial of `π gᵢ` is not in its prime ideal. -/
theorem flopBaseApexChart_mem_iff (i : Fin 5) (q : Spec (CommRingCat.of (ConifoldRing k))) :
    flopBaseApexChart k q ∈ flopBaseOpen k i ↔
      single (flopBaseApexπ (flopBaseGen i)) (1 : k) ∉ (toConifoldPrime q).asIdeal := by
  change q ∈ flopBaseApexChart k ⁻¹ᵁ flopBaseOpen k i ↔ _
  rw [flopBaseApexChart_preimage_basicOpen]
  rfl

/-- The monoid map `N → k[N]` that keeps the monomials with `vⱼ = 0` and kills the others. -/
def conifoldFaceHom (j : Fin 4) : Multiplicative conifoldMonoid →* ConifoldRing k where
  toFun v := if (Multiplicative.toAdd v).1 j = 0 then single (Multiplicative.toAdd v) 1 else 0
  map_one' := by
    change (if (0 : conifoldMonoid).1 j = 0 then single (0 : conifoldMonoid) (1 : k) else 0) = 1
    rw [if_pos (show (0 : conifoldMonoid).1 j = 0 from rfl), AddMonoidAlgebra.one_def]
  map_mul' v w := by
    have h' : Multiplicative.toAdd (v * w) = Multiplicative.toAdd v + Multiplicative.toAdd w := rfl
    simp only [h']
    by_cases hv : (Multiplicative.toAdd v).1 j = 0 <;>
      by_cases hw : (Multiplicative.toAdd w).1 j = 0 <;>
      simp [hv, hw, single_mul_single]

variable (k) in
/-- The ring map `k[N] → k[N]` that keeps the monomials with `vⱼ = 0` and kills the others. Its kernel is the prime ideal of the face `vⱼ = 0` of the conifold. -/
def conifoldFace (j : Fin 4) : ConifoldRing k →+* ConifoldRing k :=
  (lift k (ConifoldRing k) conifoldMonoid (conifoldFaceHom j)).toRingHom

theorem conifoldFace_single (j : Fin 4) (v : conifoldMonoid) (a : k) :
    conifoldFace k j (single v a) = if v.1 j = 0 then single v a else 0 := by
  change lift k (ConifoldRing k) conifoldMonoid (conifoldFaceHom j) (single v a) = _
  rw [lift_single]
  change a • (if v.1 j = 0 then single v (1 : k) else 0) = _
  split_ifs
  · rw [smul_single', mul_one]
  · rw [smul_zero]

/-- A monomial `v` is in the kernel of `conifoldFace k j` exactly when `vⱼ ≠ 0`. -/
theorem single_mem_ker_conifoldFace_iff (j : Fin 4) (v : conifoldMonoid) :
    single v (1 : k) ∈ RingHom.ker (conifoldFace k j) ↔ v.1 j ≠ 0 := by
  rw [RingHom.mem_ker, conifoldFace_single]
  split_ifs with h
  · exact iff_of_false (single_ne_zero.mpr one_ne_zero) (not_not.mpr h)
  · exact iff_of_true rfl h

/-- Let `I` be an ideal of `k[N]` that contains the four generators. Then `I` contains the kernel of `conifoldFace k j`. Each monomial `v ≠ 0` is in `I`, and `f - conifoldFace k j f` is a sum of such monomials. -/
theorem ker_conifoldFace_le {I : Ideal (ConifoldRing k)}
    (hI : ∀ c : Fin 4, single (flopBaseApexπ (flopBaseGen c.castSucc)) (1 : k) ∈ I) (j : Fin 4) :
    RingHom.ker (conifoldFace k j) ≤ I := by
  have hmono : ∀ v : conifoldMonoid, v ≠ 0 → ∀ a : k, single v a ∈ I := by
    intro v
    have hv : v ∈ AddSubmonoid.closure (Set.range conifoldGen) := by
      rw [closure_range_conifoldGen]
      trivial
    induction hv using AddSubmonoid.closure_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      intro _ a
      obtain ⟨c, hc⟩ := exists_flopBaseApexπ_eq_conifoldGen i
      have h : single (conifoldGen i) a = single 0 a * single (conifoldGen i) (1 : k) := by
        rw [single_mul_single, zero_add, mul_one]
      rw [h, ← hc]
      exact I.mul_mem_left _ (hI c)
    | zero => exact fun h => absurd rfl h
    | add v w _ _ hv hw =>
      intro hvw a
      by_cases h : v = 0
      · subst h
        rw [zero_add] at hvw ⊢
        exact hw hvw a
      · have : single (v + w) a = single v (1 : k) * single w a := by
          rw [single_mul_single, one_mul]
        rw [this]
        exact I.mul_mem_right _ (hv h 1)
  have hsub : ∀ f, f - conifoldFace k j f ∈ I := fun f => by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, add_sub_add_comm]
      exact I.add_mem hf hg
    | single v a =>
      rw [conifoldFace_single]
      split_ifs with h
      · rw [sub_self]
        exact I.zero_mem
      · rw [sub_zero]
        exact hmono v (fun hv => h (by subst hv; rfl)) a
  intro f hf
  rw [RingHom.mem_ker] at hf
  simpa [hf] using hsub f

variable (k) in
/-- The point of the conifold of the face `vⱼ = 0`. -/
def conifoldFacePoint (j : Fin 4) : Spec (CommRingCat.of (ConifoldRing k)) :=
  (⟨RingHom.ker (conifoldFace k j), RingHom.ker_isPrime _⟩ : PrimeSpectrum (ConifoldRing k))

/-- Let `y` be a point of `Z` in no chart `𝔸³`. Then the facets `x = 0` and `x + z = 1` specialize to `y`. The point `y` is in the chart at the apex, and its prime ideal contains the four generators of the conifold, so it contains the prime ideals of the faces `v₀ = 0` and `v₂ = 0`. These faces are in the charts `0` and `1`, where the two facets are coordinate planes. -/
theorem specializes_flopBaseTorusPrime_of_forall {y : FlopZ k}
    (hy : ∀ c : Fin 4, y ∉ Set.range (flopBaseChart k c)) {x : Fin 5} (hx : x = 1 ∨ x = 3) :
    (flopBaseTorusPrime k x).1 ⤳ y := by
  obtain ⟨q, rfl⟩ : y ∈ Set.range (flopBaseApexChart k) := by
    rcases exists_mem_range_flopBaseChart k y with ⟨c, hc⟩ | h
    · exact absurd hc (hy c)
    · exact h
  have hq : ∀ c : Fin 4, single (flopBaseApexπ (flopBaseGen c.castSucc)) (1 : k) ∈
      (toConifoldPrime q).asIdeal := fun c => by
    have h := hy c
    rwa [mem_range_flopBaseChart_iff, flopBaseApexChart_mem_iff, not_not] at h
  have key : ∀ (j c : Fin 4) (i : Fin 5), (flopBaseApexπ (flopBaseGen c.castSucc)).1 j = 0 →
      (flopBaseApexπ (flopBaseGen i)).1 j ≠ 0 → ∃ l, flopBaseGenVec i (flopBaseIdx c l) ≠ 0 ∧
        (flopBaseTorusPrime k (flopBaseIdx c l)).1 ⤳ flopBaseApexChart k q := by
    intro j c i hc hi
    have hsp : flopBaseApexChart k (conifoldFacePoint k j) ⤳ flopBaseApexChart k q :=
      ((PrimeSpectrum.le_iff_specializes (toConifoldPrime (conifoldFacePoint k j))
        (toConifoldPrime q)).mp (ker_conifoldFace_le hq j)).map (flopBaseApexChart k).continuous
    have hmem : flopBaseApexChart k (conifoldFacePoint k j) ∈ Set.range (flopBaseChart k c) := by
      rw [mem_range_flopBaseChart_iff, flopBaseApexChart_mem_iff]
      exact (single_mem_ker_conifoldFace_iff j _).not.mpr (not_not.mpr hc)
    have hnot : flopBaseApexChart k (conifoldFacePoint k j) ∉ flopBaseOpen k i := by
      rw [flopBaseApexChart_mem_iff, not_not]
      exact (single_mem_ker_conifoldFace_iff j _).mpr hi
    obtain ⟨l, hl, hsp'⟩ := exists_specializes_flopBaseTorusPrime hmem hnot
    exact ⟨l, hl, hsp'.trans hsp⟩
  rcases hx with rfl | rfl
  · obtain ⟨l, hl, h⟩ := key 0 0 1 (by rw [flopBaseApexπ_val]; decide)
      (by rw [flopBaseApexπ_val]; decide)
    have hl' : flopBaseIdx 0 l = 1 := by
      revert hl
      fin_cases l <;> decide
    rwa [hl'] at h
  · obtain ⟨l, hl, h⟩ := key 2 1 0 (by rw [flopBaseApexπ_val]; decide)
      (by rw [flopBaseApexπ_val]; decide)
    have hl' : flopBaseIdx 1 l = 3 := by
      revert hl
      fin_cases l <;> decide
    rwa [hl'] at h

/-- Each prime divisor of `Z` is in a chart `𝔸³`. Otherwise the facet `x = 0` specializes to it, so it is the facet `x = 0`, which is in the chart `0`. -/
theorem exists_mem_range_flopBaseChart_primeDivisor (P : PrimeDivisor (flopBase k)) :
    ∃ c, P.1 ∈ Set.range (flopBaseChart k c) := by
  by_contra h
  push Not at h
  have hP := PrimeDivisor.eq_of_specializes (specializes_flopBaseTorusPrime_of_forall h (Or.inl rfl))
  apply h 0
  rw [← hP]
  exact (mem_range_flopBaseChart_iff _ _).mpr ((flopBaseTorusPrime_mem_iff _ _).mpr (by decide))

end Apex

/-! ## The monomials and the transition maps -/

section Transition

variable (k) in
/-- The monomial `T₀ ^ n_{i₀} T₁ ^ n_{i₁} T₂ ^ n_{i₂}` of the chart `c` of an exponent vector `n`, where `i₀`, `i₁` and `i₂` are the indices of the coordinates of the chart. -/
def flopBaseMono (c : Fin 4) (n : Fin 5 → ℕ) : SpaceRing k 3 :=
  MvPolynomial.X 0 ^ n (flopBaseIdx c 0) * MvPolynomial.X 1 ^ n (flopBaseIdx c 1) *
    MvPolynomial.X 2 ^ n (flopBaseIdx c 2)

theorem flopBaseMono_ne_zero (c : Fin 4) (n : Fin 5 → ℕ) : flopBaseMono k c n ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero 0))
    (pow_ne_zero _ (MvPolynomial.X_ne_zero 1))) (pow_ne_zero _ (MvPolynomial.X_ne_zero 2))

/-- The dehomogenization of the monomial `xᵐ` in the chart `c` is `flopBaseMono k c m`. -/
theorem monomial_expMap_eq_flopBaseMono (c : Fin 4) (m : flopBaseMonoid) :
    MvPolynomial.monomial ((flopBaseAwayChart c).expMap m) (1 : k) = flopBaseMono k c m.1 := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, AwayChart.expMap_apply,
    AwayChart.expMap_apply, AwayChart.expMap_apply]
  rfl

/-- On the chart `c`, the torus divisor `T n` is the divisor of the monomial `flopBaseMono k c n`. -/
theorem ordAt_fn_flopBaseMono (c : Fin 4) (n : Fin 5 → ℕ) (Q : PrimeDivisor (affineSpace k 3)) :
    ordAt ((flopBaseSpaceChart k c).fn (flopBaseMono k c n)) ((flopBaseSpaceChart k c).divisor Q) =
      flopBaseTorus k (fun x => (n x : ℤ)) ((flopBaseSpaceChart k c).divisor Q) := by
  have hX : ∀ l : Fin 3,
      algebraMap (SpaceRing k 3) (FF (affineSpace k 3)) (MvPolynomial.X l) ≠ 0 :=
    fun l => AffSpace.algebraMap_ne_zero (MvPolynomial.X_ne_zero l)
  have hord : ∀ l : Fin 3, ordAt (algebraMap (SpaceRing k 3) (FF (affineSpace k 3))
      (MvPolynomial.X l)) Q = Finsupp.single (AffSpace.coordDivisor k 3 l) 1 Q := fun l =>
    ((AffSpace.isDivOn_algebraMap (Q := AffSpace.coordDivisor k 3 l) (p := MvPolynomial.X l)
      rfl).2 Q trivial).symm
  rw [SpaceChart.ordAt_fn_divisor, flopBaseMono, map_mul, map_mul, map_pow, map_pow, map_pow,
    ordAt_mul (mul_ne_zero (pow_ne_zero _ (hX 0)) (pow_ne_zero _ (hX 1))) (pow_ne_zero _ (hX 2)),
    ordAt_mul (pow_ne_zero _ (hX 0)) (pow_ne_zero _ (hX 1)), ← zpow_natCast, ← zpow_natCast,
    ← zpow_natCast, ordAt_zpow (hX 0), ordAt_zpow (hX 1), ordAt_zpow (hX 2), hord, hord, hord,
    flopBaseTorus_apply]
  simp_rw [single_flopBaseTorusPrime_apply, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm, Fin.sum_univ_three]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable (k) in
/-- The vertex `s` of the chart `c`, as an element of `R`. -/
abbrev flopBaseS (c : Fin 4) : FlopBaseRing k :=
  single (flopBaseGen c.castSucc) 1

theorem flopBaseS_mem (c : Fin 4) : flopBaseS k c ∈ flopBaseGrading k 1 :=
  (flopBaseAwayChart c).single_s_mem

variable (k) in
/-- The ring `R_(s s')` of the open set where the vertices of the charts `c` and `c'` do not vanish. -/
abbrev FlopBaseAway2 (c c' : Fin 4) : Type u :=
  Away (flopBaseGrading k) (flopBaseS k c * flopBaseS k c')

instance (c c' : Fin 4) : IsDomain (FlopBaseAway2 k c c') := by
  have hne : flopBaseS k c * flopBaseS k c' ≠ 0 :=
    mul_ne_zero (single_ne_zero.mpr one_ne_zero) (single_ne_zero.mpr one_ne_zero)
  have : IsDomain (Localization.Away (flopBaseS k c * flopBaseS k c')) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  exact Function.Injective.isDomain (algebraMap (FlopBaseAway2 k c c') (Localization.Away _))
    fun a b h => val_injective _ h

variable (k) in
/-- The open immersion of `Spec R_(s s')` into `Z`. -/
def flopBaseι2 (c c' : Fin 4) : Spec (CommRingCat.of (FlopBaseAway2 k c c')) ⟶ FlopZ k :=
  Proj.awayι (flopBaseGrading k) (flopBaseS k c * flopBaseS k c')
    (SetLike.mul_mem_graded (flopBaseS_mem c) (flopBaseS_mem c')) (by norm_num)

instance (c c' : Fin 4) : IsOpenImmersion (flopBaseι2 k c c') := by
  unfold flopBaseι2
  infer_instance

/-- Let `g : R_(s₀) → R_(s s')` be the restriction map, where `s₀` is the vertex of the chart `c₀`. Then the function field of `Z` and the function field of the chart `c₀` map to the function field of `Spec R_(s s')` in the same way, and a polynomial `a` goes to the class of `g a`. -/
theorem exists_flopBaseChartEquiv_transition (c₀ c c' : Fin 4)
    (g : Away (flopBaseGrading k) (flopBaseS k c₀) →+* FlopBaseAway2 k c c')
    (hg : Spec.map (CommRingCat.ofHom g) ≫
      Proj.awayι (flopBaseGrading k) (flopBaseS k c₀) (flopBaseS_mem c₀) one_pos =
        flopBaseι2 k c c') :
    ∃ e : FF (affineSpace k 3) ≃+* (Spec (CommRingCat.of (FlopBaseAway2 k c c'))).functionField,
      (∀ φ : FF (flopBase k), functionFieldEquivOfIsOpenImmersion (flopBaseι2 k c c') φ =
        e ((flopBaseSpaceChart k c₀).equiv φ)) ∧
      ∀ a : SpaceRing k 3, e (algebraMap (SpaceRing k 3) (FF (affineSpace k 3)) a) =
        (Spec (CommRingCat.of (FlopBaseAway2 k c c'))).presheaf.germ ⊤ (genericPoint _) trivial
          ((Scheme.ΓSpecIso (CommRingCat.of (FlopBaseAway2 k c c'))).inv.hom
            (g ((flopBaseAwayChart c₀).awayEquiv a))) := by
  let φJ : CommRingCat.of (SpaceRing k 3) ⟶ CommRingCat.of (FlopBaseAway2 k c c') :=
    CommRingCat.ofHom (g.comp ((flopBaseAwayChart c₀).awayEquiv (k := k)).toRingHom)
  let J : Spec (CommRingCat.of (FlopBaseAway2 k c c')) ⟶ (affineSpace k 3).toScheme := Spec.map φJ
  have hJ : J ≫ flopBaseChart k c₀ = flopBaseι2 k c c' := by
    rw [← hg]
    change Spec.map φJ ≫ Spec.map (flopBaseChartRingIso k c₀).hom ≫ _ = _
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    change g ((flopBaseAwayChart c₀).awayEquiv ((flopBaseAwayChart c₀).awayEquiv.symm a)) = g a
    rw [RingEquiv.apply_symm_apply]
  have : IsOpenImmersion (J ≫ flopBaseChart k c₀) := by
    rw [hJ]
    infer_instance
  have : IsOpenImmersion J := IsOpenImmersion.of_comp J (flopBaseChart k c₀)
  refine ⟨functionFieldEquivOfIsOpenImmersion J, fun φ => ?_, fun a => ?_⟩
  · exact (functionFieldEquivOfIsOpenImmersion_congr _ hJ.symm φ).trans
      (functionFieldEquivOfIsOpenImmersion_comp (flopBaseChart k c₀) J φ)
  · refine (functionFieldEquivOfIsOpenImmersion_germ_top J
      ((Scheme.ΓSpecIso (CommRingCat.of (SpaceRing k 3))).inv.hom a)).trans ?_
    congr 1
    exact (congrArg (fun f => f.hom a) (Scheme.ΓSpecIso_inv_naturality φJ)).symm

/-- The monomial `flopBaseMono k c m` is the class of `xᵐ / s` in `R_(s)`, for an exponent vector `m` of degree one. -/
theorem awayEquiv_flopBaseMono (c : Fin 4) {m : flopBaseMonoid} (hm : flopBaseDeg m = 1) :
    (flopBaseAwayChart c).awayEquiv (flopBaseMono k c m.1) =
      Away.mk (flopBaseGrading k) (flopBaseS_mem c) 1 (single m 1)
        (single_mem_gradeBy_of_eq flopBaseDeg (by rw [hm, smul_eq_mul, mul_one]) 1) := by
  rw [← monomial_expMap_eq_flopBaseMono, ← AwayChart.dehomogenize_single, ← AwayChart.awayToMv_mk,
    ← AwayChart.awayEquiv_symm_apply, RingEquiv.apply_symm_apply]
  rfl

/-- Let `m` be an exponent vector of degree one, and let `s` be the vertex of the chart `c`. Then `(xᵐ / s) (s / s') = xᵐ / s'` in the function field, where `s'` is the vertex of the chart `c'`. -/
theorem fn_flopBaseMono_mul (c c' : Fin 4) {m : flopBaseMonoid} (hm : flopBaseDeg m = 1) :
    (flopBaseSpaceChart k c).fn (flopBaseMono k c m.1) *
        (flopBaseSpaceChart k c').fn (flopBaseMono k c' (flopBaseGenVec c.castSucc)) =
      (flopBaseSpaceChart k c').fn (flopBaseMono k c' m.1) := by
  obtain ⟨e, h, hc⟩ := exists_flopBaseChartEquiv_transition (k := k) c c c'
    (awayMap (flopBaseGrading k) (flopBaseS_mem c') rfl)
    (Proj.SpecMap_awayMap_awayι (flopBaseGrading k) (f_deg := flopBaseS_mem c) (hm := one_pos)
      (g_deg := flopBaseS_mem c') (hx := rfl))
  obtain ⟨e', h', hc'⟩ := exists_flopBaseChartEquiv_transition (k := k) c' c c'
    (awayMap (flopBaseGrading k) (flopBaseS_mem c) (mul_comm _ _))
    (Proj.SpecMap_awayMap_awayι (flopBaseGrading k) (f_deg := flopBaseS_mem c') (hm := one_pos)
      (g_deg := flopBaseS_mem c) (hx := mul_comm _ _))
  let F : FF (flopBase k) ≃+* (Spec (CommRingCat.of (FlopBaseAway2 k c c'))).functionField :=
    functionFieldEquivOfIsOpenImmersion (flopBaseι2 k c c')
  have hF : ∀ a, F ((flopBaseSpaceChart k c).fn a) =
      e (algebraMap (SpaceRing k 3) (FF (affineSpace k 3)) a) := fun a =>
    (h _).trans (congrArg e ((flopBaseSpaceChart k c).equiv_fn a))
  have hF' : ∀ a, F ((flopBaseSpaceChart k c').fn a) =
      e' (algebraMap (SpaceRing k 3) (FF (affineSpace k 3)) a) := fun a =>
    (h' _).trans (congrArg e' ((flopBaseSpaceChart k c').equiv_fn a))
  apply F.injective
  rw [map_mul, hF, hF', hF', hc, hc', hc', ← map_mul, ← map_mul, ← flopBaseGen_val,
    awayEquiv_flopBaseMono c hm, awayEquiv_flopBaseMono c' (flopBaseDeg_gen c.castSucc),
    awayEquiv_flopBaseMono c' hm]
  congr 2
  apply val_injective
  simp only [val_mul, awayMap_mk, Away.val_mk, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [Submonoid.coe_mul, OneMemClass.coe_one, pow_one]; ring⟩

/-- Let `m` be an exponent vector of degree one, and let `sⱼ` be the vertex of the chart `j`. Then `T m - T sⱼ` is the divisor of the rational function `xᵐ / x^sⱼ`. -/
theorem isDivOn_flopBaseMono (j : Fin 4) {m : flopBaseMonoid} (hm : flopBaseDeg m = 1) :
    IsDivOn (flopBaseTorus k (fun x => (m.1 x : ℤ)) -
      flopBaseTorus k (fun x => (flopBaseGenVec j.castSucc x : ℤ)))
      ((flopBaseSpaceChart k j).fn (flopBaseMono k j m.1)) Set.univ := by
  refine ⟨(flopBaseSpaceChart k j).fn_ne_zero (flopBaseMono_ne_zero j m.1), fun P _ => ?_⟩
  obtain ⟨c, hc⟩ := exists_mem_range_flopBaseChart_primeDivisor P
  obtain ⟨Q, rfl⟩ := (flopBaseSpaceChart k c).exists_eq_divisor hc
  have h := fn_flopBaseMono_mul (k := k) j c hm
  have h1 := (flopBaseSpaceChart k j).fn_ne_zero (flopBaseMono_ne_zero j m.1)
  have h2 := (flopBaseSpaceChart k c).fn_ne_zero (flopBaseMono_ne_zero c (flopBaseGenVec j.castSucc))
  have h3 : ordAt ((flopBaseSpaceChart k j).fn (flopBaseMono k j m.1) *
      (flopBaseSpaceChart k c).fn (flopBaseMono k c (flopBaseGenVec j.castSucc)))
      ((flopBaseSpaceChart k c).divisor Q) =
      ordAt ((flopBaseSpaceChart k c).fn (flopBaseMono k c m.1))
        ((flopBaseSpaceChart k c).divisor Q) := by
    rw [h]
  rw [ordAt_mul h1 h2, ordAt_fn_flopBaseMono, ordAt_fn_flopBaseMono] at h3
  rw [Finsupp.sub_apply, ← h3]
  ring

end Transition

/-! ## Ampleness -/

section Ample

variable (k) in
/-- The rational function `xˢⁱ / xˢⁱ'` of two vertices `i` and `i'`, through the chart `0`. -/
def flopBaseRatio (i i' : Fin 5) : FF (flopBase k) :=
  (flopBaseSpaceChart k 0).fn (flopBaseMono k 0 (flopBaseGenVec i)) *
    (flopBaseSpaceChart k 0).fn (flopBaseMono k 0 (flopBaseGenVec i')) ^ (-1 : ℤ)

/-- The divisor of `xˢⁱ / xˢⁱ'` is `T sᵢ - T sᵢ'`. -/
theorem isDivOn_flopBaseRatio (i i' : Fin 5) :
    IsDivOn (flopBaseTorus k (fun x => (flopBaseGenVec i x : ℤ)) -
      flopBaseTorus k (fun x => (flopBaseGenVec i' x : ℤ))) (flopBaseRatio k i i') Set.univ := by
  have h := isDivOn_flopBaseMono (k := k) 0 (flopBaseDeg_gen i)
  have h' := isDivOn_flopBaseMono (k := k) 0 (flopBaseDeg_gen i')
  rw [flopBaseGen_val] at h h'
  have h'' := h.mul (h'.zpow (-1))
  rw [neg_smul, one_smul, ← sub_eq_add_neg, sub_sub_sub_cancel_right] at h''
  exact h''

/-- A point `y` of `Z` is in `Uᵢ` exactly when no torus divisor with a positive exponent in the vertex `sᵢ` specializes to `y`. -/
theorem mem_flopBaseOpen_iff_forall (i : Fin 5) (y : (flopBase k).toScheme) :
    y ∈ flopBaseOpen k i ↔ ∀ P : PrimeDivisor (flopBase k), P.1 ⤳ y →
      flopBaseTorus k (fun x => (flopBaseGenVec i x : ℤ)) P = 0 := by
  refine ⟨fun hy P hP => flopBaseTorus_gen_eq_zero i (hP.mem_open (flopBaseOpen k i).isOpen hy),
    fun h => ?_⟩
  by_contra hy
  have hne : ∀ x, (flopBaseTorusPrime k x).1 ⤳ y → flopBaseGenVec i x = 0 := fun x hx => by
    have h0 := h _ hx
    rwa [flopBaseTorus_apply_prime, Nat.cast_eq_zero] at h0
  by_cases hc : ∃ c, y ∈ Set.range (flopBaseChart k c)
  · obtain ⟨c, hc⟩ := hc
    obtain ⟨l, hl, hsp⟩ := exists_specializes_flopBaseTorusPrime hc hy
    exact hl (hne _ hsp)
  · push Not at hc
    have hi : i ≠ 4 := by
      rintro rfl
      rcases exists_mem_range_flopBaseChart k y with ⟨c, hc'⟩ | h4
      · exact hc c hc'
      · exact hy ((mem_range_flopBaseApexChart_iff y).mp h4)
    have h1 := hne 1 (specializes_flopBaseTorusPrime_of_forall hc (Or.inl rfl))
    have h3 := hne 3 (specializes_flopBaseTorusPrime_of_forall hc (Or.inr rfl))
    revert hi h1 h3
    fin_cases i <;> decide

/-- The divisor `T s₄ = D₀` of the apex is Cartier: on `Uᵢ`, it is the divisor of `xˢ⁴ / xˢⁱ`. -/
theorem isCartier_flopBaseTorus :
    IsCartier (flopBaseTorus k (fun x => (flopBaseGenVec 4 x : ℤ))) := fun x => by
  obtain ⟨i, hi⟩ := exists_mem_flopBaseOpen x
  have h := isDivOn_flopBaseRatio (k := k) 4 i
  refine ⟨flopBaseOpen k i, hi, flopBaseRatio k 4 i, h.1, fun P hP => ?_⟩
  rw [← h.2 P trivial, Finsupp.sub_apply, flopBaseTorus_gen_eq_zero i hP, sub_zero]

/-- The divisor `T s₄ = D₀` of the apex, the base `z = 0` of `Q`, is ample relative to the structure morphism `Z → Spec k`. Near a point of `Uᵢ`, the section `xˢⁱ / xˢ⁴` of `T s₄` has the divisor `T sᵢ`, and its nonvanishing locus is `Uᵢ`. -/
theorem isRelAmple_flopBaseTorus :
    IsRelAmple (flopBaseTorus k (fun x => (flopBaseGenVec 4 x : ℤ))) (flopBase k).str := by
  refine ⟨isCartier_flopBaseTorus, fun V _ => ⟨isCartier_flopBaseTorus, fun x hx => ?_⟩⟩
  have hW : ∀ y, y ∈ (flopBase k).str ⁻¹ᵁ V := fun y => by
    change (flopBase k).str y ∈ V
    rw [Subsingleton.elim ((flopBase k).str y) ((flopBase k).str x)]
    exact hx
  obtain ⟨i, hi⟩ := exists_mem_flopBaseOpen x
  have hN : ∀ y, y ∈ nonvanishing (flopBaseTorus k (fun x => (flopBaseGenVec i x : ℤ)))
      ((flopBase k).str ⁻¹ᵁ V) ↔ y ∈ flopBaseOpen k i := fun y =>
    (and_iff_right (hW y)).trans (mem_flopBaseOpen_iff_forall i y).symm
  refine ⟨1, one_pos, flopBaseRatio k i 4, flopBaseTorus k (fun x => (flopBaseGenVec i x : ℤ)),
    ?_, fun P _ => flopBaseTorus_nonneg _ P, (hN x).mpr hi, flopBaseOpen k i,
    isAffineOpen_flopBaseOpen i, ?_⟩
  · rw [Nat.cast_one, one_smul]
    exact (isDivOn_flopBaseRatio i 4).mono (Set.subset_univ _)
  · ext y
    exact (hN y).symm

/-- The projective cone `Z` is projective. -/
theorem isProjective_flopBase : IsProjective (flopBase k) :=
  ⟨isProper_flopBase k, _, isRelAmple_flopBaseTorus⟩

end Ample

end MinimalModel
