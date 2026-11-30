/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.AffinePlaneDivisors
import MinimalModel.Fidelity.BlowUpPlane
import MinimalModel.ForMathlib.MvPolynomialMonomial

/-!
# Divisors on the blow-up of the projective plane at a point

This file studies the divisors of the blow-up `F₁` of the projective plane `ℙ²` at a point (`MinimalModel.blowUpPlane`).

* Each chart `𝔸² → F₁` gives the prime divisors of `F₁` in its range (`MinimalModel.blowUpChartDivisor`), and it keeps the order of rational functions (`MinimalModel.ordAt_blowUpChartDivisor`).
* The exceptional curve `E` (`MinimalModel.blowUpExceptional`) is the curve `e = 0` in the Cox coordinates `a, b, c, e`. The fibre `F` (`MinimalModel.blowUpFibre`) is the curve `c = 0`. It is the strict transform of a line through the point that is blown up.
* The chart `0` is an open subset `𝔸²` of `F₁`, and its complement is `E ∪ F`. So each prime divisor of `F₁` is `E`, `F` or comes from a prime divisor of `𝔸²` (`MinimalModel.eq_blowUpExceptional_or_blowUpFibre_or_exists`).
* Each divisor `D` of `F₁` is linearly equivalent to `a E + b F` for some integers `a` and `b` (`MinimalModel.exists_isPrincipal_sub_blowUp`), because `k[T₀, T₁]` is a unique factorization domain.
* Each divisor of `F₁` is Cartier (`MinimalModel.isCartier_blowUpPlane`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order HomogeneousLocalization AddMonoidAlgebra

noncomputable section

namespace MinimalModel

/-! ## The charts and the prime divisors -/

section Charts

variable (k : Type u) [Field k]

/-- The chart `c` is an open immersion into the scheme of `blowUpPlane k`. -/
instance isOpenImmersion_blowUpChart' (c : Fin 4) :
    @IsOpenImmersion (affinePlane k).toScheme (blowUpPlane k).toScheme (blowUpChart k c) :=
  inferInstanceAs (IsOpenImmersion (blowUpChart k c))

/-- The isomorphism of the function field of `F₁` with the function field of the chart `c`. -/
def blowUpChartEquiv (c : Fin 4) : FF (blowUpPlane k) ≃+* FF (affinePlane k) :=
  functionFieldEquivOfIsOpenImmersion (blowUpChart k c)

variable {k}

/-- The prime divisor of `F₁` given by a prime divisor `Q` of the chart `c`. -/
def blowUpChartDivisor (c : Fin 4) (Q : PrimeDivisor (affinePlane k)) :
    PrimeDivisor (blowUpPlane k) :=
  ⟨blowUpChart k c Q.1, (coheight_isOpenImmersion (blowUpChart k c) Q.1).trans Q.2⟩

/-- The chart `c` is injective on prime divisors. -/
theorem blowUpChartDivisor_injective (c : Fin 4) :
    Function.Injective (blowUpChartDivisor (k := k) c) := fun a b h => by
  have h' := congrArg Subtype.val h
  exact Subtype.ext ((blowUpChart k c).isOpenEmbedding.injective h')

/-- The order of a rational function along `blowUpChartDivisor c Q` is its order along `Q` on the chart `c`. -/
theorem ordAt_blowUpChartDivisor (c : Fin 4) (Q : PrimeDivisor (affinePlane k))
    (φ : FF (blowUpPlane k)) :
    ordAt φ (blowUpChartDivisor c Q) = ordAt (blowUpChartEquiv k c φ) Q :=
  ordAt_isOpenImmersion (X := blowUpPlane k) (blowUpChart k c) rfl φ

/-- A prime divisor of `F₁` in the range of the chart `c` comes from a prime divisor of the chart. -/
theorem exists_eq_blowUpChartDivisor (c : Fin 4) {P : PrimeDivisor (blowUpPlane k)}
    (h : P.1 ∈ Set.range (blowUpChart k c)) :
    ∃ Q : PrimeDivisor (affinePlane k), P = blowUpChartDivisor c Q := by
  obtain ⟨y, hy⟩ := h
  have hQ : coheight y = 1 := by
    rw [← coheight_isOpenImmersion (blowUpChart k c) y]
    exact (congrArg coheight hy).trans P.2
  exact ⟨⟨y, hQ⟩, Subtype.ext hy.symm⟩

/-- The preimage under the chart `c` of the open set where the generator `gᵢ` does not vanish is the open set where the monomial `∏ Tₗ ^ (uₗ gᵢ)` does not vanish. -/
theorem blowUpChart_preimage_basicOpen (c : Fin 4) (i : Fin 5) :
    blowUpChart k c ⁻¹ᵁ Proj.basicOpen (blowUpGrading k) (single (blowUpGen i) (1 : k)) =
      PrimeSpectrum.basicOpen
        ((blowUpAwayChart c).dehomogenize (single (blowUpGen i) (1 : k))) := by
  change blowUpChartSpec k c ⁻¹ᵁ _ = _
  rw [blowUpChartSpec, Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen (blowUpGrading k)
    (blowUpAwayChart c).single_s_mem one_pos (single_blowUpGen_mem k i) one_pos,
    SpecMap_preimage_basicOpen]
  congr 1
  change ((blowUpAwayChart c).awayEquiv (k := k)).symm _ = _
  rw [AwayChart.awayEquiv_symm_apply, AwayChart.awayToMv_mk, pow_one]

/-- A point of the chart `c` lies in the range of the chart `c'` exactly when the monomial `∏ Tₗ ^ (uₗ s')` is not in its prime ideal, where `s'` is the vertex of the chart `c'`. -/
theorem blowUpChart_mem_range_iff (c c' : Fin 4) (y : (affinePlane k).toScheme) :
    blowUpChart k c y ∈ Set.range (blowUpChart k c') ↔
      MvPolynomial.monomial ((blowUpAwayChart c).expMap (blowUpGen c'.castSucc)) (1 : k) ∉
        (toPlanePrime y).asIdeal := by
  change blowUpChart k c y ∈ ((blowUpChart k c').opensRange : Set (BlP2 k)) ↔ _
  rw [opensRange_blowUpChart k c']
  change y ∈ blowUpChart k c ⁻¹ᵁ
    Proj.basicOpen (blowUpGrading k) (single (blowUpGen c'.castSucc) (1 : k)) ↔ _
  rw [blowUpChart_preimage_basicOpen, AwayChart.dehomogenize_single]
  rfl

/-- Let `P` be a prime divisor in the chart `c` and not in the chart `c'`. Then `P` is a line `Tₗ = 0` of the chart `c`, where the vertex of the chart `c'` has a positive exponent `uₗ`. -/
theorem exists_eq_blowUpChartDivisor_coord {c c' : Fin 4} {P : PrimeDivisor (blowUpPlane k)}
    (hc : P.1 ∈ Set.range (blowUpChart k c)) (hP : P.1 ∉ Set.range (blowUpChart k c')) :
    ∃ l, (blowUpAwayChart c).u l (blowUpGen c'.castSucc) ≠ 0 ∧
      P = blowUpChartDivisor c (coordDivisor k l) := by
  obtain ⟨Q, rfl⟩ := exists_eq_blowUpChartDivisor c hc
  change blowUpChart k c Q.1 ∉ _ at hP
  rw [blowUpChart_mem_range_iff, not_not] at hP
  have := (toPlanePrime Q.1).isPrime
  obtain ⟨l, hl, hX⟩ := MvPolynomial.exists_X_mem_of_monomial_mem hP
  refine ⟨l, by rwa [← AwayChart.expMap_apply], ?_⟩
  have hle : (toPlanePrime (coordDivisor k l).1).asIdeal ≤ (toPlanePrime Q.1).asIdeal := by
    change Ideal.span {MvPolynomial.X l} ≤ _
    rw [Ideal.span_singleton_le_iff_mem]
    exact hX
  rw [PrimeDivisor.eq_of_specializes ((PrimeSpectrum.le_iff_specializes
    (toPlanePrime (coordDivisor k l).1) (toPlanePrime Q.1)).mp hle)]

/-- The line `Tₗ = 0` of the chart `c` is in the chart `c'` exactly when the vertex of the chart `c'` has the exponent `uₗ = 0`. -/
theorem blowUpChartDivisor_coord_mem_iff (c c' : Fin 4) (l : Fin 2) :
    (blowUpChartDivisor c (coordDivisor k l)).1 ∈ Set.range (blowUpChart k c') ↔
      (blowUpAwayChart c).u l (blowUpGen c'.castSucc) = 0 := by
  change blowUpChart k c (coordDivisor k l).1 ∈ _ ↔ _
  rw [blowUpChart_mem_range_iff, ← AwayChart.expMap_apply]
  change _ ∉ Ideal.span {MvPolynomial.X l} ↔ _
  rw [MvPolynomial.monomial_mem_span_X_iff, not_not]

end Charts

/-! ## The exceptional curve and the fibre -/

section Curves

variable {k : Type u} [Field k]

variable (k) in
/-- The exceptional curve `E` of `F₁`. It is the curve `e = 0`, that is the line `T₀ = 0` of the chart `2` at the vertex `a c`. -/
def blowUpExceptional : PrimeDivisor (blowUpPlane k) :=
  blowUpChartDivisor 2 (coordDivisor k 0)

variable (k) in
/-- The fibre `F` of `F₁`. It is the curve `c = 0`, that is the line `T₁ = 0` of the chart `1` at the vertex `b² e`. -/
def blowUpFibre : PrimeDivisor (blowUpPlane k) :=
  blowUpChartDivisor 1 (coordDivisor k 1)

/-- The exceptional curve `E` is not in the chart `0`. -/
theorem blowUpExceptional_notMem : (blowUpExceptional k).1 ∉ Set.range (blowUpChart k 0) :=
  fun h => absurd ((blowUpChartDivisor_coord_mem_iff 2 0 0).mp h) (by decide)

/-- The fibre `F` is not in the chart `0`. -/
theorem blowUpFibre_notMem : (blowUpFibre k).1 ∉ Set.range (blowUpChart k 0) :=
  fun h => absurd ((blowUpChartDivisor_coord_mem_iff 1 0 1).mp h) (by decide)

/-- The exceptional curve `E` is not the fibre `F`, because `F` is not in the chart `2`. -/
theorem blowUpExceptional_ne_blowUpFibre : blowUpExceptional k ≠ blowUpFibre k := by
  intro h
  have hmem : (blowUpFibre k).1 ∈ Set.range (blowUpChart k 2) := by
    rw [← h]
    exact ⟨(coordDivisor k 0).1, rfl⟩
  exact absurd ((blowUpChartDivisor_coord_mem_iff 1 2 1).mp hmem) (by decide)

/-- The exceptional curve `E` does not come from the chart `0`. -/
theorem blowUpExceptional_ne (Q : PrimeDivisor (affinePlane k)) :
    blowUpExceptional k ≠ blowUpChartDivisor 0 Q :=
  fun h => blowUpExceptional_notMem ⟨Q.1, (congrArg Subtype.val h).symm⟩

/-- The fibre `F` does not come from the chart `0`. -/
theorem blowUpFibre_ne (Q : PrimeDivisor (affinePlane k)) : blowUpFibre k ≠ blowUpChartDivisor 0 Q :=
  fun h => blowUpFibre_notMem ⟨Q.1, (congrArg Subtype.val h).symm⟩

/-- A prime divisor of `F₁` that is in the chart `1` or `2` and not in the chart `0` is `E` or `F`. -/
private theorem eq_of_notMem_of_mem {P : PrimeDivisor (blowUpPlane k)}
    (hP : P.1 ∉ Set.range (blowUpChart k 0)) {c : Fin 4} (hc : c = 1 ∨ c = 2)
    (hPc : P.1 ∈ Set.range (blowUpChart k c)) : P = blowUpExceptional k ∨ P = blowUpFibre k := by
  obtain ⟨l, hl, rfl⟩ := exists_eq_blowUpChartDivisor_coord hPc hP
  rcases hc with rfl | rfl <;> fin_cases l
  · exact absurd rfl hl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact absurd rfl hl

/-- A prime divisor of `F₁` that is not in the chart `0` is the exceptional curve `E` or the fibre `F`. -/
theorem eq_of_notMem_range_blowUpChart_zero {P : PrimeDivisor (blowUpPlane k)}
    (hP : P.1 ∉ Set.range (blowUpChart k 0)) : P = blowUpExceptional k ∨ P = blowUpFibre k := by
  obtain ⟨c, hc⟩ := exists_mem_range_blowUpChart k P.1
  fin_cases c
  · exact absurd hc hP
  · exact eq_of_notMem_of_mem hP (Or.inl rfl) hc
  · exact eq_of_notMem_of_mem hP (Or.inr rfl) hc
  · obtain ⟨l, -, rfl⟩ := exists_eq_blowUpChartDivisor_coord hc hP
    fin_cases l
    · exact eq_of_notMem_of_mem hP (Or.inr rfl) ((blowUpChartDivisor_coord_mem_iff 3 2 0).mpr rfl)
    · exact eq_of_notMem_of_mem hP (Or.inl rfl) ((blowUpChartDivisor_coord_mem_iff 3 1 1).mpr rfl)

/-- A prime divisor of `F₁` is the exceptional curve `E`, the fibre `F`, or comes from a prime divisor of the open subset `𝔸²` of the chart `0`. -/
theorem eq_blowUpExceptional_or_blowUpFibre_or_exists (P : PrimeDivisor (blowUpPlane k)) :
    P = blowUpExceptional k ∨ P = blowUpFibre k ∨
      ∃ Q : PrimeDivisor (affinePlane k), P = blowUpChartDivisor 0 Q := by
  by_cases hP : P.1 ∈ Set.range (blowUpChart k 0)
  · exact Or.inr (Or.inr (exists_eq_blowUpChartDivisor 0 hP))
  · exact (eq_of_notMem_range_blowUpChart_zero hP).imp_right Or.inl

end Curves

/-! ## Linear equivalence -/

section Divisors

variable {k : Type u} [Field k]

/-- The rational function on `F₁` given by a polynomial `f` on the chart `0`. -/
def blowUpFun (f : PlaneRing k) : FF (blowUpPlane k) :=
  (blowUpChartEquiv k 0).symm (algebraMap (PlaneRing k) (FF (affinePlane k)) f)

/-- Let `p` generate the prime ideal of a prime divisor `Q` of the chart `0`. Then the divisor of `blowUpFun p` is `Q + m E + n F`, where `m` and `n` are the orders of `blowUpFun p` along `E` and `F`. -/
theorem isDivOn_blowUpFun {Q : PrimeDivisor (affinePlane k)} {p : PlaneRing k}
    (h : Ideal.span {p} = (toPlanePrime Q.1).asIdeal) :
    IsDivOn (Finsupp.single (blowUpChartDivisor 0 Q) 1 +
      ordAt (blowUpFun p) (blowUpExceptional k) • Finsupp.single (blowUpExceptional k) 1 +
      ordAt (blowUpFun p) (blowUpFibre k) • Finsupp.single (blowUpFibre k) 1)
      (blowUpFun p) Set.univ := by
  classical
  have hD := isDivOn_algebraMap_plane h
  have hEF := blowUpExceptional_ne_blowUpFibre (k := k)
  refine ⟨fun h0 => hD.1 ((blowUpChartEquiv k 0).symm.injective (h0.trans (map_zero _).symm)),
    fun P _ => ?_⟩
  rcases eq_blowUpExceptional_or_blowUpFibre_or_exists P with rfl | rfl | ⟨Q', rfl⟩
  · have hE := blowUpExceptional_ne Q
    simp [hE, hEF]
  · have hF := blowUpFibre_ne Q
    simp [hF, hEF.symm]
  · have hE := blowUpExceptional_ne Q'
    have hF := blowUpFibre_ne Q'
    rw [ordAt_blowUpChartDivisor, blowUpFun, RingEquiv.apply_symm_apply, ← hD.2 Q' trivial]
    simp [Finsupp.single_apply, hE, hF, (blowUpChartDivisor_injective 0).eq_iff]

/-- The zero divisor is the divisor of `1`. -/
private theorem isDivOn_zero_one_univ {X : NormalVariety k} :
    IsDivOn (0 : Divisor ℤ X) 1 Set.univ :=
  ⟨one_ne_zero, fun P _ => by rw [Finsupp.zero_apply, ordAt_one]⟩

/-- Each prime divisor `P` of `F₁` is linearly equivalent to `a E + b F` for some integers `a` and `b`. -/
theorem exists_isPrincipal_single_sub_blowUp (P : PrimeDivisor (blowUpPlane k)) :
    ∃ a b : ℤ, IsPrincipal (Finsupp.single P 1 - a • Finsupp.single (blowUpExceptional k) 1 -
      b • Finsupp.single (blowUpFibre k) 1) := by
  rcases eq_blowUpExceptional_or_blowUpFibre_or_exists P with rfl | rfl | ⟨Q, rfl⟩
  · refine ⟨1, 0, 1, ?_⟩
    rw [one_smul, zero_smul, sub_self, sub_zero]
    exact isDivOn_zero_one_univ
  · refine ⟨0, 1, 1, ?_⟩
    rw [one_smul, zero_smul, sub_zero, sub_self]
    exact isDivOn_zero_one_univ
  · refine ⟨-ordAt (blowUpFun (planeGen Q)) (blowUpExceptional k),
      -ordAt (blowUpFun (planeGen Q)) (blowUpFibre k), blowUpFun (planeGen Q), ?_⟩
    rw [neg_smul, neg_smul, sub_neg_eq_add, sub_neg_eq_add]
    exact isDivOn_blowUpFun (span_planeGen Q)

/-- Each divisor `D` of `F₁` is linearly equivalent to `a E + b F` for some integers `a` and `b`, where `E` is the exceptional curve and `F` is the fibre. -/
theorem exists_isPrincipal_sub_blowUp (D : Divisor ℤ (blowUpPlane k)) :
    ∃ a b : ℤ, IsPrincipal (D - a • Finsupp.single (blowUpExceptional k) 1 -
      b • Finsupp.single (blowUpFibre k) 1) := by
  induction D using Finsupp.induction_linear with
  | zero =>
    refine ⟨0, 0, 1, ?_⟩
    rw [zero_smul, zero_smul, sub_zero, sub_zero]
    exact isDivOn_zero_one_univ
  | add D D' hD hD' =>
    obtain ⟨a, b, φ, hφ⟩ := hD
    obtain ⟨a', b', ψ, hψ⟩ := hD'
    refine ⟨a + a', b + b', φ * ψ, ?_⟩
    convert hφ.mul hψ using 1
    rw [add_smul, add_smul]
    abel
  | single P n =>
    obtain ⟨a, b, φ, hφ⟩ := exists_isPrincipal_single_sub_blowUp P
    refine ⟨n * a, n * b, φ ^ n, ?_⟩
    convert hφ.zpow n using 1
    simp only [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]

/-! ## Cartier divisors -/

/-- Each prime divisor of `F₁` is the divisor of a rational function on the chart `c`. -/
theorem exists_isDivOn_single_blowUpChart (c : Fin 4) (P : PrimeDivisor (blowUpPlane k)) :
    ∃ φ, IsDivOn (Finsupp.single P 1) φ (Set.range (blowUpChart k c)) := by
  classical
  by_cases hP : P.1 ∈ Set.range (blowUpChart k c)
  · obtain ⟨Q, rfl⟩ := exists_eq_blowUpChartDivisor c hP
    have hD := isDivOn_algebraMap_plane (span_planeGen Q)
    refine ⟨(blowUpChartEquiv k c).symm
      (algebraMap (PlaneRing k) (FF (affinePlane k)) (planeGen Q)),
      fun h => hD.1 ((blowUpChartEquiv k c).symm.injective (h.trans (map_zero _).symm)),
      fun P' hP' => ?_⟩
    obtain ⟨Q', rfl⟩ := exists_eq_blowUpChartDivisor c hP'
    rw [ordAt_blowUpChartDivisor, RingEquiv.apply_symm_apply, ← hD.2 Q' trivial,
      Finsupp.single_apply, Finsupp.single_apply, (blowUpChartDivisor_injective c).eq_iff]
  · refine ⟨1, one_ne_zero, fun P' hP' => ?_⟩
    rw [ordAt_one, Finsupp.single_eq_of_ne']
    rintro rfl
    exact hP hP'

/-- Each divisor of `F₁` is Cartier. -/
theorem isCartier_blowUpPlane (D : Divisor ℤ (blowUpPlane k)) : IsCartier D := fun x => by
  obtain ⟨c, hc⟩ := exists_mem_range_blowUpChart k x
  obtain ⟨φ, hφ⟩ := exists_isDivOn_of_single (exists_isDivOn_single_blowUpChart c) D
  exact ⟨(blowUpChart k c).opensRange, hc, φ, hφ⟩

end Divisors

end MinimalModel
