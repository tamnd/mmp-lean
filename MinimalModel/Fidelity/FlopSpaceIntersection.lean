/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.FlopSpaceDivisors
import MinimalModel.Fidelity.FlopSpaceChart
import MinimalModel.Fidelity.BlowUpPlaneIntersection

/-!
# Intersection numbers on the small resolution of the projective quadric cone

This file gives the intersection numbers of divisors and curves on the small resolution `X` of the projective quadric cone (`MinimalModel.flopSpace`). The method is the method of `MinimalModel/Fidelity/BlowUpPlaneIntersection.lean` for the blow-up `F₁` of `ℙ²`. Each divisor of `X` is linearly equivalent to `a D₃ + b D₄` (`MinimalModel.exists_isPrincipal_sub_flop`).

* Two classes: `D₁ - D₃`, `D₂ - D₄` and `D₀ - D₃ - D₄` are principal. So for each chart `c` there is a torus divisor `A_c` in the class of `D₃` and an effective torus divisor `M_c` in the class of `D₃ + D₄`, both with support off the chart `c` (`MinimalModel.isPrincipal_flopTorus_aVec_sub`, `MinimalModel.isPrincipal_flopTorus_mVec_sub`).
* The two degrees of a curve: let `C` be a curve of `X` and let `i` be the last chart that contains `C` (`MinimalModel.flopChartOf`). At each place `w` of `C`, take the order of the monomial of `A_i` (or of `M_i`) in a chart `j` that contains the centre of `w`. The sum of these orders, each times the degree of `w`, is `MinimalModel.flopADeg C` (or `MinimalModel.flopMDeg C`). They are the intersection numbers of `C` with `D₃` and with `D₃ + D₄`.
* Intersection numbers: let `k` have characteristic zero, and let `D - a D₃ - b D₄` be principal. Then `(a - b) · A(C) + b · M(C)` is the intersection number `D · C` (`MinimalModel.isIntersectionNumber_flopSpace`). The proof moves `D` to `(a - b) A_i + b M_i`, whose support does not meet the chart `i`.
* The intersection data: let `k` have characteristic zero. Each prime divisor `P` is linearly equivalent to `a D₃ + b D₄` (`MinimalModel.flopClass`). This gives an `IntersectionData` of `X` (`MinimalModel.flopIntersectionData`). The space of the curve classes is spanned by two classes.
* A degree is zero when the monomial is `1` in each chart that contains the curve (`MinimalModel.flopCurveDegree_eq_zero`).

The condition on the characteristic enters through the finite support of the orders in `IsIntersectionNumber`, as on `F₁`. It comes from `MinimalModel.Place.finite_lt_one_flopSpace` and `MinimalModel.Place.finite_one_lt_flopSpace`.
-/

universe u

open AlgebraicGeometry CategoryTheory Order MvPolynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## Two classes off each chart -/

section Classes

/-- The exponent vector of the torus divisor `A_c` in the class of `D₃` that does not meet the chart `c`. It is `D₃` for the charts `0`, `2` and `4`, and `D₁` for the charts `1`, `3` and `5`. -/
def flopAVec : Fin 6 → Fin 5 → ℕ :=
  ![![0, 0, 0, 1, 0], ![0, 1, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 1, 0, 0, 0], ![0, 0, 0, 1, 0],
    ![0, 1, 0, 0, 0]]

/-- The exponent vector of the torus divisor `M_c` in the class of `D₃ + D₄` that does not meet the chart `c`. It is `D₃ + D₄`, `D₁ + D₄`, `D₂ + D₃`, `D₁ + D₂`, `D₀` and `D₀` for the charts `0` to `5`. -/
def flopMVec : Fin 6 → Fin 5 → ℕ :=
  ![![0, 0, 0, 1, 1], ![0, 1, 0, 0, 1], ![0, 0, 1, 1, 0], ![0, 1, 1, 0, 0], ![1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0]]

/-- The lattice point `i` with `A_c - D₃ = T gᵢ - T g₀`. -/
def flopAPt : Fin 6 → Fin 8 :=
  ![0, 6, 0, 6, 0, 6]

/-- The lattice point `i` with `M_c - D₃ - D₄ = T gᵢ - T g₀`. -/
def flopMPt : Fin 6 → Fin 8 :=
  ![0, 6, 2, 7, 4, 4]

/-- The exponent vector of `A_c` is at most the vertex of the chart `c`. -/
theorem flopAVec_le (c : Fin 6) : flopAVec c ≤ flopGenVec (flopVertex c) := by
  intro x
  fin_cases c <;> fin_cases x <;> decide

/-- The exponent vector of `M_c` is at most the vertex of the chart `c`. -/
theorem flopMVec_le (c : Fin 6) : flopMVec c ≤ flopGenVec (flopVertex c) := by
  intro x
  fin_cases c <;> fin_cases x <;> decide

/-- The torus divisor of a difference of two vectors is the difference. -/
theorem flopTorus_sub (n n' : Fin 5 → ℤ) :
    flopTorus k (n - n') = flopTorus k n - flopTorus k n' := by
  simp only [flopTorus, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- The torus divisor of the vector `(0, 0, 0, a, b)` is `a D₃ + b D₄`. -/
theorem flopTorus_three_four (a b : ℤ) :
    flopTorus k ![0, 0, 0, a, b] = a • Finsupp.single (flopTorusPrime k 3) 1 +
      b • Finsupp.single (flopTorusPrime k 4) 1 := by
  rw [flopTorus, Fin.sum_univ_five]
  simp

/-- The zero divisor of `X` is principal. -/
theorem isPrincipal_zero_flop : IsPrincipal (0 : Divisor ℤ (flopSpace k)) :=
  ⟨1, one_ne_zero, fun P _ => by rw [Finsupp.zero_apply, ordAt_one]⟩

/-- The torus divisor `A_c` is linearly equivalent to `D₃`. -/
theorem isPrincipal_flopTorus_aVec_sub (c : Fin 6) :
    IsPrincipal (flopTorus k (fun x => (flopAVec c x : ℤ)) -
      Finsupp.single (flopTorusPrime k 3) 1) := by
  have e3 : Finsupp.single (flopTorusPrime k 3) (1 : ℤ) = flopTorus k ![0, 0, 0, 1, 0] := by
    rw [flopTorus_three_four, one_smul, zero_smul, add_zero]
  have e : flopTorus k (fun x => (flopAVec c x : ℤ)) - Finsupp.single (flopTorusPrime k 3) 1 =
      flopTorus k (fun x => (flopGenVec (flopAPt c) x : ℤ)) -
        flopTorus k (fun x => (flopGenVec 0 x : ℤ)) := by
    rw [e3, ← flopTorus_sub, ← flopTorus_sub]
    congr 1
    funext x
    fin_cases c <;> fin_cases x <;> decide
  rw [e]
  exact ⟨_, isDivOn_flopRatio (flopAPt c) 0⟩

/-- The torus divisor `M_c` is linearly equivalent to `D₃ + D₄`. -/
theorem isPrincipal_flopTorus_mVec_sub (c : Fin 6) :
    IsPrincipal (flopTorus k (fun x => (flopMVec c x : ℤ)) -
      (Finsupp.single (flopTorusPrime k 3) 1 + Finsupp.single (flopTorusPrime k 4) 1)) := by
  have e3 : Finsupp.single (flopTorusPrime k 3) (1 : ℤ) + Finsupp.single (flopTorusPrime k 4) 1 =
      flopTorus k ![0, 0, 0, 1, 1] := by
    rw [flopTorus_three_four, one_smul, one_smul]
  have e : flopTorus k (fun x => (flopMVec c x : ℤ)) -
      (Finsupp.single (flopTorusPrime k 3) 1 + Finsupp.single (flopTorusPrime k 4) 1) =
      flopTorus k (fun x => (flopGenVec (flopMPt c) x : ℤ)) -
        flopTorus k (fun x => (flopGenVec 0 x : ℤ)) := by
    rw [e3, ← flopTorus_sub, ← flopTorus_sub]
    congr 1
    funext x
    fin_cases c <;> fin_cases x <;> decide
  rw [e]
  exact ⟨_, isDivOn_flopRatio (flopMPt c) 0⟩

end Classes

/-! ## Germs of the torus monomials -/

section Germs

/-- The monomial `flopMono k c n` is not in the prime ideal of a point `y` of the chart `c` in the range of the chart `c'`, when `n ≤ s'` for the vertex `s'` of the chart `c'`. -/
theorem flopMono_notMem {c c' : Fin 6} {y : (affineSpace k 3).toScheme}
    (hy : flopChart k c y ∈ Set.range (flopChart k c')) {n : Fin 5 → ℕ}
    (hn : n ≤ flopGenVec (flopVertex c')) : flopMono k c n ∉ (AffSpace.toPrime y).asIdeal := by
  rw [mem_range_flopChart_iff, flopChart_mem_iff, monomial_expMap_eq_flopMono, flopGen_val] at hy
  refine fun h => hy ?_
  have hd : flopMono k c n ∣ flopMono k c (flopGenVec (flopVertex c')) :=
    mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ (hn _)) (pow_dvd_pow _ (hn _))) (pow_dvd_pow _ (hn _))
  exact Ideal.mem_of_dvd _ hd h

open Classical in
/-- The last chart that contains the point `x`. -/
def flopChartOf (x : (flopSpace k).toScheme) : Fin 6 :=
  if x ∈ Set.range (flopChart k 5) then 5 else if x ∈ Set.range (flopChart k 4) then 4 else
    if x ∈ Set.range (flopChart k 3) then 3 else if x ∈ Set.range (flopChart k 2) then 2 else
      if x ∈ Set.range (flopChart k 1) then 1 else 0

/-- The point `x` is in the chart `flopChartOf x`. -/
theorem mem_range_flopChartOf (x : (flopSpace k).toScheme) :
    x ∈ Set.range (flopChart k (flopChartOf x)) := by
  obtain ⟨c, hc⟩ := exists_mem_range_flopChart k x
  unfold flopChartOf
  split_ifs with h5 h4 h3 h2 h1
  · exact h5
  · exact h4
  · exact h3
  · exact h2
  · exact h1
  · fin_cases c
    · exact hc
    · exact absurd hc h1
    · exact absurd hc h2
    · exact absurd hc h3
    · exact absurd hc h4
    · exact absurd hc h5

/-- The last chart that contains a point of the chart `5` is the chart `5`. -/
theorem flopChartOf_of_mem_five {x : (flopSpace k).toScheme}
    (h : x ∈ Set.range (flopChart k 5)) : flopChartOf x = 5 := by
  unfold flopChartOf
  rw [if_pos h]

/-- The germ at `x` of the monomial `flopMono k j n` of the chart `j`. It is `1` when `x` is not in the chart `j`. -/
def flopGerm (x : (flopSpace k).toScheme) (j : Fin 6) (n : Fin 5 → ℕ) :
    (flopSpace k).toScheme.presheaf.stalk x :=
  open Classical in
  if h : x ∈ Set.range (flopChart k j) then
    (flopSpaceChart k j).germ h.choose (specializes_of_eq h.choose_spec.symm) (flopMono k j n)
  else 1

/-- At the point `y` of the chart `j`, the germ `flopGerm` is the germ of the monomial. -/
theorem flopGerm_of_mem {x : (flopSpace k).toScheme} {j : Fin 6} (n : Fin 5 → ℕ)
    {y : (affineSpace k 3).toScheme} (hy : flopChart k j y = x) :
    flopGerm x j n =
      (flopSpaceChart k j).germ y (specializes_of_eq hy.symm) (flopMono k j n) := by
  rw [flopGerm, dite_eq_left ⟨y, hy⟩]
  exact (flopSpaceChart k j).germ_eq _ _ _

/-- Let `n` be at most the vertex of the chart of `x`. Then the germ `flopGerm x j n` is a unit. -/
theorem isUnit_flopGerm (x : (flopSpace k).toScheme) (j : Fin 6) {n : Fin 5 → ℕ}
    (hn : n ≤ flopGenVec (flopVertex (flopChartOf x))) : IsUnit (flopGerm x j n) := by
  unfold flopGerm
  split_ifs with h
  · refine (flopSpaceChart k j).isUnit_germ _ _ (flopMono_notMem ?_ hn)
    rw [h.choose_spec]
    exact mem_range_flopChartOf x
  · exact isUnit_one

/-- The germ `flopGerm x j n` is the rational function `flopMono k j n` of the chart `j`. -/
theorem algebraMap_flopGerm {x : (flopSpace k).toScheme} {j : Fin 6}
    (h : x ∈ Set.range (flopChart k j)) (n : Fin 5 → ℕ) :
    algebraMap _ (FF (flopSpace k)) (flopGerm x j n) = (flopSpaceChart k j).fn (flopMono k j n) := by
  rw [flopGerm, dite_eq_left h, SpaceChart.algebraMap_germ]

/-- The residue of `flopGerm x j n` is not zero. -/
theorem residue_flopGerm_ne_zero (x : (flopSpace k).toScheme) (j : Fin 6) {n : Fin 5 → ℕ}
    (hn : n ≤ flopGenVec (flopVertex (flopChartOf x))) :
    (flopSpace k).toScheme.residue x (flopGerm x j n) ≠ 0 :=
  ((isUnit_flopGerm x j hn).map ((flopSpace k).toScheme.residue x).hom).ne_zero

end Germs

/-! ## The degrees of a curve -/

section Degree

variable {C : Curve (flopSpace k)}

/-- A centre of the place `w` of a curve of `X`. -/
def Place.flopCentre (w : Place C) : (flopSpace k).toScheme :=
  w.exists_isPlaceCentre_flopSpace.choose

/-- The point `Place.flopCentre w` is a centre of `w`. -/
theorem Place.isPlaceCentre_flopCentre (w : Place C) :
    ∃ h : C.1 ⤳ w.flopCentre, IsPlaceCentre w w.flopCentre h :=
  w.exists_isPlaceCentre_flopSpace.choose_spec

/-- The curve is in the chart of the centre of each of its places. -/
theorem mem_range_of_flopCentre (w : Place C) :
    C.1 ∈ Set.range (flopChart k (flopChartOf w.flopCentre)) := by
  obtain ⟨h, -⟩ := w.isPlaceCentre_flopCentre
  exact h.mem_open (flopChart k _).opensRange.isOpen (mem_range_flopChartOf _)

/-- The order at the place `w` of the monomial `flopMono k j n`, where `j` is the chart of the centre of `w`. -/
def flopOrder (w : Place C) (n : Fin 5 → ℕ) : ℤ :=
  -WithZero.log (w.1 ((flopSpace k).toScheme.residue C.1
    (flopGerm C.1 (flopChartOf w.flopCentre) n)))

/-- The degree of the curve `C` against the exponent vector `n`: the sum over the places `w` of `C` of the order of the monomial of `n` at `w`, times the degree of `w`. -/
def flopCurveDegree (C : Curve (flopSpace k)) (n : Fin 5 → ℕ) : ℤ :=
  ∑ᶠ w : Place C, flopOrder w n * (w.degree : ℤ)

/-- The degree of `C` against the vector `A_i` of its chart `i`. It is the intersection number of `C` with `D₃`. -/
def flopADeg (C : Curve (flopSpace k)) : ℤ :=
  flopCurveDegree C (flopAVec (flopChartOf C.1))

/-- The degree of `C` against the vector `M_i` of its chart `i`. It is the intersection number of `C` with `D₃ + D₄`. -/
def flopMDeg (C : Curve (flopSpace k)) : ℤ :=
  flopCurveDegree C (flopMVec (flopChartOf C.1))

/-- Let `k` have characteristic zero, and let `n` be at most the vertex of the chart of `C`. Then `flopOrder w n` is zero for all but finitely many places `w`. -/
theorem finite_support_flopOrder [CharZero k] (C : Curve (flopSpace k)) {n : Fin 5 → ℕ}
    (hn : n ≤ flopGenVec (flopVertex (flopChartOf C.1))) :
    (Function.support fun w : Place C => flopOrder w n).Finite := by
  refine (Set.finite_iUnion fun j => (Place.finite_lt_one_flopSpace
    (residue_flopGerm_ne_zero C.1 j hn)).union (Place.finite_one_lt_flopSpace
      (residue_flopGerm_ne_zero C.1 j hn))).subset fun w hw => ?_
  rw [Set.mem_iUnion]
  refine ⟨flopChartOf w.flopCentre, ?_⟩
  have hne : w.1 ((flopSpace k).toScheme.residue C.1
      (flopGerm C.1 (flopChartOf w.flopCentre) n)) ≠ 1 := fun h1 => hw (by
    change -WithZero.log _ = 0
    rw [h1, WithZero.log_one, neg_zero])
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- Let `k` have characteristic zero, and let `D - a D₃ - b D₄` be principal. Then `D · C = (a - b) A(C) + b M(C)`. The proof moves `D` to `(a - b) A_i + b M_i`, where `i` is the chart of `C`. Near the centre of a place `w` in the chart `j`, the local equation of this divisor is a product of powers of two monomials of the chart `j`. -/
theorem isIntersectionNumber_flopSpace [CharZero k] (D : Divisor ℤ (flopSpace k))
    (C : Curve (flopSpace k)) {a b : ℤ}
    (hD : IsPrincipal (D - a • Finsupp.single (flopTorusPrime k 3) 1 -
      b • Finsupp.single (flopTorusPrime k 4) 1)) :
    IsIntersectionNumber D C ((a - b) * flopADeg C + b * flopMDeg C) := by
  set i := flopChartOf C.1
  set n₁ := flopAVec i
  set n₂ := flopMVec i
  have hn₁ : n₁ ≤ flopGenVec (flopVertex i) := flopAVec_le i
  have hn₂ : n₂ ≤ flopGenVec (flopVertex i) := flopMVec_le i
  obtain ⟨φ, hφ⟩ := hD
  obtain ⟨ψ₁, hψ₁⟩ := isPrincipal_flopTorus_aVec_sub (k := k) i
  obtain ⟨ψ₂, hψ₂⟩ := isPrincipal_flopTorus_mVec_sub (k := k) i
  have hg := (hφ.zpow (-1)).mul ((hψ₁.zpow (a - b)).mul (hψ₂.zpow b))
  have hs₁ := finite_support_flopOrder C hn₁
  have hs₂ := finite_support_flopOrder C hn₂
  refine ⟨_, hg.1, fun w => (a - b) * flopOrder w n₁ + b * flopOrder w n₂,
    (hs₁.union hs₂).subset fun w hw => ?_, ?_, fun w => ?_⟩
  · by_contra h
    rw [Set.mem_union, not_or, Function.mem_support, Function.mem_support, not_not,
      not_not] at h
    exact hw (by
      change (a - b) * flopOrder w n₁ + b * flopOrder w n₂ = 0
      rw [h.1, h.2, mul_zero, mul_zero, add_zero])
  · have hf₁ : (Function.support fun w : Place C => flopOrder w n₁ * (w.degree : ℤ)).Finite :=
      hs₁.subset fun w hw h0 => hw (mul_eq_zero_of_left h0 _)
    have hf₂ : (Function.support fun w : Place C => flopOrder w n₂ * (w.degree : ℤ)).Finite :=
      hs₂.subset fun w hw h0 => hw (mul_eq_zero_of_left h0 _)
    rw [flopADeg, flopMDeg, flopCurveDegree, flopCurveDegree, mul_finsum, mul_finsum,
      ← finsum_add_distrib (hf₁.subset fun w hw h0 => hw (mul_eq_zero_of_right (a - b) h0))
        (hf₂.subset fun w hw h0 => hw (mul_eq_zero_of_right b h0))]
    exact finsum_congr fun w => by ring
  obtain ⟨h, hc⟩ := w.isPlaceCentre_flopCentre
  set j := flopChartOf w.flopCentre
  have hpU : w.flopCentre ∈ Set.range (flopChart k j) := mem_range_flopChartOf _
  have hCU : C.1 ∈ Set.range (flopChart k j) := mem_range_of_flopCentre w
  have hu₁ := isUnit_flopGerm C.1 j hn₁
  have hu₂ := isUnit_flopGerm C.1 j hn₂
  refine ⟨w.flopCentre, h, hc, (flopChart k j).opensRange, hpU,
    ↑(hu₁.unit ^ (a - b) * hu₂.unit ^ b), Units.isUnit _, fun Q hQ => ?_, ?_⟩
  · obtain ⟨Q', rfl⟩ := (flopSpaceChart k j).exists_eq_divisor hQ
    have hne₁ : algebraMap _ (FF (flopSpace k)) (flopGerm C.1 j n₁) ≠ 0 :=
      (hu₁.map (algebraMap _ (FF (flopSpace k)))).ne_zero
    have hne₂ : algebraMap _ (FF (flopSpace k)) (flopGerm C.1 j n₂) ≠ 0 :=
      (hu₂.map (algebraMap _ (FF (flopSpace k)))).ne_zero
    rw [Units.val_mul, map_mul, map_units_val_zpow, map_units_val_zpow, IsUnit.unit_spec,
      IsUnit.unit_spec, ordAt_mul (zpow_ne_zero _ hne₁) (zpow_ne_zero _ hne₂), ordAt_zpow hne₁,
      ordAt_zpow hne₂, algebraMap_flopGerm hCU, algebraMap_flopGerm hCU, ordAt_fn_flopMono,
      ordAt_fn_flopMono, ← hg.2 _ trivial]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
    ring
  · change w.1 ((flopSpace k).toScheme.residue C.1 ↑(hu₁.unit ^ (a - b) * hu₂.unit ^ b)) = _
    have hw₁ : w.1 ((flopSpace k).toScheme.residue C.1 (flopGerm C.1 j n₁)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (residue_flopGerm_ne_zero C.1 j hn₁)
    have hw₂ : w.1 ((flopSpace k).toScheme.residue C.1 (flopGerm C.1 j n₂)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (residue_flopGerm_ne_zero C.1 j hn₂)
    have key : ∀ v₁ v₂ : WithZero (Multiplicative ℤ), v₁ ≠ 0 → v₂ ≠ 0 →
        v₁ ^ (a - b) * v₂ ^ b =
          WithZero.exp (-((a - b) * -WithZero.log v₁ + b * -WithZero.log v₂)) :=
      fun v₁ v₂ h₁ h₂ => by
        rw [show -((a - b) * -WithZero.log v₁ + b * -WithZero.log v₂) =
            (a - b) • WithZero.log v₁ + b • WithZero.log v₂ by rw [smul_eq_mul, smul_eq_mul]; ring,
          WithZero.exp_add, WithZero.exp_zsmul, WithZero.exp_zsmul, WithZero.exp_log h₁,
          WithZero.exp_log h₂]
    rw [Units.val_mul, map_mul, map_units_val_zpow, map_units_val_zpow, IsUnit.unit_spec,
      IsUnit.unit_spec, map_mul, map_zpow₀, map_zpow₀]
    exact key _ _ hw₁ hw₂

/-- Let the monomial of `n` be `1` in each chart that contains `C`. Then the degree of `C` against `n` is zero. -/
theorem flopCurveDegree_eq_zero {n : Fin 5 → ℕ}
    (h : ∀ j, C.1 ∈ Set.range (flopChart k j) → flopMono k j n = 1) :
    flopCurveDegree C n = 0 := by
  rw [flopCurveDegree]
  refine (finsum_congr fun w => ?_).trans finsum_zero
  have hC := mem_range_of_flopCentre w
  rw [flopOrder, flopGerm, dite_eq_left hC, h _ hC, map_one, map_one, map_one, WithZero.log_one,
    neg_zero, zero_mul]

end Degree

/-! ## The intersection data -/

section Data

open Classical in
/-- The class `(a, b)` of a prime divisor `P` of `X`: `P` is linearly equivalent to `a D₃ + b D₄`. The class of `D₃` is `(1, 0)`, and the class of `D₄` is `(0, 1)`. -/
def flopClass (P : PrimeDivisor (flopSpace k)) : ℤ × ℤ :=
  if P = flopTorusPrime k 3 then (1, 0)
  else if P = flopTorusPrime k 4 then (0, 1)
  else ((exists_isPrincipal_single_sub_flop P).choose,
    (exists_isPrincipal_single_sub_flop P).choose_spec.choose)

/-- The class of `D₃` is `(1, 0)`. -/
theorem flopClass_three : flopClass (flopTorusPrime k 3) = (1, 0) := by
  rw [flopClass, ite_eq_left rfl]

/-- The class of `D₄` is `(0, 1)`. -/
theorem flopClass_four : flopClass (flopTorusPrime k 4) = (0, 1) := by
  rw [flopClass, ite_eq_right (flopTorusPrime_three_ne_four (k := k)).symm, ite_eq_left rfl]

/-- A prime divisor `P` is linearly equivalent to `a D₃ + b D₄`, where `(a, b)` is its class. -/
theorem isPrincipal_single_sub_flopClass (P : PrimeDivisor (flopSpace k)) :
    IsPrincipal (Finsupp.single P 1 - (flopClass P).1 • Finsupp.single (flopTorusPrime k 3) 1 -
      (flopClass P).2 • Finsupp.single (flopTorusPrime k 4) 1) := by
  by_cases h3 : P = flopTorusPrime k 3
  · subst h3
    rw [flopClass_three, one_smul, zero_smul, sub_self, sub_zero]
    exact isPrincipal_zero_flop
  by_cases h4 : P = flopTorusPrime k 4
  · subst h4
    rw [flopClass_four, one_smul, zero_smul, sub_zero, sub_self]
    exact isPrincipal_zero_flop
  rw [flopClass, ite_eq_right h3, ite_eq_right h4]
  exact (exists_isPrincipal_single_sub_flop P).choose_spec.choose_spec

variable (k) in
/-- The coefficient of `D₃` in the class of an integral divisor. -/
def flopClassThreeInt : Divisor ℤ (flopSpace k) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun P => (flopClass P).1

variable (k) in
/-- The coefficient of `D₄` in the class of an integral divisor. -/
def flopClassFourInt : Divisor ℤ (flopSpace k) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun P => (flopClass P).2

variable (k) in
/-- The coefficient of `D₃` in the class of an `ℝ`-divisor. -/
def flopClassThree : Divisor ℝ (flopSpace k) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun P => ((flopClass P).1 : ℝ)

variable (k) in
/-- The coefficient of `D₄` in the class of an `ℝ`-divisor. -/
def flopClassFour : Divisor ℝ (flopSpace k) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun P => ((flopClass P).2 : ℝ)

/-- The coefficient of `D₃` of an integral divisor as an `ℝ`-divisor. -/
theorem flopClassThree_toReal (D : Divisor ℤ (flopSpace k)) :
    flopClassThree k D.toReal = (flopClassThreeInt k D : ℝ) :=
  linearCombination_toReal _ D

/-- The coefficient of `D₄` of an integral divisor as an `ℝ`-divisor. -/
theorem flopClassFour_toReal (D : Divisor ℤ (flopSpace k)) :
    flopClassFour k D.toReal = (flopClassFourInt k D : ℝ) :=
  linearCombination_toReal _ D

/-- The coefficients of the class of a prime divisor `P`. -/
theorem flopClassInt_single (P : PrimeDivisor (flopSpace k)) (n : ℤ) :
    flopClassThreeInt k (Finsupp.single P n) = n * (flopClass P).1 ∧
      flopClassFourInt k (Finsupp.single P n) = n * (flopClass P).2 := by
  rw [flopClassThreeInt, flopClassFourInt, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, smul_eq_mul, smul_eq_mul]
  exact ⟨rfl, rfl⟩

/-- Each integral divisor `D` is linearly equivalent to `a D₃ + b D₄`, where `a` and `b` are the coefficients of its class. -/
theorem isPrincipal_sub_flopClass (D : Divisor ℤ (flopSpace k)) :
    IsPrincipal (D - flopClassThreeInt k D • Finsupp.single (flopTorusPrime k 3) 1 -
      flopClassFourInt k D • Finsupp.single (flopTorusPrime k 4) 1) := by
  induction D using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero, zero_smul, zero_smul, sub_zero, sub_zero]
    exact isPrincipal_zero_flop
  | add D D' hD hD' =>
    obtain ⟨φ, hφ⟩ := hD
    obtain ⟨ψ, hψ⟩ := hD'
    refine ⟨φ * ψ, ?_⟩
    convert hφ.mul hψ using 1
    rw [map_add, map_add, add_smul, add_smul]
    abel
  | single P n =>
    obtain ⟨φ, hφ⟩ := isPrincipal_single_sub_flopClass P
    refine ⟨φ ^ n, ?_⟩
    convert hφ.zpow n using 1
    obtain ⟨h3, h4⟩ := flopClassInt_single P n
    rw [h3, h4, smul_sub, smul_sub, smul_smul, smul_smul, Finsupp.smul_single_one P n]

variable (k) in
/-- Let `k` have characteristic zero. The intersection data of `X`: let `D` have the class `a D₃ + b D₄`. Then `D · C = a A(C) + b (M(C) - A(C))`. -/
def flopIntersectionData [CharZero k] : IntersectionData (flopSpace k) where
  dot D C := flopClassThree k D * (flopADeg C : ℝ) +
    flopClassFour k D * ((flopMDeg C : ℝ) - flopADeg C)
  dot_cartier D _ C := ⟨_, isIntersectionNumber_flopSpace D C (isPrincipal_sub_flopClass D), by
    rw [flopClassThree_toReal, flopClassFour_toReal]
    push_cast
    ring⟩
  dot_add D D' _ _ C := by
    rw [map_add, map_add]
    ring
  dot_smul r D _ C := by
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  finiteDim := by
    let v₃ : CurveSpace (flopSpace k) := fun D => flopClassThree k D.1
    let v₄ : CurveSpace (flopSpace k) := fun D => flopClassFour k D.1
    have : FiniteDimensional ℝ (Submodule.span ℝ ({v₃, v₄} : Set (CurveSpace (flopSpace k)))) :=
      FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
    refine Submodule.finiteDimensional_of_le
      (Submodule.span_le.mpr ?_ : _ ≤ Submodule.span ℝ ({v₃, v₄} : Set (CurveSpace (flopSpace k))))
    rintro _ ⟨C, rfl⟩
    rw [SetLike.mem_coe]
    have h3 : v₃ ∈ Submodule.span ℝ ({v₃, v₄} : Set (CurveSpace (flopSpace k))) :=
      Submodule.subset_span (Set.mem_insert v₃ {v₄})
    have h4 : v₄ ∈ Submodule.span ℝ ({v₃, v₄} : Set (CurveSpace (flopSpace k))) :=
      Submodule.subset_span (Set.mem_insert_of_mem v₃ rfl)
    convert Submodule.add_mem _
      (Submodule.smul_mem _ (flopADeg C : ℝ) h3)
      (Submodule.smul_mem _ ((flopMDeg C : ℝ) - flopADeg C) h4) using 1
    funext D
    change _ = _ * flopClassThree k D.1 + _ * flopClassFour k D.1
    ring

/-- The intersection number `D · C` on `X`. -/
theorem flopIntersectionData_dot [CharZero k] (D : Divisor ℝ (flopSpace k))
    (C : Curve (flopSpace k)) :
    (flopIntersectionData k).dot D C = flopClassThree k D * (flopADeg C : ℝ) +
      flopClassFour k D * ((flopMDeg C : ℝ) - flopADeg C) :=
  rfl

end Data

end MinimalModel
