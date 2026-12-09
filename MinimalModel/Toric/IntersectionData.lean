/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.IntersectionNumber

/-!
# The intersection data of a projective simplicial toric variety

This file builds the intersection data `IntersectionData X_Σ` of a projective simplicial fan `Σ` over an algebraically closed field of characteristic zero (step D2 of milestone S6).

The construction is general. Let `X` be a `ℚ`-factorial normal variety. Let each curve of `X` have a function field of one variable, and let each place of a curve have a centre on `X`. Let finitely many divisors `G i` generate the class group: each prime divisor `P` is linearly equivalent to `Σ b_P(i) G i`. Then `D ↦ Σ_P D(P) b_P(i)` is a linear map `B i`, and `D` is linearly equivalent to `Σ B i (D) G i` (`MinimalModel.isPrincipal_sub_sum_smul`). A common multiple `m` makes each `m G i` Cartier, and `m G i` has an intersection number `N i C` with each curve `C`. The intersection data is

  `D · C = Σ_i B i (D) N i C / m`

(`MinimalModel.intersectionDataOfGenerators`). It is linear in `D`, and the curve classes lie in the span of the finitely many functionals `B i`. On a Cartier divisor it is the intersection number, by the uniqueness of intersection numbers. Any intersection data takes these values on Cartier divisors (`MinimalModel.IntersectionData.dot_eq_of_isIntersectionNumber`).

On `X_Σ` the generators are the prime divisors `D_ρ` of the rays (`MinimalModel.Toric.Fan.exists_isPrincipal_single_sub_sum`): the map `Div_T(X_Σ) → Cl(X_Σ)` is onto. A simplicial fan gives a `ℚ`-factorial variety, and a projective fan gives a proper variety, whose places have centres. This gives `MinimalModel.Toric.Fan.intersectionData`.
-/

universe u

open AlgebraicGeometry

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

/-! ## Principal and Cartier divisors -/

/-- An integer multiple of a principal divisor is principal. -/
theorem IsPrincipal.zsmul {D : Divisor ℤ X} (h : IsPrincipal D) (n : ℤ) : IsPrincipal (n • D) :=
  let ⟨φ, hφ⟩ := h
  ⟨φ ^ n, hφ.zpow n⟩

/-- A finite sum of principal divisors is principal. -/
theorem IsPrincipal.sum {ι : Type*} (s : Finset ι) {D : ι → Divisor ℤ X}
    (h : ∀ i ∈ s, IsPrincipal (D i)) : IsPrincipal (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isPrincipal_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- An integer multiple of a Cartier divisor is Cartier. -/
theorem IsCartier.zsmul {D : Divisor ℤ X} (h : IsCartier D) (n : ℤ) : IsCartier (n • D) :=
  fun x =>
  let ⟨U, hx, φ, hφ⟩ := h x
  ⟨U, hx, φ ^ n, hφ.zpow n⟩

/-- On a `ℚ`-factorial variety, finitely many divisors have a common positive multiple that is Cartier: the product of their multiples. -/
theorem IsQFactorial.exists_isCartier_smul (hX : IsQFactorial X) {ι : Type*} [Fintype ι]
    (G : ι → Divisor ℤ X) : ∃ m : ℕ, 0 < m ∧ ∀ i, IsCartier ((m : ℤ) • G i) := by
  classical
  choose m hm hmG using fun i => hX (G i)
  refine ⟨∏ i, m i, Finset.prod_pos fun i _ => hm i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ m (Finset.mem_univ i), Nat.cast_mul,
    mul_comm (m i : ℤ), mul_smul]
  exact (hmG i).zsmul _

/-! ## Generators of the class group -/

/-- The real linear combination of the integer function `f` on an integral divisor is the integer linear combination. -/
theorem Divisor.linearCombination_toReal (f : PrimeDivisor X → ℤ) (D : Divisor ℤ X) :
    Finsupp.linearCombination ℝ (fun P => (f P : ℝ)) D.toReal =
      ((Finsupp.linearCombination ℤ f D : ℤ) : ℝ) := by
  unfold Divisor.toReal
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (h := fun P (a : ℝ) => a • (f P : ℝ)) (fun _ => zero_smul _ _),
    Finsupp.sum, Finsupp.sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [smul_eq_mul, Int.cast_mul]

/-- Let each prime divisor `P` be linearly equivalent to `Σ b_P(i) G i`. Then each divisor `D` is linearly equivalent to `Σ B i (D) G i`, where `B i (D) = Σ_P D(P) b_P(i)`. -/
theorem isPrincipal_sub_sum_smul {ι : Type*} [Fintype ι] (G : ι → Divisor ℤ X)
    (b : PrimeDivisor X → ι → ℤ)
    (hb : ∀ P, IsPrincipal (Finsupp.single P 1 - ∑ i, b P i • G i)) (D : Divisor ℤ X) :
    IsPrincipal (D - ∑ i, Finsupp.linearCombination ℤ (fun P => b P i) D • G i) := by
  induction D using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero, zero_smul, Finset.sum_const_zero, sub_zero]
    exact isPrincipal_zero
  | add D D' hD hD' =>
    have e : D + D' - ∑ i, Finsupp.linearCombination ℤ (fun P => b P i) (D + D') • G i =
        (D - ∑ i, Finsupp.linearCombination ℤ (fun P => b P i) D • G i) +
          (D' - ∑ i, Finsupp.linearCombination ℤ (fun P => b P i) D' • G i) := by
      simp only [map_add, add_smul, Finset.sum_add_distrib]
      abel
    rw [e]
    exact hD.add hD'
  | single P c =>
    have e : Finsupp.single P c -
        ∑ i, Finsupp.linearCombination ℤ (fun P => b P i) (Finsupp.single P c) • G i =
          c • (Finsupp.single P 1 - ∑ i, b P i • G i) := by
      simp only [Finsupp.linearCombination_single, smul_eq_mul, smul_sub, Finset.smul_sum,
        mul_smul, Finsupp.smul_single_one]
    rw [e]
    exact (hb P).zsmul c

/-! ## The intersection data -/

section Data

variable [IsAlgClosed k] [CharZero k] {ι : Type*} [Fintype ι]

/-- **The intersection data is determined on Cartier divisors.** If a curve `C` has a function field of one variable, then each intersection data gives each Cartier divisor `D` its intersection number with `C`. -/
theorem IntersectionData.dot_eq_of_isIntersectionNumber (I : IntersectionData X) {D : Divisor ℤ X}
    (hD : IsCartier D) {C : Curve X} (hC : C.IsOneVar) {d : ℤ}
    (hd : IsIntersectionNumber D C d) : I.dot D.toReal C = d := by
  obtain ⟨d', hd', h⟩ := I.dot_cartier D hD C
  rw [h, hd'.eq_of_isOneVar hC hd]

variable (hC : ∀ C : Curve X, C.IsOneVar)
  (hc : ∀ (C : Curve X) (w : Place C), ∃ p : X.toScheme, ∃ h : C.1 ⤳ p, IsPlaceCentre w p h)
  (hX : IsQFactorial X) (G : ι → Divisor ℤ X)
  (hG : ∀ P : PrimeDivisor X, ∃ b : ι → ℤ, IsPrincipal (Finsupp.single P 1 - ∑ i, b i • G i))

/-- The coefficients `b_P(i)` of the class of a prime divisor `P` in terms of the generators. -/
def genCoeff (P : PrimeDivisor X) : ι → ℤ := (hG P).choose

/-- A common positive multiple `m` of the generators that makes each `m G i` Cartier. -/
def genMult : ℕ := (hX.exists_isCartier_smul G).choose

omit [IsAlgClosed k] [CharZero k] in
/-- The common multiple is positive. -/
theorem genMult_pos : 0 < genMult hX G := (hX.exists_isCartier_smul G).choose_spec.1

omit [IsAlgClosed k] [CharZero k] in
/-- The divisor `m G i` is Cartier. -/
theorem isCartier_genMult_smul (i : ι) : IsCartier ((genMult hX G : ℤ) • G i) :=
  (hX.exists_isCartier_smul G).choose_spec.2 i

/-- The intersection number `N i C` of the Cartier divisor `m G i` with the curve `C`. -/
def genNum (i : ι) (C : Curve X) : ℤ :=
  ((isCartier_genMult_smul hX G i).exists_isIntersectionNumber (hC C) (hc C)).choose

omit [IsAlgClosed k] in
/-- The number `N i C` is the intersection number of `m G i` with `C`. -/
theorem isIntersectionNumber_genNum (i : ι) (C : Curve X) :
    IsIntersectionNumber ((genMult hX G : ℤ) • G i) C (genNum hC hc hX G i C) :=
  ((isCartier_genMult_smul hX G i).exists_isIntersectionNumber (hC C) (hc C)).choose_spec

/-- The intersection number of a Cartier divisor `D` with a curve `C` is `Σ_i B i (D) N i C / m`. The divisor `m D` is linearly equivalent to `Σ B i (D) (m G i)`, and the intersection numbers are linear and unique. -/
theorem isIntersectionNumber_eq_sum {D : Divisor ℤ X} {C : Curve X} {d : ℤ}
    (hd : IsIntersectionNumber D C d) :
    (d : ℝ) = ∑ i, ((Finsupp.linearCombination ℤ (fun P => genCoeff G hG P i) D : ℤ) : ℝ) *
      ((genNum hC hc hX G i C : ℝ) / genMult hX G) := by
  set m := genMult hX G
  set B : ι → ℤ := fun i => Finsupp.linearCombination ℤ (fun P => genCoeff G hG P i) D with hB
  have h1 : IsIntersectionNumber (∑ i, B i • ((m : ℤ) • G i)) C
      (∑ i, B i * genNum hC hc hX G i C) :=
    IsIntersectionNumber.sum Finset.univ (hc C) fun i _ =>
      (isIntersectionNumber_genNum hC hc hX G i C).zsmul (B i)
  have h2 : IsPrincipal ((m : ℤ) • D - ∑ i, B i • ((m : ℤ) • G i)) := by
    have := (isPrincipal_sub_sum_smul G (genCoeff G hG)
      (fun P => (hG P).choose_spec) D).zsmul m
    convert this using 1
    rw [smul_sub, Finset.smul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => smul_comm _ _ _)
  have h5 : (m : ℤ) * d = ∑ i, B i * genNum hC hc hX G i C :=
    (hd.zsmul m).eq_of_isOneVar (hC C) (h1.of_isPrincipal_sub h2)
  have h6 : ((m : ℤ) * d : ℤ) = ((∑ i, B i * genNum hC hc hX G i C : ℤ) : ℝ) := by rw [h5]
  push_cast at h6
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (genMult_pos hX G).ne'
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  rw [eq_div_iff hm0, ← h6]
  ring

/-- **The intersection data of a `ℚ`-factorial variety with finitely many generators of the class group.** Let each curve have a function field of one variable, and let each place of a curve have a centre. Then `D · C = Σ_i B i (D) N i C / m`, where `B i (D) = Σ_P D(P) b_P(i)`. -/
def intersectionDataOfGenerators : IntersectionData X where
  dot D C := ∑ i, Finsupp.linearCombination ℝ (fun P => (genCoeff G hG P i : ℝ)) D *
    ((genNum hC hc hX G i C : ℝ) / genMult hX G)
  dot_cartier D hD C := by
    obtain ⟨d, hd⟩ := hD.exists_isIntersectionNumber (hC C) (hc C)
    refine ⟨d, hd, ?_⟩
    simp only [Divisor.linearCombination_toReal]
    exact (isIntersectionNumber_eq_sum hC hc hX G hG hd).symm
  dot_add D D' _ _ C := by
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  dot_smul r D _ C := by
    simp only [map_smul, smul_eq_mul, mul_assoc, Finset.mul_sum]
  finiteDim := by
    let v : ι → CurveSpace X := fun i D =>
      Finsupp.linearCombination ℝ (fun P => (genCoeff G hG P i : ℝ)) D.1
    have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range v)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
    refine Submodule.finiteDimensional_of_le
      (Submodule.span_le.mpr ?_ : _ ≤ Submodule.span ℝ (Set.range v))
    rintro _ ⟨C, rfl⟩
    rw [SetLike.mem_coe]
    convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _
      ((genNum hC hc hX G i C : ℝ) / genMult hX G) (Submodule.subset_span (Set.mem_range_self i))
      using 1
    funext D
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The intersection number `D · C` of the intersection data from generators. -/
theorem intersectionDataOfGenerators_dot (D : Divisor ℝ X) (C : Curve X) :
    (intersectionDataOfGenerators hC hc hX G hG).dot D C =
      ∑ i, Finsupp.linearCombination ℝ (fun P => (genCoeff G hG P i : ℝ)) D *
        ((genNum hC hc hX G i C : ℝ) / genMult hX G) :=
  rfl

end Data

/-! ## Toric varieties -/

namespace Toric.Fan

attribute [local instance] NormalVariety.residueFieldAlgebra

variable {n : ℕ} (k : Type u) [Field k] {F : Fan n} (hF : F.cones.Nonempty)

/-- Each curve of `X_Σ` has a function field of one variable. -/
theorem isOneVar_curve (C : Curve (F.toNormalVariety k hF)) : C.IsOneVar :=
  let h := essFiniteType_and_trdeg_residueField k hF C
  ⟨h.1, h.2.le⟩

/-- **The prime divisors `D_ρ` generate the class group of `X_Σ`**: each prime divisor `P` is linearly equivalent to an integer combination `Σ b(ρ) D_ρ`. -/
theorem exists_isPrincipal_single_sub_sum (P : PrimeDivisor (F.toNormalVariety k hF)) :
    ∃ b : F.Ray → ℤ, IsPrincipal (Finsupp.single P 1 -
      ∑ ρ, b ρ • Finsupp.single (F.rayDivisor k hF ρ) 1) := by
  obtain ⟨D, hD⟩ := F.exists_isPrincipal_sub_toDivisor k hF (Finsupp.single P 1)
  refine ⟨fun ρ => D ρ, ?_⟩
  convert hD using 2
  rw [toDivisor, Finsupp.mapDomain, Finsupp.sum_fintype _ _ fun _ => Finsupp.single_zero _]
  exact Finset.sum_congr rfl fun ρ _ => Finsupp.smul_single_one _ _

/-- Each Cartier divisor of a projective toric variety has an intersection number with each curve. -/
theorem exists_isIntersectionNumber [CharZero k] (h : F.IsProjectiveFan)
    {D : Divisor ℤ (F.toNormalVariety k hF)} (hD : MinimalModel.IsCartier D)
    (C : Curve (F.toNormalVariety k hF)) : ∃ d : ℤ, IsIntersectionNumber D C d :=
  hD.exists_isIntersectionNumber (isOneVar_curve k hF C) fun w => h.exists_isPlaceCentre k hF w

variable [IsAlgClosed k] [CharZero k]

/-- **The intersection data of a projective simplicial toric variety**, over an algebraically closed field of characteristic zero. The generators of the class group are the prime divisors `D_ρ`. -/
def intersectionData (h : F.IsProjectiveFan) (hs : F.IsSimplicialFan) :
    IntersectionData (F.toNormalVariety k hF) :=
  intersectionDataOfGenerators (isOneVar_curve k hF) (fun _ w => h.exists_isPlaceCentre k hF w)
    (F.isQFactorial_of_isSimplicialFan k hF hs) (fun ρ => Finsupp.single (F.rayDivisor k hF ρ) 1)
    (exists_isPrincipal_single_sub_sum k hF)

/-- **The intersection data of a projective simplicial toric variety gives each Cartier divisor its intersection number** with each curve. -/
theorem intersectionData_dot_eq (h : F.IsProjectiveFan) (hs : F.IsSimplicialFan)
    {D : Divisor ℤ (F.toNormalVariety k hF)} (hD : MinimalModel.IsCartier D)
    {C : Curve (F.toNormalVariety k hF)} {d : ℤ} (hd : IsIntersectionNumber D C d) :
    (intersectionData k hF h hs).dot D.toReal C = d :=
  IntersectionData.dot_eq_of_isIntersectionNumber _ hD (isOneVar_curve k hF C) hd

end Toric.Fan

end MinimalModel
