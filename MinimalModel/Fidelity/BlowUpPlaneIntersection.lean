/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.BlowUpPlaneTorus

/-!
# Intersection numbers on the blow-up `F₁` of `ℙ²` at a point

This file gives the intersection numbers of divisors and curves on the blow-up `F₁` of `ℙ²` at a point. Let `E` be the exceptional curve and let `F` be the fibre `c = 0`.

* The two degrees of a curve: let `C` be a curve of `F₁` and let `i` be the first chart that contains `C`. Let `sᵢ` be the vertex of the chart `i`, and let `fᵢ` be the torus divisor in the class of `F` that does not meet the chart `i`. At each place `w` of `C`, take the order of the monomial of `sᵢ` (or of `fᵢ`) in the chart `j`, where `j` is the first chart that contains the centre of `w`. The sum of these orders, each times the degree of `w`, is `MinimalModel.blowUpLDeg C` (or `MinimalModel.blowUpFDeg C`). They are the intersection numbers of `C` with `E + 2 F` and with `F`.
* Intersection numbers: let `k` have characteristic zero, and let `D - a E - b F` be principal. Then `a · L(C) + (b - 2 a) · F(C)` is the intersection number `D · C` (`MinimalModel.isIntersectionNumber_blowUpPlane`). The proof moves `D` to `a T(sᵢ) + (b - 2 a) T(fᵢ)`, whose support does not meet the chart `i`.
* The intersection data: let `k` have characteristic zero. Each prime divisor `P` is linearly equivalent to `a E + b F` (`MinimalModel.blowUpClass`). This gives an `IntersectionData` of `F₁` (`MinimalModel.blowUpIntersectionData`). The space of the curve classes is spanned by two classes.
* The curves `E` and `F`: `E² = -1`, `E · F = F · E = 1` and `F² = 0` (`MinimalModel.dot_exceptional_exceptional`, `MinimalModel.dot_exceptional_fibre`, `MinimalModel.dot_fibre_exceptional`, `MinimalModel.dot_fibre_fibre`). On `E`, the chart `3` gives the coordinate `c / b`. On `F`, the chart `3` gives the coordinate `b e / a`.

The condition on the characteristic enters through the finite support of the orders in `IsIntersectionNumber`, as on `ℙ²`. It comes from `MinimalModel.PlaneChart.finite_lt_one` and `MinimalModel.PlaneChart.finite_one_lt`. The degrees of `E` and `F` do not need it.
-/

universe u

open AlgebraicGeometry CategoryTheory Order MvPolynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The fibre class -/

section Fibre

/-- The torus divisor in the class of the fibre `F` that does not meet the chart `c`. It is `c = 0` for the charts `0` and `2`, and `b = 0` for the charts `1` and `3`. -/
def blowUpFibreIdx : Fin 4 → Fin 4 :=
  ![2, 1, 2, 1]

/-- The exponent vector of the torus divisor `blowUpFibreIdx c`. -/
def blowUpFibreVec (c : Fin 4) : Fin 4 → ℕ :=
  Pi.single (blowUpFibreIdx c) 1

/-- The exponent vector of `blowUpFibreIdx c` is at most the vertex of the chart `c`. -/
theorem blowUpFibreVec_le (c : Fin 4) : blowUpFibreVec c ≤ blowUpGenVec c.castSucc := by
  intro x
  fin_cases c <;> fin_cases x <;> decide

/-- The torus divisor of `blowUpFibreVec c` is the torus prime divisor `blowUpFibreIdx c`. -/
theorem blowUpTorus_fibreVec (c : Fin 4) :
    blowUpTorus k (fun x => (blowUpFibreVec c x : ℤ)) =
      Finsupp.single (blowUpTorusPrime k (blowUpFibreIdx c)) 1 := by
  have h : (fun x => (blowUpFibreVec c x : ℤ)) = Pi.single (blowUpFibreIdx c) 1 := by
    funext x
    rw [blowUpFibreVec, Pi.single_apply, Pi.single_apply]
    split_ifs <;> rfl
  rw [h, blowUpTorus_piSingle]

/-- The zero divisor is principal. -/
theorem isPrincipal_zero_blowUp : IsPrincipal (0 : Divisor ℤ (blowUpPlane k)) :=
  ⟨1, one_ne_zero, fun P _ => by rw [Finsupp.zero_apply, ordAt_one]⟩

/-- The torus divisor `blowUpFibreIdx c` is linearly equivalent to the fibre `F`. -/
theorem isPrincipal_blowUpTorus_fibreVec_sub (c : Fin 4) :
    IsPrincipal (blowUpTorus k (fun x => (blowUpFibreVec c x : ℤ)) -
      Finsupp.single (blowUpFibre k) 1) := by
  rw [blowUpTorus_fibreVec]
  fin_cases c
  · change IsPrincipal (Finsupp.single (blowUpTorusPrime k 2) 1 - _)
    rw [blowUpTorusPrime_two, sub_self]
    exact isPrincipal_zero_blowUp
  · exact isPrincipal_blowUpTorusPrime_one_sub
  · change IsPrincipal (Finsupp.single (blowUpTorusPrime k 2) 1 - _)
    rw [blowUpTorusPrime_two, sub_self]
    exact isPrincipal_zero_blowUp
  · exact isPrincipal_blowUpTorusPrime_one_sub

end Fibre

/-! ## Germs of the torus monomials -/

section Germs

/-- The first chart that contains the point `x`. -/
def blowUpFirstChart (x : (blowUpPlane k).toScheme) : Fin 4 :=
  open Classical in
  if x ∈ Set.range (blowUpChart k 0) then 0
  else if x ∈ Set.range (blowUpChart k 1) then 1
  else if x ∈ Set.range (blowUpChart k 2) then 2 else 3

/-- The point `x` is in its first chart. -/
theorem mem_range_blowUpFirstChart (x : (blowUpPlane k).toScheme) :
    x ∈ Set.range (blowUpChart k (blowUpFirstChart x)) := by
  unfold blowUpFirstChart
  split_ifs with h0 h1 h2
  · exact h0
  · exact h1
  · exact h2
  · obtain ⟨i, hi⟩ := exists_mem_range_blowUpChart k x
    fin_cases i
    · exact absurd hi h0
    · exact absurd hi h1
    · exact absurd hi h2
    · exact hi

/-- The germ at `x` of the monomial `torusMono k j n` of the chart `j`. It is `1` when `x` is not in the chart `j`. -/
def blowUpGerm (x : (blowUpPlane k).toScheme) (j : Fin 4) (n : Fin 4 → ℕ) :
    (blowUpPlane k).toScheme.presheaf.stalk x :=
  open Classical in
  if h : x ∈ Set.range (blowUpChart k j) then
    (blowUpPlaneChart k j).germ h.choose (specializes_of_eq h.choose_spec.symm) (torusMono k j n)
  else 1

/-- At the point `y` of the chart `j`, the germ `blowUpGerm` is the germ of the monomial. -/
theorem blowUpGerm_of_mem {x : (blowUpPlane k).toScheme} {j : Fin 4} (n : Fin 4 → ℕ)
    {y : (affinePlane k).toScheme} (hy : blowUpChart k j y = x) :
    blowUpGerm x j n =
      (blowUpPlaneChart k j).germ y (specializes_of_eq hy.symm) (torusMono k j n) := by
  rw [blowUpGerm, dite_eq_left ⟨y, hy⟩]
  exact (blowUpPlaneChart k j).germ_eq _ _ _

/-- Let `n` be at most the vertex of the first chart of `x`. Then the germ `blowUpGerm x j n` is a unit. -/
theorem isUnit_blowUpGerm (x : (blowUpPlane k).toScheme) (j : Fin 4) {n : Fin 4 → ℕ}
    (hn : n ≤ blowUpGenVec (blowUpFirstChart x).castSucc) : IsUnit (blowUpGerm x j n) := by
  unfold blowUpGerm
  split_ifs with h
  · refine (blowUpPlaneChart k j).isUnit_germ _ _ (torusMono_notMem ?_ hn)
    rw [h.choose_spec]
    exact mem_range_blowUpFirstChart x
  · exact isUnit_one

/-- The germ `blowUpGerm x j n` is the rational function `torusMono k j n` of the chart `j`. -/
theorem algebraMap_blowUpGerm {x : (blowUpPlane k).toScheme} {j : Fin 4}
    (h : x ∈ Set.range (blowUpChart k j)) (n : Fin 4 → ℕ) :
    algebraMap _ (FF (blowUpPlane k)) (blowUpGerm x j n) =
      (blowUpPlaneChart k j).fn (torusMono k j n) := by
  rw [blowUpGerm, dite_eq_left h, PlaneChart.algebraMap_germ]

/-- The residue of `blowUpGerm x j n` is not zero. -/
theorem residue_blowUpGerm_ne_zero (x : (blowUpPlane k).toScheme) (j : Fin 4) {n : Fin 4 → ℕ}
    (hn : n ≤ blowUpGenVec (blowUpFirstChart x).castSucc) :
    (blowUpPlane k).toScheme.residue x (blowUpGerm x j n) ≠ 0 :=
  ((isUnit_blowUpGerm x j hn).map ((blowUpPlane k).toScheme.residue x).hom).ne_zero

end Germs

/-! ## The degrees of a curve -/

section Degree

/-- The generic point of `F₁` has height two. -/
theorem height_genericPoint_blowUpPlane : height (genericPoint (blowUpPlane k).toScheme) = 2 := by
  have h := height_genericPoint (blowUpPlane k)
  rw [topologicalKrullDim_blowUpPlane] at h
  exact WithBot.coe_injective h

variable {C : Curve (blowUpPlane k)}

/-- Each place of a curve of `F₁` has a centre on the curve. -/
theorem Place.exists_isPlaceCentre_blowUpPlane (w : Place C) :
    ∃ p : (blowUpPlane k).toScheme, ∃ h : C.1 ⤳ p, IsPlaceCentre w p h := by
  have := isProper_blowUpPlane k
  exact w.exists_isPlaceCentre

/-- A centre of the place `w` of a curve of `F₁`. -/
def Place.blowUpCentre (w : Place C) : (blowUpPlane k).toScheme :=
  w.exists_isPlaceCentre_blowUpPlane.choose

/-- The point `Place.blowUpCentre w` is a centre of `w`. -/
theorem Place.isPlaceCentre_blowUpCentre (w : Place C) :
    ∃ h : C.1 ⤳ w.blowUpCentre, IsPlaceCentre w w.blowUpCentre h :=
  w.exists_isPlaceCentre_blowUpPlane.choose_spec

/-- The curve is in the first chart of the centre of each of its places. -/
theorem mem_range_of_blowUpCentre (w : Place C) :
    C.1 ∈ Set.range (blowUpChart k (blowUpFirstChart w.blowUpCentre)) := by
  obtain ⟨h, -⟩ := w.isPlaceCentre_blowUpCentre
  exact h.mem_open (blowUpChart k _).opensRange.isOpen (mem_range_blowUpFirstChart _)

/-- The order at the place `w` of the monomial `torusMono k j n`, where `j` is the first chart of the centre of `w`. -/
def blowUpOrder (w : Place C) (n : Fin 4 → ℕ) : ℤ :=
  -WithZero.log (w.1 ((blowUpPlane k).toScheme.residue C.1
    (blowUpGerm C.1 (blowUpFirstChart w.blowUpCentre) n)))

/-- The degree of the curve `C` against the exponent vector `n`: the sum over the places `w` of `C` of the order of the monomial of `n` at `w`, times the degree of `w`. -/
def blowUpCurveDegree (C : Curve (blowUpPlane k)) (n : Fin 4 → ℕ) : ℤ :=
  ∑ᶠ w : Place C, blowUpOrder w n * (w.degree : ℤ)

/-- The degree of `C` against the vertex of its first chart. It is the intersection number of `C` with `E + 2 F`. -/
def blowUpLDeg (C : Curve (blowUpPlane k)) : ℤ :=
  blowUpCurveDegree C (blowUpGenVec (blowUpFirstChart C.1).castSucc)

/-- The degree of `C` against the fibre vector of its first chart. It is the intersection number of `C` with `F`. -/
def blowUpFDeg (C : Curve (blowUpPlane k)) : ℤ :=
  blowUpCurveDegree C (blowUpFibreVec (blowUpFirstChart C.1))

/-- Let `k` have characteristic zero, and let `n` be at most the vertex of the first chart of `C`. Then `blowUpOrder w n` is zero for all but finitely many places `w`. -/
theorem finite_support_blowUpOrder [CharZero k] (C : Curve (blowUpPlane k)) {n : Fin 4 → ℕ}
    (hn : n ≤ blowUpGenVec (blowUpFirstChart C.1).castSucc) :
    (Function.support fun w : Place C => blowUpOrder w n).Finite := by
  let φ := blowUpPlaneChart k (blowUpFirstChart C.1)
  have hC : C.1 ∈ Set.range φ.hom := mem_range_blowUpFirstChart C.1
  have h2 := height_genericPoint_blowUpPlane (k := k)
  refine (Set.finite_iUnion fun j => (φ.finite_lt_one h2 hC
    (residue_blowUpGerm_ne_zero C.1 j hn)).union (φ.finite_one_lt h2 hC
      (residue_blowUpGerm_ne_zero C.1 j hn))).subset fun w hw => ?_
  rw [Set.mem_iUnion]
  refine ⟨blowUpFirstChart w.blowUpCentre, ?_⟩
  have hne : w.1 ((blowUpPlane k).toScheme.residue C.1
      (blowUpGerm C.1 (blowUpFirstChart w.blowUpCentre) n)) ≠ 1 := fun h1 => hw (by
    change -WithZero.log _ = 0
    rw [h1, WithZero.log_one, neg_zero])
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- Let `k` have characteristic zero, and let `D - a E - b F` be principal. Then `D · C = a L(C) + (b - 2 a) F(C)`. The proof moves `D` to `a T(sᵢ) + (b - 2 a) T(fᵢ)`, where `i` is the first chart of `C`. Near the centre of a place `w` in the chart `j`, the local equation of this divisor is a product of powers of two monomials of the chart `j`. -/
theorem isIntersectionNumber_blowUpPlane [CharZero k] (D : Divisor ℤ (blowUpPlane k))
    (C : Curve (blowUpPlane k)) {a b : ℤ}
    (hD : IsPrincipal (D - a • Finsupp.single (blowUpExceptional k) 1 -
      b • Finsupp.single (blowUpFibre k) 1)) :
    IsIntersectionNumber D C (a * blowUpLDeg C + (b - 2 * a) * blowUpFDeg C) := by
  set i := blowUpFirstChart C.1
  set n₁ := blowUpGenVec i.castSucc
  set n₂ := blowUpFibreVec i
  set c := b - 2 * a
  have hn₁ : n₁ ≤ blowUpGenVec i.castSucc := le_rfl
  have hn₂ : n₂ ≤ blowUpGenVec i.castSucc := blowUpFibreVec_le i
  obtain ⟨φ, hφ⟩ := hD
  obtain ⟨ψ₁, hψ₁⟩ := isPrincipal_blowUpTorus_gen_sub (k := k) i 0
  have h0 : blowUpTorus k (fun x => (blowUpGenVec (0 : Fin 4).castSucc x : ℤ)) =
      Finsupp.single (blowUpExceptional k) 1 + (2 : ℤ) • Finsupp.single (blowUpFibre k) 1 :=
    blowUpTorus_gen_zero
  rw [h0] at hψ₁
  obtain ⟨ψ₂, hψ₂⟩ := isPrincipal_blowUpTorus_fibreVec_sub (k := k) i
  have hg := (hφ.zpow (-1)).mul ((hψ₁.zpow a).mul (hψ₂.zpow c))
  have hs₁ := finite_support_blowUpOrder C hn₁
  have hs₂ := finite_support_blowUpOrder C hn₂
  refine ⟨_, hg.1, fun w => a * blowUpOrder w n₁ + c * blowUpOrder w n₂,
    (hs₁.union hs₂).subset fun w hw => ?_, ?_, fun w => ?_⟩
  · by_contra h
    rw [Set.mem_union, not_or, Function.mem_support, Function.mem_support, not_not,
      not_not] at h
    exact hw (by
      change a * blowUpOrder w n₁ + c * blowUpOrder w n₂ = 0
      rw [h.1, h.2, mul_zero, mul_zero, add_zero])
  · have hf₁ : (Function.support fun w : Place C => blowUpOrder w n₁ * (w.degree : ℤ)).Finite :=
      hs₁.subset fun w hw h0 => hw (mul_eq_zero_of_left h0 _)
    have hf₂ : (Function.support fun w : Place C => blowUpOrder w n₂ * (w.degree : ℤ)).Finite :=
      hs₂.subset fun w hw h0 => hw (mul_eq_zero_of_left h0 _)
    rw [blowUpLDeg, blowUpFDeg, blowUpCurveDegree, blowUpCurveDegree, mul_finsum, mul_finsum,
      ← finsum_add_distrib (hf₁.subset fun w hw h0 => hw (mul_eq_zero_of_right a h0))
        (hf₂.subset fun w hw h0 => hw (mul_eq_zero_of_right c h0))]
    exact finsum_congr fun w => by ring
  obtain ⟨h, hc⟩ := w.isPlaceCentre_blowUpCentre
  set j := blowUpFirstChart w.blowUpCentre
  have hpU : w.blowUpCentre ∈ Set.range (blowUpChart k j) := mem_range_blowUpFirstChart _
  have hCU : C.1 ∈ Set.range (blowUpChart k j) := mem_range_of_blowUpCentre w
  have hu₁ := isUnit_blowUpGerm C.1 j hn₁
  have hu₂ := isUnit_blowUpGerm C.1 j hn₂
  refine ⟨w.blowUpCentre, h, hc, (blowUpChart k j).opensRange, hpU,
    ↑(hu₁.unit ^ a * hu₂.unit ^ c), Units.isUnit _, fun Q hQ => ?_, ?_⟩
  · obtain ⟨Q', rfl⟩ := exists_eq_blowUpChartDivisor j hQ
    have hne₁ : algebraMap _ (FF (blowUpPlane k)) (blowUpGerm C.1 j n₁) ≠ 0 :=
      (hu₁.map (algebraMap _ (FF (blowUpPlane k)))).ne_zero
    have hne₂ : algebraMap _ (FF (blowUpPlane k)) (blowUpGerm C.1 j n₂) ≠ 0 :=
      (hu₂.map (algebraMap _ (FF (blowUpPlane k)))).ne_zero
    rw [Units.val_mul, map_mul, map_units_val_zpow, map_units_val_zpow, IsUnit.unit_spec,
      IsUnit.unit_spec, ordAt_mul (zpow_ne_zero _ hne₁) (zpow_ne_zero _ hne₂), ordAt_zpow hne₁,
      ordAt_zpow hne₂, algebraMap_blowUpGerm hCU, algebraMap_blowUpGerm hCU, ordAt_fn_torusMono,
      ordAt_fn_torusMono, ← hg.2 _ trivial]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
    ring
  · change w.1 ((blowUpPlane k).toScheme.residue C.1 ↑(hu₁.unit ^ a * hu₂.unit ^ c)) = _
    have hw₁ : w.1 ((blowUpPlane k).toScheme.residue C.1 (blowUpGerm C.1 j n₁)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (residue_blowUpGerm_ne_zero C.1 j hn₁)
    have hw₂ : w.1 ((blowUpPlane k).toScheme.residue C.1 (blowUpGerm C.1 j n₂)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (residue_blowUpGerm_ne_zero C.1 j hn₂)
    have key : ∀ v₁ v₂ : WithZero (Multiplicative ℤ), v₁ ≠ 0 → v₂ ≠ 0 →
        v₁ ^ a * v₂ ^ c = WithZero.exp (-(a * -WithZero.log v₁ + c * -WithZero.log v₂)) :=
      fun v₁ v₂ h₁ h₂ => by
        rw [show -(a * -WithZero.log v₁ + c * -WithZero.log v₂) =
            a • WithZero.log v₁ + c • WithZero.log v₂ by rw [smul_eq_mul, smul_eq_mul]; ring,
          WithZero.exp_add, WithZero.exp_zsmul, WithZero.exp_zsmul, WithZero.exp_log h₁,
          WithZero.exp_log h₂]
    rw [Units.val_mul, map_mul, map_units_val_zpow, map_units_val_zpow, IsUnit.unit_spec,
      IsUnit.unit_spec, map_mul, map_zpow₀, map_zpow₀]
    exact key _ _ hw₁ hw₂

/-- Let the monomial of `n` be `1` in each chart that contains `C`. Then the degree of `C` against `n` is zero. -/
theorem blowUpCurveDegree_eq_zero {n : Fin 4 → ℕ}
    (h : ∀ j, C.1 ∈ Set.range (blowUpChart k j) → torusMono k j n = 1) :
    blowUpCurveDegree C n = 0 := by
  rw [blowUpCurveDegree]
  refine (finsum_congr fun w => ?_).trans finsum_zero
  have hC := mem_range_of_blowUpCentre w
  rw [blowUpOrder, blowUpGerm, dite_eq_left hC, h _ hC, map_one, map_one, map_one, WithZero.log_one,
    neg_zero, zero_mul]

/-- Let `C` be the line `Tₗ = 0` of the chart `j₃`, and let `C` be in the charts `j₁` and `j₃` only. Let the monomial of `n` be `1` in the chart `j₁` and the power `Tₗ' ^ m` of the other coordinate in the chart `j₃`, and let `Tₗ'` of the chart `j₃` be the inverse of `Tₗ'` of the chart `j₁`. Then the degree of `C` against `n` is `m`. -/
theorem blowUpCurveDegree_eq_of_coord {n : Fin 4 → ℕ} {j₁ j₃ : Fin 4} {l l' : Fin 2} (m : ℕ)
    (hl : l' ≠ l) (hC : C.1 = blowUpChart k j₃ (coordDivisor k l).1)
    (hj : ∀ j, C.1 ∈ Set.range (blowUpChart k j) → j = j₁ ∨ j = j₃)
    (h₁ : torusMono k j₁ n = 1) (h₃ : torusMono k j₃ n = X l' ^ m)
    (hinv : (blowUpPlaneChart k j₃).fn (X l') * (blowUpPlaneChart k j₁).fn (X l') = 1) :
    blowUpCurveDegree C n = m := by
  let φ := blowUpPlaneChart k j₃
  obtain ⟨w₀, hw₀, hdeg, huniq⟩ := φ.exists_place_coord hl hC
  set u := (blowUpPlane k).toScheme.residue C.1 (φ.germ _ (specializes_of_eq hC) (X l'))
  have hexp : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have hg3 : (blowUpPlane k).toScheme.residue C.1 (blowUpGerm C.1 j₃ n) = u ^ m := by
    rw [blowUpGerm_of_mem n hC.symm, h₃, map_pow, map_pow]
  have hg1 : blowUpGerm C.1 j₁ n = 1 := by
    rw [blowUpGerm]
    split_ifs
    · rw [h₁, map_one]
    · rfl
  have hord1 : ∀ w : Place C, blowUpFirstChart w.blowUpCentre = j₁ → blowUpOrder w n = 0 :=
    fun w h => by
      rw [blowUpOrder, h, hg1, map_one, map_one, WithZero.log_one, neg_zero]
  have hord3 : ∀ w : Place C, blowUpFirstChart w.blowUpCentre = j₃ →
      blowUpOrder w n = m * -WithZero.log (w.1 u) := fun w h => by
    rw [blowUpOrder, h, hg3, map_pow, WithZero.log_pow, nsmul_eq_mul, mul_neg]
  have hle3 : ∀ w : Place C, blowUpFirstChart w.blowUpCentre = j₃ → w.1 u ≤ 1 := fun w h3 => by
    obtain ⟨h, hc⟩ := w.isPlaceCentre_blowUpCentre
    have hp := mem_range_blowUpFirstChart w.blowUpCentre
    rw [h3] at hp
    obtain ⟨y', hy'⟩ := hp
    change w.1 ((blowUpPlane k).toScheme.residue C.1 (φ.germ _ (specializes_of_eq hC) (X l'))) ≤ 1
    rw [φ.germ_eq (specializes_of_eq hC) (h.trans (specializes_of_eq hy'.symm))]
    exact φ.le_one_germ w hc hy' _ _
  have hw₀3 : blowUpFirstChart w₀.blowUpCentre = j₃ := by
    rcases hj _ (mem_range_of_blowUpCentre w₀) with h1 | h3
    · exfalso
      obtain ⟨h, hc⟩ := w₀.isPlaceCentre_blowUpCentre
      have hp := mem_range_blowUpFirstChart w₀.blowUpCentre
      rw [h1] at hp
      obtain ⟨y', hy'⟩ := hp
      let h' : C.1 ⤳ (blowUpPlaneChart k j₁).hom y' := h.trans (specializes_of_eq hy'.symm)
      have hprod : φ.germ _ (specializes_of_eq hC) (X l') *
          (blowUpPlaneChart k j₁).germ y' h' (X l') = 1 :=
        PlaneChart.algebraMap_stalk_injective (X := blowUpPlane k) C.1 (by
          rw [map_mul, PlaneChart.algebraMap_germ, PlaneChart.algebraMap_germ, map_one]
          exact hinv)
      have h1 := congrArg (fun s => w₀.1 ((blowUpPlane k).toScheme.residue C.1 s)) hprod
      simp only [map_mul, map_one] at h1
      change w₀.1 u * _ = 1 at h1
      rw [hw₀] at h1
      have hle := (blowUpPlaneChart k j₁).le_one_germ w₀ hc hy' h' (X l')
      have := mul_le_of_le_one_right' (a := WithZero.exp (-1 : ℤ)) hle
      rw [h1] at this
      exact absurd this (not_le.mpr hexp)
    · exact h3
  rw [blowUpCurveDegree, finsum_eq_single _ w₀ fun w hw => ?_]
  · rw [hord3 w₀ hw₀3, hdeg, hw₀, WithZero.log_exp]
    norm_num
  · rcases hj _ (mem_range_of_blowUpCentre w) with h1 | h3
    · rw [hord1 w h1, zero_mul]
    · have hlt : ¬ w.1 u < 1 := fun hlt => hw (huniq w hlt)
      rw [hord3 w h3, le_antisymm (hle3 w h3) (not_lt.mp hlt), WithZero.log_one, neg_zero,
        mul_zero, zero_mul]

/-- Let `C` be the line `Tₗ = 0` of the chart `3`, and let `C` be in the charts `j₁` and `3` only. Let the monomial of `n` be `1` in the chart `j₁` and the other coordinate `Tₗ'` in the chart `3`, and let `Tₗ'` of the chart `3` be the inverse of `Tₗ'` of the chart `j₁`. Then the degree of `C` against `n` is one. -/
theorem blowUpCurveDegree_eq_one {n : Fin 4 → ℕ} {j₁ : Fin 4} {l l' : Fin 2} (hl : l' ≠ l)
    (hC : C.1 = blowUpChart k 3 (coordDivisor k l).1)
    (hj : ∀ j, C.1 ∈ Set.range (blowUpChart k j) → j = j₁ ∨ j = 3)
    (h₁ : torusMono k j₁ n = 1) (h₃ : torusMono k 3 n = X l')
    (hinv : (blowUpPlaneChart k 3).fn (X l') * (blowUpPlaneChart k j₁).fn (X l') = 1) :
    blowUpCurveDegree C n = 1 := by
  have h := blowUpCurveDegree_eq_of_coord 1 hl hC hj h₁ (by rw [h₃, pow_one]) hinv
  rwa [Nat.cast_one] at h

end Degree

/-! ## The intersection data -/

section Data

/-- Let `f` be an integer function on the prime divisors. The real linear combination of `f` on an integral divisor `D` is the integer linear combination of `f` on `D`. -/
theorem linearCombination_toReal {X : NormalVariety k} (f : PrimeDivisor X → ℤ)
    (D : Divisor ℤ X) :
    Finsupp.linearCombination ℝ (fun P => (f P : ℝ)) D.toReal =
      ((Finsupp.linearCombination ℤ f D : ℤ) : ℝ) := by
  unfold Divisor.toReal
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (h := fun P (a : ℝ) => a • (f P : ℝ)) (fun _ => zero_smul _ _),
    Finsupp.sum, Finsupp.sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [smul_eq_mul, Int.cast_mul]

open Classical in
/-- The class `(a, b)` of a prime divisor `P` of `F₁`: `P` is linearly equivalent to `a E + b F`. The class of `E` is `(1, 0)`, and the class of `F` is `(0, 1)`. -/
def blowUpClass (P : PrimeDivisor (blowUpPlane k)) : ℤ × ℤ :=
  if P = blowUpExceptional k then (1, 0)
  else if P = blowUpFibre k then (0, 1)
  else ((exists_isPrincipal_single_sub_blowUp P).choose,
    (exists_isPrincipal_single_sub_blowUp P).choose_spec.choose)

/-- The class of `E` is `(1, 0)`. -/
theorem blowUpClass_exceptional : blowUpClass (blowUpExceptional k) = (1, 0) := by
  rw [blowUpClass, ite_eq_left rfl]

/-- The class of `F` is `(0, 1)`. -/
theorem blowUpClass_fibre : blowUpClass (blowUpFibre k) = (0, 1) := by
  rw [blowUpClass, ite_eq_right (blowUpExceptional_ne_blowUpFibre (k := k)).symm, ite_eq_left rfl]

/-- A prime divisor `P` is linearly equivalent to `a E + b F`, where `(a, b)` is its class. -/
theorem isPrincipal_single_sub_blowUpClass (P : PrimeDivisor (blowUpPlane k)) :
    IsPrincipal (Finsupp.single P 1 - (blowUpClass P).1 • Finsupp.single (blowUpExceptional k) 1 -
      (blowUpClass P).2 • Finsupp.single (blowUpFibre k) 1) := by
  by_cases hE : P = blowUpExceptional k
  · subst hE
    rw [blowUpClass_exceptional, one_smul, zero_smul, sub_self, sub_zero]
    exact isPrincipal_zero_blowUp
  by_cases hF : P = blowUpFibre k
  · subst hF
    rw [blowUpClass_fibre, one_smul, zero_smul, sub_zero, sub_self]
    exact isPrincipal_zero_blowUp
  rw [blowUpClass, ite_eq_right hE, ite_eq_right hF]
  exact (exists_isPrincipal_single_sub_blowUp P).choose_spec.choose_spec

variable (k) in
/-- The coefficient of `E` in the class of an integral divisor. -/
def blowUpClassEInt : Divisor ℤ (blowUpPlane k) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun P => (blowUpClass P).1

variable (k) in
/-- The coefficient of `F` in the class of an integral divisor. -/
def blowUpClassFInt : Divisor ℤ (blowUpPlane k) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun P => (blowUpClass P).2

variable (k) in
/-- The coefficient of `E` in the class of an `ℝ`-divisor. -/
def blowUpClassE : Divisor ℝ (blowUpPlane k) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun P => ((blowUpClass P).1 : ℝ)

variable (k) in
/-- The coefficient of `F` in the class of an `ℝ`-divisor. -/
def blowUpClassF : Divisor ℝ (blowUpPlane k) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun P => ((blowUpClass P).2 : ℝ)

/-- The coefficient of `E` of an integral divisor as an `ℝ`-divisor. -/
theorem blowUpClassE_toReal (D : Divisor ℤ (blowUpPlane k)) :
    blowUpClassE k D.toReal = (blowUpClassEInt k D : ℝ) :=
  linearCombination_toReal _ D

/-- The coefficient of `F` of an integral divisor as an `ℝ`-divisor. -/
theorem blowUpClassF_toReal (D : Divisor ℤ (blowUpPlane k)) :
    blowUpClassF k D.toReal = (blowUpClassFInt k D : ℝ) :=
  linearCombination_toReal _ D

/-- The coefficients of the class of a prime divisor `P`. -/
theorem blowUpClassInt_single (P : PrimeDivisor (blowUpPlane k)) (n : ℤ) :
    blowUpClassEInt k (Finsupp.single P n) = n * (blowUpClass P).1 ∧
      blowUpClassFInt k (Finsupp.single P n) = n * (blowUpClass P).2 := by
  rw [blowUpClassEInt, blowUpClassFInt, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, smul_eq_mul, smul_eq_mul]
  exact ⟨rfl, rfl⟩

/-- Each integral divisor `D` is linearly equivalent to `a E + b F`, where `a` and `b` are the coefficients of its class. -/
theorem isPrincipal_sub_blowUpClass (D : Divisor ℤ (blowUpPlane k)) :
    IsPrincipal (D - blowUpClassEInt k D • Finsupp.single (blowUpExceptional k) 1 -
      blowUpClassFInt k D • Finsupp.single (blowUpFibre k) 1) := by
  induction D using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero, zero_smul, zero_smul, sub_zero, sub_zero]
    exact isPrincipal_zero_blowUp
  | add D D' hD hD' =>
    obtain ⟨φ, hφ⟩ := hD
    obtain ⟨ψ, hψ⟩ := hD'
    refine ⟨φ * ψ, ?_⟩
    convert hφ.mul hψ using 1
    rw [map_add, map_add, add_smul, add_smul]
    abel
  | single P n =>
    obtain ⟨φ, hφ⟩ := isPrincipal_single_sub_blowUpClass P
    refine ⟨φ ^ n, ?_⟩
    convert hφ.zpow n using 1
    obtain ⟨hE, hF⟩ := blowUpClassInt_single P n
    rw [hE, hF, smul_sub, smul_sub, smul_smul, smul_smul, Finsupp.smul_single_one P n]

variable (k) in
/-- Let `k` have characteristic zero. The intersection data of `F₁`: let `D` have the class `a E + b F`. Then `D · C = a (L(C) - 2 F(C)) + b F(C)`. -/
def blowUpIntersectionData [CharZero k] : IntersectionData (blowUpPlane k) where
  dot D C := blowUpClassE k D * ((blowUpLDeg C : ℝ) - 2 * blowUpFDeg C) +
    blowUpClassF k D * blowUpFDeg C
  dot_cartier D _ C := ⟨_, isIntersectionNumber_blowUpPlane D C (isPrincipal_sub_blowUpClass D), by
    rw [blowUpClassE_toReal, blowUpClassF_toReal]
    push_cast
    ring⟩
  dot_add D D' _ _ C := by
    rw [map_add, map_add]
    ring
  dot_smul r D _ C := by
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  finiteDim := by
    let vE : CurveSpace (blowUpPlane k) := fun D => blowUpClassE k D.1
    let vF : CurveSpace (blowUpPlane k) := fun D => blowUpClassF k D.1
    have : FiniteDimensional ℝ (Submodule.span ℝ ({vE, vF} : Set (CurveSpace (blowUpPlane k)))) :=
      FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
    refine Submodule.finiteDimensional_of_le
      (Submodule.span_le.mpr ?_ : _ ≤ Submodule.span ℝ ({vE, vF} : Set (CurveSpace (blowUpPlane k))))
    rintro _ ⟨C, rfl⟩
    rw [SetLike.mem_coe]
    have hE : vE ∈ Submodule.span ℝ ({vE, vF} : Set (CurveSpace (blowUpPlane k))) :=
      Submodule.subset_span (Set.mem_insert vE {vF})
    have hF : vF ∈ Submodule.span ℝ ({vE, vF} : Set (CurveSpace (blowUpPlane k))) :=
      Submodule.subset_span (Set.mem_insert_of_mem vE rfl)
    convert Submodule.add_mem _
      (Submodule.smul_mem _ ((blowUpLDeg C : ℝ) - 2 * blowUpFDeg C) hE)
      (Submodule.smul_mem _ (blowUpFDeg C : ℝ) hF) using 1
    funext D
    change _ = _ * blowUpClassE k D.1 + _ * blowUpClassF k D.1
    ring

/-- The intersection number `D · C` on `F₁`. -/
theorem blowUpIntersectionData_dot [CharZero k] (D : Divisor ℝ (blowUpPlane k))
    (C : Curve (blowUpPlane k)) :
    (blowUpIntersectionData k).dot D C = blowUpClassE k D * ((blowUpLDeg C : ℝ) -
      2 * blowUpFDeg C) + blowUpClassF k D * blowUpFDeg C :=
  rfl

end Data

/-! ## The curves `E` and `F` -/

section Curves

/-- The exceptional curve `E` has height one. -/
theorem height_blowUpExceptional : height (blowUpExceptional k).1 = 1 :=
  (blowUpPlaneChart k 2).height_divisor_coord height_genericPoint_blowUpPlane 0

/-- The fibre `F` has height one. -/
theorem height_blowUpFibre : height (blowUpFibre k).1 = 1 :=
  (blowUpPlaneChart k 1).height_divisor_coord height_genericPoint_blowUpPlane 1

variable (k) in
/-- The exceptional curve `E` as a curve of `F₁`. -/
def blowUpECurve : Curve (blowUpPlane k) :=
  ⟨(blowUpExceptional k).1, height_blowUpExceptional⟩

variable (k) in
/-- The fibre `F` as a curve of `F₁`. -/
def blowUpFCurve : Curve (blowUpPlane k) :=
  ⟨(blowUpFibre k).1, height_blowUpFibre⟩

/-- The exceptional curve `E` is in the charts `2` and `3` only. -/
theorem eq_of_mem_range_blowUpECurve {j : Fin 4}
    (h : (blowUpECurve k).1 ∈ Set.range (blowUpChart k j)) : j = 2 ∨ j = 3 := by
  have hj := (blowUpTorusPrime_mem_iff (k := k) j 3).mp h
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The fibre `F` is in the charts `1` and `3` only. -/
theorem eq_of_mem_range_blowUpFCurve {j : Fin 4}
    (h : (blowUpFCurve k).1 ∈ Set.range (blowUpChart k j)) : j = 1 ∨ j = 3 := by
  have hj := (blowUpTorusPrime_mem_iff (k := k) j 2).mp h
  fin_cases j
  · exact absurd hj (by decide)
  · exact Or.inl rfl
  · exact absurd hj (by decide)
  · exact Or.inr rfl

/-- The first chart of `E` is the chart `2`. -/
theorem blowUpFirstChart_blowUpECurve : blowUpFirstChart (blowUpECurve k).1 = 2 := by
  have h0 : (blowUpECurve k).1 ∉ Set.range (blowUpChart k 0) := fun h =>
    absurd (eq_of_mem_range_blowUpECurve h) (by decide)
  have h1 : (blowUpECurve k).1 ∉ Set.range (blowUpChart k 1) := fun h =>
    absurd (eq_of_mem_range_blowUpECurve h) (by decide)
  have h2 : (blowUpECurve k).1 ∈ Set.range (blowUpChart k 2) :=
    (blowUpTorusPrime_mem_iff (k := k) 2 3).mpr rfl
  rw [blowUpFirstChart, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]

/-- The first chart of `F` is the chart `1`. -/
theorem blowUpFirstChart_blowUpFCurve : blowUpFirstChart (blowUpFCurve k).1 = 1 := by
  have h0 : (blowUpFCurve k).1 ∉ Set.range (blowUpChart k 0) := fun h =>
    absurd (eq_of_mem_range_blowUpFCurve h) (by decide)
  have h1 : (blowUpFCurve k).1 ∈ Set.range (blowUpChart k 1) :=
    (blowUpTorusPrime_mem_iff (k := k) 1 2).mpr rfl
  rw [blowUpFirstChart, ite_eq_right h0, ite_eq_left h1]

/-- The rational function of the polynomial `1` of a chart is `1`. -/
theorem blowUpPlaneChart_fn_one (c : Fin 4) : (blowUpPlaneChart k c).fn 1 = 1 :=
  map_one (blowUpPlaneChart k c).fnHom

/-- The rational function of a product of polynomials of a chart is the product. -/
theorem blowUpPlaneChart_fn_mul (c : Fin 4) (f g : PlaneRing k) :
    (blowUpPlaneChart k c).fn (f * g) = (blowUpPlaneChart k c).fn f * (blowUpPlaneChart k c).fn g :=
  map_mul (blowUpPlaneChart k c).fnHom f g

/-- The rational function `c / b` of the chart `3` is the inverse of `c / b` of the chart `2`. -/
theorem fn_three_mul_fn_two :
    (blowUpPlaneChart k 3).fn (X 1) * (blowUpPlaneChart k 2).fn (X 1) = 1 := by
  have h := fn_torusMono_mul (k := k) 2 3 (blowUpDeg_gen (3 : Fin 4).castSucc)
  have e1 : torusMono k 2 (blowUpGen (3 : Fin 4).castSucc).1 = X 1 := by
    change (X 0 : PlaneRing k) ^ 0 * X 1 ^ 1 = X 1
    rw [pow_zero, pow_one, one_mul]
  have e2 : torusMono k 3 (blowUpGenVec (2 : Fin 4).castSucc) = X 1 := by
    change (X 0 : PlaneRing k) ^ 0 * X 1 ^ 1 = X 1
    rw [pow_zero, pow_one, one_mul]
  have e3 : torusMono k 3 (blowUpGen (3 : Fin 4).castSucc).1 = 1 := by
    change (X 0 : PlaneRing k) ^ 0 * X 1 ^ 0 = 1
    rw [pow_zero, pow_zero, one_mul]
  rw [e1, e2, e3, blowUpPlaneChart_fn_one] at h
  rw [mul_comm]
  exact h

/-- The rational function `b e / a` of the chart `3` is the inverse of `a / (b e)` of the chart `1`. -/
theorem fn_three_mul_fn_one :
    (blowUpPlaneChart k 3).fn (X 0) * (blowUpPlaneChart k 1).fn (X 0) = 1 := by
  have h := fn_torusMono_mul (k := k) 1 3 (blowUpDeg_gen (3 : Fin 4).castSucc)
  have e1 : torusMono k 1 (blowUpGen (3 : Fin 4).castSucc).1 = X 0 := by
    change (X 0 : PlaneRing k) ^ 1 * X 1 ^ 0 = X 0
    rw [pow_zero, pow_one, mul_one]
  have e2 : torusMono k 3 (blowUpGenVec (1 : Fin 4).castSucc) = X 0 := by
    change (X 0 : PlaneRing k) ^ 1 * X 1 ^ 0 = X 0
    rw [pow_zero, pow_one, mul_one]
  have e3 : torusMono k 3 (blowUpGen (3 : Fin 4).castSucc).1 = 1 := by
    change (X 0 : PlaneRing k) ^ 0 * X 1 ^ 0 = 1
    rw [pow_zero, pow_zero, one_mul]
  rw [e1, e2, e3, blowUpPlaneChart_fn_one] at h
  rw [mul_comm]
  exact h

/-- The curve `E` is the line `T₀ = 0` of the chart `3`. -/
theorem blowUpECurve_eq : (blowUpECurve k).1 = blowUpChart k 3 (coordDivisor k 0).1 :=
  (congrArg Subtype.val (blowUpChartDivisor_coord_eq (k := k) 3 0)).symm

/-- The curve `F` is the line `T₁ = 0` of the chart `3`. -/
theorem blowUpFCurve_eq : (blowUpFCurve k).1 = blowUpChart k 3 (coordDivisor k 1).1 :=
  (congrArg Subtype.val (blowUpChartDivisor_coord_eq (k := k) 3 1)).symm

/-- The intersection number of `E` with `E + 2 F` is one. -/
theorem blowUpLDeg_blowUpECurve : blowUpLDeg (blowUpECurve k) = 1 := by
  rw [blowUpLDeg, blowUpFirstChart_blowUpECurve]
  refine blowUpCurveDegree_eq_one (j₁ := 2) (l := 0) (l' := 1) (by decide) blowUpECurve_eq
    (fun j h => eq_of_mem_range_blowUpECurve h) ?_ ?_ fn_three_mul_fn_two
  · change (X 0 : PlaneRing k) ^ 0 * X 1 ^ 0 = 1
    rw [pow_zero, pow_zero, one_mul]
  · change (X 0 : PlaneRing k) ^ 0 * X 1 ^ 1 = X 1
    rw [pow_zero, pow_one, one_mul]

/-- The intersection number of `E` with `F` is one. -/
theorem blowUpFDeg_blowUpECurve : blowUpFDeg (blowUpECurve k) = 1 := by
  rw [blowUpFDeg, blowUpFirstChart_blowUpECurve]
  refine blowUpCurveDegree_eq_one (j₁ := 2) (l := 0) (l' := 1) (by decide) blowUpECurve_eq
    (fun j h => eq_of_mem_range_blowUpECurve h) ?_ ?_ fn_three_mul_fn_two
  · change (X 0 : PlaneRing k) ^ 0 * X 1 ^ 0 = 1
    rw [pow_zero, pow_zero, one_mul]
  · change (X 0 : PlaneRing k) ^ 0 * X 1 ^ 1 = X 1
    rw [pow_zero, pow_one, one_mul]

/-- The intersection number of `F` with `E + 2 F` is one. -/
theorem blowUpLDeg_blowUpFCurve : blowUpLDeg (blowUpFCurve k) = 1 := by
  rw [blowUpLDeg, blowUpFirstChart_blowUpFCurve]
  refine blowUpCurveDegree_eq_one (j₁ := 1) (l := 1) (l' := 0) (by decide) blowUpFCurve_eq
    (fun j h => eq_of_mem_range_blowUpFCurve h) ?_ ?_ fn_three_mul_fn_one
  · change (X 0 : PlaneRing k) ^ 0 * X 1 ^ 0 = 1
    rw [pow_zero, pow_zero, one_mul]
  · change (X 0 : PlaneRing k) ^ 1 * X 1 ^ 0 = X 0
    rw [pow_zero, pow_one, mul_one]

/-- The intersection number of `F` with `F` is zero. -/
theorem blowUpFDeg_blowUpFCurve : blowUpFDeg (blowUpFCurve k) = 0 := by
  rw [blowUpFDeg, blowUpFirstChart_blowUpFCurve]
  refine blowUpCurveDegree_eq_zero fun j h => ?_
  rcases eq_of_mem_range_blowUpFCurve h with rfl | rfl
  · change (X 0 : PlaneRing k) ^ 0 * X 1 ^ 0 = 1
    rw [pow_zero, pow_zero, one_mul]
  · change (X 0 : PlaneRing k) ^ 0 * X 1 ^ 0 = 1
    rw [pow_zero, pow_zero, one_mul]

/-- The coefficients of the class of `a E + b F`. -/
theorem blowUpClassInt_add (a b : ℤ) :
    blowUpClassEInt k (Finsupp.single (blowUpExceptional k) a + Finsupp.single (blowUpFibre k) b) =
        a ∧
      blowUpClassFInt k (Finsupp.single (blowUpExceptional k) a + Finsupp.single (blowUpFibre k) b) =
        b := by
  obtain ⟨hE1, hE2⟩ := blowUpClassInt_single (k := k) (blowUpExceptional k) a
  obtain ⟨hF1, hF2⟩ := blowUpClassInt_single (k := k) (blowUpFibre k) b
  rw [map_add, map_add, hE1, hE2, hF1, hF2, blowUpClass_exceptional, blowUpClass_fibre]
  constructor <;> simp

/-- Let `k` have characteristic zero. The intersection number of the divisor `a E + b F` with the curve `C` is `a (L(C) - 2 F(C)) + b F(C)`. -/
theorem dot_blowUp_add [CharZero k] (a b : ℤ) (C : Curve (blowUpPlane k)) :
    (blowUpIntersectionData k).dot (Divisor.toReal
      (Finsupp.single (blowUpExceptional k) a + Finsupp.single (blowUpFibre k) b)) C =
      a * ((blowUpLDeg C : ℝ) - 2 * blowUpFDeg C) + b * blowUpFDeg C := by
  obtain ⟨h1, h2⟩ := blowUpClassInt_add (k := k) a b
  rw [blowUpIntersectionData_dot, blowUpClassE_toReal, blowUpClassF_toReal, h1, h2]

/-- Let `k` have characteristic zero. The self-intersection number of `E` is `-1`. -/
theorem dot_exceptional_exceptional [CharZero k] :
    (blowUpIntersectionData k).dot
      (Divisor.toReal (Finsupp.single (blowUpExceptional k) 1)) (blowUpECurve k) = -1 := by
  have h := dot_blowUp_add (k := k) 1 0 (blowUpECurve k)
  rw [Finsupp.single_zero, add_zero, blowUpLDeg_blowUpECurve, blowUpFDeg_blowUpECurve] at h
  rw [h]
  norm_num

/-- Let `k` have characteristic zero. The intersection number of `E` and `F` is one. -/
theorem dot_exceptional_fibre [CharZero k] :
    (blowUpIntersectionData k).dot
      (Divisor.toReal (Finsupp.single (blowUpExceptional k) 1)) (blowUpFCurve k) = 1 := by
  have h := dot_blowUp_add (k := k) 1 0 (blowUpFCurve k)
  rw [Finsupp.single_zero, add_zero, blowUpLDeg_blowUpFCurve, blowUpFDeg_blowUpFCurve] at h
  rw [h]
  norm_num

/-- Let `k` have characteristic zero. The intersection number of `F` and `E` is one. -/
theorem dot_fibre_exceptional [CharZero k] :
    (blowUpIntersectionData k).dot
      (Divisor.toReal (Finsupp.single (blowUpFibre k) 1)) (blowUpECurve k) = 1 := by
  have h := dot_blowUp_add (k := k) 0 1 (blowUpECurve k)
  rw [Finsupp.single_zero, zero_add, blowUpLDeg_blowUpECurve, blowUpFDeg_blowUpECurve] at h
  rw [h]
  norm_num

/-- Let `k` have characteristic zero. The self-intersection number of `F` is zero. -/
theorem dot_fibre_fibre [CharZero k] :
    (blowUpIntersectionData k).dot
      (Divisor.toReal (Finsupp.single (blowUpFibre k) 1)) (blowUpFCurve k) = 0 := by
  have h := dot_blowUp_add (k := k) 0 1 (blowUpFCurve k)
  rw [Finsupp.single_zero, zero_add, blowUpLDeg_blowUpFCurve, blowUpFDeg_blowUpFCurve] at h
  rw [h]
  norm_num

end Curves

end MinimalModel
