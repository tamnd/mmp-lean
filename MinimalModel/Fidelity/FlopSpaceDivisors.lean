/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.FlopSpaceTorus
import MinimalModel.Fidelity.Places

/-!
# The divisors of the small resolution of the projective quadric cone

This file studies the divisors of the small resolution `X` of the projective quadric cone (`MinimalModel.flopSpace`). The method is the method of `MinimalModel/Fidelity/BlowUpPlaneDivisors.lean` for the blow-up `F₁` of `ℙ²`.

* Each prime divisor of a variety with a chart `𝔸ⁿ ⟶ X` is the divisor of a rational function on the range of the chart (`MinimalModel.SpaceChart.exists_isDivOn_single`), because `k[T₀, ..., Tₙ₋₁]` is a unique factorization domain. So each divisor of `X` is Cartier (`MinimalModel.isCartier_flopSpace`).
* The chart `0` at the vertex `(0, 0, 0)` is the open set where `x^s₀` does not vanish, and `T s₀ = 2 D₃ + D₄`. So its complement is `D₃ ∪ D₄`, and each prime divisor of `X` is `D₃`, `D₄`, or comes from a prime divisor of the chart `0` (`MinimalModel.eq_flopTorusPrime_or_exists`).
* Each divisor `D` of `X` is linearly equivalent to `a D₃ + b D₄` for some integers `a` and `b` (`MinimalModel.exists_isPrincipal_sub_flop`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## Cartier divisors -/

section Cartier

/-- Let `φ : 𝔸ⁿ ⟶ X` be a chart. Each prime divisor of `X` is the divisor of a rational function on the range of `φ`: a generator of the prime ideal of its trace on `𝔸ⁿ`, or `1` when it misses the chart. -/
theorem SpaceChart.exists_isDivOn_single {n : ℕ} {X : NormalVariety k} (φ : SpaceChart n X)
    (P : PrimeDivisor X) : ∃ g, IsDivOn (Finsupp.single P 1) g (Set.range φ.hom) := by
  classical
  by_cases hP : P.1 ∈ Set.range φ.hom
  · obtain ⟨Q, rfl⟩ := φ.exists_eq_divisor hP
    have hD := AffSpace.isDivOn_algebraMap (AffSpace.span_gen Q)
    refine ⟨φ.fn (AffSpace.gen Q), φ.fn_ne_zero (AffSpace.ne_zero_of_span_eq (AffSpace.span_gen Q)),
      fun P' hP' => ?_⟩
    obtain ⟨Q', rfl⟩ := φ.exists_eq_divisor hP'
    rw [φ.ordAt_fn_divisor, ← hD.2 Q' trivial, Finsupp.single_apply, Finsupp.single_apply,
      φ.divisor_injective.eq_iff]
  · refine ⟨1, one_ne_zero, fun P' hP' => ?_⟩
    rw [ordAt_one, Finsupp.single_eq_of_ne']
    rintro rfl
    exact hP hP'

/-- Each divisor of `X` is Cartier: on the chart `c`, it is the divisor of a rational function. -/
theorem isCartier_flopSpace (D : Divisor ℤ (flopSpace k)) : IsCartier D := fun x => by
  obtain ⟨c, hc⟩ := exists_mem_range_flopChart k x
  obtain ⟨φ, hφ⟩ := exists_isDivOn_of_single (flopSpaceChart k c).exists_isDivOn_single D
  exact ⟨(flopChart k c).opensRange, hc, φ, hφ⟩

end Cartier

/-! ## The prime divisors outside the chart `0` -/

section Prime

/-- The torus divisors `D₃` and `D₄` are not in the chart `0`: the vertex `(0, 0, 0)` is not on the facets `3` and `4`. -/
theorem flopTorusPrime_notMem_range_flopChart_zero {x : Fin 5} (hx : x = 3 ∨ x = 4) :
    (flopTorusPrime k x).1 ∉ Set.range (flopChart k 0) := fun h => by
  have h' := (flopTorusPrime_mem_iff (flopVertex 0) x).mp ((mem_range_flopChart_iff 0 _).mp h)
  rcases hx with rfl | rfl
  · exact absurd h' (by decide)
  · exact absurd h' (by decide)

/-- The torus divisors `D₃` and `D₄` do not come from the chart `0`. -/
theorem flopTorusPrime_ne_divisor {x : Fin 5} (hx : x = 3 ∨ x = 4)
    (Q : PrimeDivisor (affineSpace k 3)) : flopTorusPrime k x ≠ (flopSpaceChart k 0).divisor Q :=
  fun h => flopTorusPrime_notMem_range_flopChart_zero hx (by
    rw [h]
    exact ⟨Q.1, rfl⟩)

/-- The torus divisors `D₃` and `D₄` are distinct. -/
theorem flopTorusPrime_three_ne_four : flopTorusPrime k 3 ≠ flopTorusPrime k 4 :=
  (flopTorusPrime_injective (k := k)).ne (by decide)

/-- A prime divisor of `X` that is not in the chart `0` is `D₃` or `D₄`. The point is not in `U₀`, so a torus divisor with a positive coefficient in `T s₀ = 2 D₃ + D₄` specializes to it, and this torus divisor is the prime divisor itself. -/
theorem eq_flopTorusPrime_of_notMem {P : PrimeDivisor (flopSpace k)}
    (hP : P.1 ∉ Set.range (flopChart k 0)) : P = flopTorusPrime k 3 ∨ P = flopTorusPrime k 4 := by
  classical
  have h0 : ¬ ∀ P' : PrimeDivisor (flopSpace k), P'.1 ⤳ P.1 →
      flopTorus k (fun x => (flopGenVec 0 x : ℤ)) P' = 0 := fun h =>
    hP ((mem_range_flopChart_iff 0 P.1).mpr ((mem_flopOpen_iff_forall 0 P.1).mpr h))
  push Not at h0
  obtain ⟨P', hsp, hne⟩ := h0
  have hPP : P' = P := PrimeDivisor.eq_of_specializes hsp
  subst hPP
  by_contra h
  push Not at h
  apply hne
  simp [flopTorus_apply, Fin.sum_univ_five, flopGenVec, Finsupp.single_apply, Ne.symm h.1,
    Ne.symm h.2]

/-- A prime divisor of `X` is `D₃`, `D₄`, or comes from a prime divisor of the open subset `𝔸³` of the chart `0`. -/
theorem eq_flopTorusPrime_or_exists (P : PrimeDivisor (flopSpace k)) :
    P = flopTorusPrime k 3 ∨ P = flopTorusPrime k 4 ∨
      ∃ Q : PrimeDivisor (affineSpace k 3), P = (flopSpaceChart k 0).divisor Q := by
  by_cases hP : P.1 ∈ Set.range (flopChart k 0)
  · exact Or.inr (Or.inr ((flopSpaceChart k 0).exists_eq_divisor hP))
  · exact (eq_flopTorusPrime_of_notMem hP).imp_right Or.inl

end Prime

/-! ## Linear equivalence -/

section Linear

/-- Let `p` generate the prime ideal of a prime divisor `Q` of the chart `0`. Then the divisor of the rational function `p` of `X` is `Q + m D₃ + n D₄`, where `m` and `n` are its orders along `D₃` and `D₄`. -/
theorem isDivOn_flopFun {Q : PrimeDivisor (affineSpace k 3)} {p : SpaceRing k 3}
    (h : Ideal.span {p} = (AffSpace.toPrime Q.1).asIdeal) :
    IsDivOn (Finsupp.single ((flopSpaceChart k 0).divisor Q) 1 +
      ordAt ((flopSpaceChart k 0).fn p) (flopTorusPrime k 3) •
        Finsupp.single (flopTorusPrime k 3) 1 +
      ordAt ((flopSpaceChart k 0).fn p) (flopTorusPrime k 4) •
        Finsupp.single (flopTorusPrime k 4) 1)
      ((flopSpaceChart k 0).fn p) Set.univ := by
  classical
  have hD := AffSpace.isDivOn_algebraMap h
  have h34 := flopTorusPrime_three_ne_four (k := k)
  refine ⟨(flopSpaceChart k 0).fn_ne_zero (AffSpace.ne_zero_of_span_eq h), fun P _ => ?_⟩
  rcases eq_flopTorusPrime_or_exists P with rfl | rfl | ⟨Q', rfl⟩
  · have h3 := flopTorusPrime_ne_divisor (k := k) (Or.inl rfl) Q
    simp [h3, h34]
  · have h4 := flopTorusPrime_ne_divisor (k := k) (Or.inr rfl) Q
    simp [h4, h34.symm]
  · have h3 := flopTorusPrime_ne_divisor (k := k) (Or.inl rfl) Q'
    have h4 := flopTorusPrime_ne_divisor (k := k) (Or.inr rfl) Q'
    rw [(flopSpaceChart k 0).ordAt_fn_divisor, ← hD.2 Q' trivial]
    simp [Finsupp.single_apply, h3, h4, (flopSpaceChart k 0).divisor_injective.eq_iff]

/-- The zero divisor is the divisor of `1`. -/
private theorem isDivOn_zero_one_flop : IsDivOn (0 : Divisor ℤ (flopSpace k)) 1 Set.univ :=
  ⟨one_ne_zero, fun P _ => by rw [Finsupp.zero_apply, ordAt_one]⟩

/-- Each prime divisor `P` of `X` is linearly equivalent to `a D₃ + b D₄` for some integers `a` and `b`. -/
theorem exists_isPrincipal_single_sub_flop (P : PrimeDivisor (flopSpace k)) :
    ∃ a b : ℤ, IsPrincipal (Finsupp.single P 1 - a • Finsupp.single (flopTorusPrime k 3) 1 -
      b • Finsupp.single (flopTorusPrime k 4) 1) := by
  rcases eq_flopTorusPrime_or_exists P with rfl | rfl | ⟨Q, rfl⟩
  · refine ⟨1, 0, 1, ?_⟩
    rw [one_smul, zero_smul, sub_self, sub_zero]
    exact isDivOn_zero_one_flop
  · refine ⟨0, 1, 1, ?_⟩
    rw [one_smul, zero_smul, sub_zero, sub_self]
    exact isDivOn_zero_one_flop
  · refine ⟨-ordAt ((flopSpaceChart k 0).fn (AffSpace.gen Q)) (flopTorusPrime k 3),
      -ordAt ((flopSpaceChart k 0).fn (AffSpace.gen Q)) (flopTorusPrime k 4),
      (flopSpaceChart k 0).fn (AffSpace.gen Q), ?_⟩
    rw [neg_smul, neg_smul, sub_neg_eq_add, sub_neg_eq_add]
    exact isDivOn_flopFun (AffSpace.span_gen Q)

/-- Each divisor `D` of `X` is linearly equivalent to `a D₃ + b D₄` for some integers `a` and `b`. -/
theorem exists_isPrincipal_sub_flop (D : Divisor ℤ (flopSpace k)) :
    ∃ a b : ℤ, IsPrincipal (D - a • Finsupp.single (flopTorusPrime k 3) 1 -
      b • Finsupp.single (flopTorusPrime k 4) 1) := by
  induction D using Finsupp.induction_linear with
  | zero =>
    refine ⟨0, 0, 1, ?_⟩
    rw [zero_smul, zero_smul, sub_zero, sub_zero]
    exact isDivOn_zero_one_flop
  | add D D' hD hD' =>
    obtain ⟨a, b, φ, hφ⟩ := hD
    obtain ⟨a', b', ψ, hψ⟩ := hD'
    refine ⟨a + a', b + b', φ * ψ, ?_⟩
    convert hφ.mul hψ using 1
    rw [add_smul, add_smul]
    abel
  | single P n =>
    obtain ⟨a, b, φ, hφ⟩ := exists_isPrincipal_single_sub_flop P
    refine ⟨n * a, n * b, φ ^ n, ?_⟩
    convert hφ.zpow n using 1
    simp only [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]

end Linear

end MinimalModel
