/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectivePlaneLength
import MinimalModel.Fidelity.ProjectiveSpaceSections
import MinimalModel.Statements.Models

/-!
# Fidelity: the checks F2 and F3 of S32 on the projective space

This file gives the checks F2 and F3 of spec 06.3 for S32 (`FiniteGenerationCanonical`), the finite generation of the canonical ring `R(X, K) = ⊕ₘ H⁰(X, m K)` of a smooth projective variety.

* For `m ≥ 1`, the divisor `m K` of `ℙⁿ⁺¹` has no section, where `K = -(n + 2) H` is the standard canonical divisor (`sections_projectiveSpaceCanonical_eq_bot`). A section `φ` would have no pole and a zero of order at least `m (n + 2)` along `H`. A function with no pole is a constant (`exists_eq_algebraMap_of_ordAt_nonneg`), and a nonzero constant has no zero.
* For `m = 0`, each section is a constant (`exists_eq_algebraMap_of_mem_sections_zero`). So the canonical ring of `(ℙⁿ⁺¹, K)` is `k` (`canonicalRing_projectiveSpaceCanonical`), and it is finitely generated.
* F2 for S32, for the standard canonical divisor only: `ℙⁿ⁺¹` is smooth and projective, and the canonical ring of the standard canonical divisor `-(n + 2) H` is finitely generated (`projectiveSpace_finiteGenerationCanonical_std`). The same holds on `ℙ²` with the canonical divisor `-3 L` (`projectivePlane_finiteGenerationCanonical_std`). This is the degenerate case of attack (2) of the row S32 of `docs/fidelity/F4.md`, where the ring is `k`. So the check shows only that the hypotheses and the conclusion of S32 fit together. The case of a variety of general type, where the finite generation is the content of the theorem, is out of reach: the library has no variety of general type.
* The check does not cover every canonical divisor of `ℙ²`, which is what the conclusion `∀ K` of S32 asks. That needs three facts that the library does not have: the top forms of `k(ℙ²)` are a line over `k(ℙ²)`, two divisors of the same form up to a rational function `g` differ by the divisor of `g`, and a principal divisor has degree zero (the last one is `spaceDegree_eq_zero_of_isPrincipal`).
* The canonical ring without the section condition is the `k`-subalgebra of `k(X)[t]` that all the monomials `φ tᵐ` generate (`canonicalRingNoSections`). It is a mutation of the definition `canonicalRing`, as the check F3 of spec 06 asks of the vocabulary. The mutation is all of `k(X)[t]`, and it does not depend on `K`. Its constant terms map onto `k(X)`. If it were finitely generated, then `k(X)` would be a field that is finitely generated as a `k`-algebra, hence finite over `k` by Zariski's lemma (`finite_of_finite_type_of_isJacobsonRing`). Over an algebraically closed field `k`, then `k(X) = k`. On `ℙⁿ⁺¹` the function `X₁ / X₀` has a pole along `H`, so it is not a constant (`not_fg_canonicalRingNoSections`).
* F3 for S32: the variant of S32 with the canonical ring without the section condition is false, on `ℙ¹` (`not_finiteGenerationCanonicalNoSections`). So the filter of the generators by the sections of `m K` is load-bearing in S32.

Other candidates for F3, which this file does not formalize:

* (a′) The section ring of an arbitrary divisor `D` in place of `K` is false in general, but each known counterexample (of Zariski type) is far out of reach of the library.
* (b′) Degrees `m ∈ ℤ` in place of `m ∈ ℕ` give a Veronese ring on `ℙ²`, which is finitely generated. So this variant is not false there, and it needs Laurent polynomials.
* (c′) Dropping the smoothness of `X` does not give a variant that is cheaply false.
-/

universe u

open AlgebraicGeometry MvPolynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {n : ℕ}

/-! ## The canonical ring of `ℙⁿ⁺¹` is `k` -/

section Std

/-- For `m ≥ 1`, the divisor `m K` of `ℙⁿ⁺¹` has no section, where `K = -(n + 2) H` is the standard canonical divisor. A section `φ` has no pole and a zero along `H`, but a function with no pole is a constant. -/
theorem sections_projectiveSpaceCanonical_eq_bot {m : ℕ} (hm : m ≠ 0) :
    sections ((m : ℤ) • (projectiveSpaceCanonical k n).K) = ⊥ := by
  rw [sections, Submodule.span_eq_bot]
  rintro φ ⟨hφ, h⟩
  exfalso
  have hK : ∀ P, ((m : ℤ) • (projectiveSpaceCanonical k n).K) P ≤ 0 := fun P => by
    classical
    rw [Finsupp.smul_apply, smul_eq_mul, projectiveSpaceCanonical_K, Finsupp.single_apply]
    split_ifs
    · nlinarith
    · rw [mul_zero]
  obtain ⟨c, rfl⟩ := exists_eq_algebraMap_of_ordAt_nonneg hφ fun P => by
    have := h P
    have := hK P
    omega
  have h0 := h (hyperplane k n 0)
  rw [ordAt_algebraMap, add_zero, Finsupp.smul_apply, smul_eq_mul, projectiveSpaceCanonical_K,
    Finsupp.single_eq_same] at h0
  have hm' : (0 : ℤ) < m := by omega
  nlinarith

/-- Each section of the divisor `0` of `ℙⁿ⁺¹` is a constant. -/
theorem exists_eq_algebraMap_of_mem_sections_zero {φ : FF (projectiveSpace k (n + 1))}
    (h : φ ∈ sections (((0 : ℕ) : ℤ) • (projectiveSpaceCanonical k n).K)) :
    ∃ c : k, φ = algebraMap k (FF (projectiveSpace k (n + 1))) c := by
  have hle : sections (((0 : ℕ) : ℤ) • (projectiveSpaceCanonical k n).K) ≤
      LinearMap.range (Algebra.linearMap k (FF (projectiveSpace k (n + 1)))) := by
    refine Submodule.span_le.mpr ?_
    rintro ψ ⟨hψ, hψ'⟩
    obtain ⟨c, rfl⟩ := exists_eq_algebraMap_of_ordAt_nonneg hψ fun P => by
      simpa using hψ' P
    exact ⟨c, rfl⟩
  obtain ⟨c, hc⟩ := hle h
  exact ⟨c, hc.symm⟩

/-- The canonical ring of `ℙⁿ⁺¹` with the standard canonical divisor `-(n + 2) H` is `k`. -/
theorem canonicalRing_projectiveSpaceCanonical :
    canonicalRing (projectiveSpaceCanonical k n) = ⊥ := by
  refine eq_bot_iff.mpr (Algebra.adjoin_le ?_)
  rintro p ⟨m, φ, hφ, rfl⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨c, rfl⟩ := exists_eq_algebraMap_of_mem_sections_zero hφ
    exact Algebra.mem_bot.mpr ⟨c, by rw [Polynomial.algebraMap_apply, Polynomial.monomial_zero_left]⟩
  · rw [sections_projectiveSpaceCanonical_eq_bot hm.ne', Submodule.mem_bot] at hφ
    rw [hφ, Polynomial.monomial_zero_right]
    exact Subalgebra.zero_mem _

/-- F2 for S32, for the standard canonical divisor only. The projective space `ℙⁿ⁺¹` is smooth and projective, and the canonical ring of the standard canonical divisor `-(n + 2) H` is finitely generated. This is the degenerate case where the ring is `k` (attack (2) of the row S32 of `docs/fidelity/F4.md`): it shows only that the hypotheses and the conclusion fit together. The other canonical divisors of `ℙⁿ⁺¹` are not covered, and the case of general type is out of reach. -/
theorem projectiveSpace_finiteGenerationCanonical_std :
    (projectiveSpace k (n + 1)).IsSmooth ∧ IsProjective (projectiveSpace k (n + 1)) ∧
      (canonicalRing (projectiveSpaceCanonical k n)).FG := by
  refine ⟨isSmooth_projectiveSpace k (n + 1), isProjective_projectiveSpace, ?_⟩
  rw [canonicalRing_projectiveSpaceCanonical]
  exact Subalgebra.fg_bot

/-- The canonical ring of `ℙ²` with the canonical divisor `-3 L` is `k`. -/
theorem canonicalRing_projectivePlaneCanonical :
    canonicalRing (projectivePlaneCanonical k) = ⊥ := by
  rw [projectivePlaneCanonical_eq]
  exact canonicalRing_projectiveSpaceCanonical

/-- F2 for S32 on `ℙ²`, for the standard canonical divisor only. The projective plane is smooth and projective, and the canonical ring of the canonical divisor `-3 L` is finitely generated. This is the degenerate case where the ring is `k` (attack (2) of the row S32 of `docs/fidelity/F4.md`): it shows only that the hypotheses and the conclusion fit together. The other canonical divisors of `ℙ²` are not covered, and the case of general type is out of reach. -/
theorem projectivePlane_finiteGenerationCanonical_std :
    (projectivePlane k).IsSmooth ∧ IsProjective (projectivePlane k) ∧
      (canonicalRing (projectivePlaneCanonical k)).FG := by
  refine ⟨isSmooth_projectivePlane k, isProjective_projectivePlane, ?_⟩
  rw [canonicalRing_projectivePlaneCanonical]
  exact Subalgebra.fg_bot

end Std

/-! ## The canonical ring without the section condition -/

section NoSections

/-- The canonical ring without the section condition: the `k`-subalgebra of `k(X)[t]` that all the monomials `φ tᵐ` generate. It is the definition `canonicalRing` with the condition `φ ∈ H⁰(X, m K)` dropped. -/
def canonicalRingNoSections {X : NormalVariety k} (_K : CanonicalDivisor X) :
    Subalgebra k (Polynomial (FF X)) :=
  Algebra.adjoin k {p | ∃ (m : ℕ) (φ : FF X), p = Polynomial.monomial m φ}

variable (k) in
/-- S32 with the canonical ring without the section condition (`canonicalRingNoSections`). -/
def FiniteGenerationCanonicalNoSections [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ X : NormalVariety k, X.IsSmooth → IsProjective X → ∀ K : CanonicalDivisor X,
    (canonicalRingNoSections K).FG

/-- If the canonical ring without the section condition is finitely generated, then the function field is a finitely generated `k`-algebra. The constant terms map the ring onto `k(X)`. -/
theorem finiteType_of_fg_canonicalRingNoSections {X : NormalVariety k} (K : CanonicalDivisor X)
    (h : (canonicalRingNoSections K).FG) : Algebra.FiniteType k (FF X) := by
  have := (Subalgebra.fg_iff_finiteType _).mp h
  let f : canonicalRingNoSections K →ₐ[k] FF X :=
    ((Polynomial.aeval (R := FF X) (0 : FF X)).restrictScalars k).comp
      (canonicalRingNoSections K).val
  refine Algebra.FiniteType.of_surjective f fun φ =>
    ⟨⟨Polynomial.C φ, Algebra.subset_adjoin ⟨0, φ, by rw [Polynomial.monomial_zero_left]⟩⟩, ?_⟩
  simp [f]

/-- On `ℙⁿ⁺¹` over an algebraically closed field, the canonical ring without the section condition is not finitely generated. Otherwise `k(ℙⁿ⁺¹)` is finite over `k` by Zariski's lemma, so it is `k`. But `X₁ / X₀` has a pole along `H`. -/
theorem not_fg_canonicalRingNoSections [IsAlgClosed k]
    (K : CanonicalDivisor (projectiveSpace k (n + 1))) : ¬ (canonicalRingNoSections K).FG := by
  intro h
  have := finiteType_of_fg_canonicalRingNoSections K h
  have := finite_of_finite_type_of_isJacobsonRing k (FF (projectiveSpace k (n + 1)))
  have : Algebra.IsIntegral k (FF (projectiveSpace k (n + 1))) := Algebra.IsIntegral.of_finite _ _
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
    (K := FF (projectiveSpace k (n + 1)))).2 (spaceFun (X 0))
  have h0 := ordAt_spaceFun_hyperplane_zero (X_ne_zero 0 : (X 0 : SpaceRing k (n + 1)) ≠ 0)
  rw [← hc, ordAt_algebraMap, totalDegree_X] at h0
  norm_num at h0

/-- F3 for S32: the variant of S32 with the canonical ring without the section condition is false, on `ℙ¹`. So the filter of the generators by the sections of `m K` is load-bearing in S32. -/
theorem not_finiteGenerationCanonicalNoSections [IsAlgClosed k] [CharZero k] :
    ¬ FiniteGenerationCanonicalNoSections k := fun h =>
  not_fg_canonicalRingNoSections (projectiveSpaceCanonical k 0)
    (h _ (isSmooth_projectiveSpace k 1) isProjective_projectiveSpace _)

end NoSections

end MinimalModel
