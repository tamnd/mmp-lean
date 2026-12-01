/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.Places
import MinimalModel.Fidelity.ProjectiveSpaceCanonical
import MinimalModel.Statements.Effective

/-!
# Fidelity: the check F2 of S57 on the projective space `ℙ⁴`

Check F2 of spec 06.3 asks for an instance of the hypotheses of each statement. The statement S57 (`NotEffectiveNonVanishing4`) is the negation of the conjecture `EffectiveNonVanishing k 4`. This file gives a sanity instance of the inner conjecture: a pair of dimension 4 and a divisor that satisfy all the hypotheses of `EffectiveNonVanishing k 4`, and for which its conclusion holds. So the hypotheses of the inner conjecture can be satisfied in dimension 4 and its conclusion can hold, and S57 is not true for a vacuous reason. This file does not check the witness `E⁴/⟨ρ⟩` of the source of S57. The vocabulary has no abelian variety and no quotient of a variety by a finite group.

The model is `(ℙⁿ⁺¹, 0)` with the canonical divisor `K = -(n + 2) H` (`projectiveSpacePairModel`), where `H` is the hyperplane `X₀ = 0`. Let `m ≥ 0` and `D = m H`.

* The degree of `a H` is `a` (`spaceDegreeReal_single_hyperplane`). So `a H` is nef when `a ≥ 0` (`isNef_single_hyperplane`), and ample, so big, when `a > 0` (`isAmple_single_hyperplane`, `isBig_single_hyperplane`).
* `D - K = (m + n + 2) H` (`single_hyperplane_sub_KΔ`), so `D - K` is nef and big.
* The constant `1` is a section of each effective divisor (`one_mem_sections_of_nonneg`), so `H⁰(ℙⁿ⁺¹, 𝒪(D)) ≠ 0`.
* F2 for S57: with `n = 3`, the pair `(ℙ⁴, 0)` is klt, `D = m H` is Cartier and nef, `D - K` is nef and big, and `D` has a nonzero section (`projectiveSpace4_effectiveNonVanishing_instance`, `exists_effectiveNonVanishing_instance_four`).
-/

universe u

open AlgebraicGeometry

noncomputable section

namespace MinimalModel

section General

variable {k : Type u} [Field k] {X : NormalVariety k}

/-- The constant `1` is a section of each effective divisor. -/
theorem one_mem_sections_of_nonneg {D : Divisor ℤ X} (hD : 0 ≤ D) : (1 : FF X) ∈ sections D :=
  Submodule.subset_span ⟨one_ne_zero, fun P => by rw [ordAt_one, add_zero]; exact hD P⟩

/-- An effective divisor has a nonzero section. -/
theorem sections_ne_bot_of_nonneg {D : Divisor ℤ X} (hD : 0 ≤ D) : sections D ≠ ⊥ := fun h => by
  have h1 := one_mem_sections_of_nonneg hD
  rw [h, Submodule.mem_bot] at h1
  exact one_ne_zero h1

end General

variable {k : Type u} [Field k] {n : ℕ}

/-- The `ℝ`-divisor of `a H` is `a H`. -/
theorem toReal_single_hyperplane (a : ℤ) :
    Divisor.toReal (Finsupp.single (hyperplane k n 0) a) = Finsupp.single (hyperplane k n 0) (a : ℝ) :=
  Finsupp.mapRange_single

/-- The degree of the divisor `a H` of `ℙⁿ⁺¹` is `a`. -/
theorem spaceDegreeReal_single_hyperplane (a : ℤ) :
    spaceDegreeReal k n (Divisor.toReal (Finsupp.single (hyperplane k n 0) a)) = a := by
  rw [spaceDegreeReal_toReal, spaceDegree_single, primeSpaceDegree_hyperplane_zero,
    Nat.cast_one, mul_one]

/-- For the pair `(ℙⁿ⁺¹, 0)`, `a H - K = (a + n + 2) H`. -/
theorem single_hyperplane_sub_KΔ (a : ℤ) :
    Divisor.toReal (Finsupp.single (hyperplane k n 0) a) - (projectiveSpacePair k n).KΔ =
      Divisor.toReal (Finsupp.single (hyperplane k n 0) (a + n + 2)) := by
  rw [projectiveSpacePair_KΔ, toReal_single_hyperplane, toReal_single_hyperplane,
    toReal_single_hyperplane, ← Finsupp.single_sub]
  congr 1
  push_cast
  ring

/-- Let `k` have characteristic zero. The divisor `a H` of `ℙⁿ⁺¹` is nef when `a ≥ 0`. -/
theorem isNef_single_hyperplane [CharZero k] {a : ℤ} (ha : 0 ≤ a) :
    IsNef (spaceIntersectionData k n) (Divisor.toReal (Finsupp.single (hyperplane k n 0) a)) :=
  fun C => by
    rw [spaceIntersectionData_dot, spaceDegreeReal_single_hyperplane]
    exact mul_nonneg (Int.cast_nonneg ha) (Int.cast_nonneg (spaceCurveDegree_nonneg C))

/-- The divisor `a H` of `ℙⁿ⁺¹` is ample when `a > 0`: it is `a` times the ample divisor `H`. -/
theorem isAmple_single_hyperplane {a : ℤ} (ha : 0 < a) :
    IsAmple (Divisor.toReal (Finsupp.single (hyperplane k n 0) a)) := by
  refine ⟨1, fun _ => (a : ℝ), fun _ => Finsupp.single (hyperplane k n 0) 1, one_pos,
    fun _ => Int.cast_pos.mpr ha, fun _ => isRelAmple_hyperplane, ?_⟩
  rw [RLinEquiv, Fin.sum_univ_one, toReal_single_hyperplane, toReal_single_hyperplane,
    Finsupp.smul_single, smul_eq_mul, Int.cast_one, mul_one, sub_self]
  exact Submodule.zero_mem _

/-- The divisor `a H` of `ℙⁿ⁺¹` is big when `a > 0`, because it is ample. -/
theorem isBig_single_hyperplane {a : ℤ} (ha : 0 < a) :
    IsBig (Divisor.toReal (Finsupp.single (hyperplane k n 0) a)) := by
  refine ⟨_, 0, isAmple_single_hyperplane ha, le_refl 0, ?_⟩
  rw [RLinEquiv, add_zero, sub_self]
  exact Submodule.zero_mem _

section Model

variable [CharZero k]

variable (k n) in
/-- The divisor `m H` on the model `(ℙⁿ⁺¹, 0)`, where `H` is the hyperplane `X₀ = 0`. -/
def spaceModelDivisor (m : ℤ) : Divisor ℤ (projectiveSpacePairModel k n).X :=
  Finsupp.single (hyperplane k n 0) m

/-- Let `k` have characteristic zero and `m ≥ 0`. On the model `(ℙⁿ⁺¹, 0)`, the divisor `D = m H` satisfies the hypotheses of effective non-vanishing in dimension `n + 1` (`EffectiveNonVanishing k (n + 1)`): the pair is klt, `D` is Cartier and nef, and `D - K = (m + n + 2) H` is nef and big. Its conclusion holds: `D` has a nonzero section, the constant `1`. -/
theorem projectiveSpace_effectiveNonVanishing_instance (m : ℕ) :
    (projectiveSpacePairModel k n).X.dim = n + 1 ∧ IsKlt (projectiveSpacePairModel k n).P ∧
      IsCartier (spaceModelDivisor k n m) ∧
      IsNef (projectiveSpacePairModel k n).I (spaceModelDivisor k n m).toReal ∧
      IsNef (projectiveSpacePairModel k n).I
        ((spaceModelDivisor k n m).toReal - (projectiveSpacePairModel k n).P.KΔ) ∧
      IsBig ((spaceModelDivisor k n m).toReal - (projectiveSpacePairModel k n).P.KΔ) ∧
      sections (spaceModelDivisor k n m) ≠ ⊥ := by
  have hpos : (0 : ℤ) < m + n + 2 := by positivity
  refine ⟨projectiveSpacePairModel_dim, projectiveSpacePair_isKlt, isCartier_projectiveSpace _,
    isNef_single_hyperplane (Int.natCast_nonneg m), ?_, ?_, ?_⟩
  · change IsNef (spaceIntersectionData k n)
      (Divisor.toReal (Finsupp.single (hyperplane k n 0) (m : ℤ)) - (projectiveSpacePair k n).KΔ)
    rw [single_hyperplane_sub_KΔ]
    exact isNef_single_hyperplane hpos.le
  · change IsBig
      (Divisor.toReal (Finsupp.single (hyperplane k n 0) (m : ℤ)) - (projectiveSpacePair k n).KΔ)
    rw [single_hyperplane_sub_KΔ]
    exact isBig_single_hyperplane hpos
  · exact sections_ne_bot_of_nonneg (Finsupp.single_nonneg.mpr (Int.natCast_nonneg m))

/-- F2 for S57. Let `k` have characteristic zero and `m ≥ 0`. On the model `(ℙ⁴, 0)` of dimension 4, the divisor `D = m H` satisfies all the hypotheses of `EffectiveNonVanishing k 4`, and its conclusion holds: `D` has a nonzero section. So the hypotheses of the conjecture whose negation is S57 can be satisfied in dimension 4, and its conclusion can hold. Thus S57 is not true for a vacuous reason. This does not check the witness `E⁴/⟨ρ⟩` of the source of S57. -/
theorem projectiveSpace4_effectiveNonVanishing_instance (m : ℕ) :
    (projectiveSpacePairModel k 3).X.dim = 4 ∧ IsKlt (projectiveSpacePairModel k 3).P ∧
      IsCartier (spaceModelDivisor k 3 m) ∧
      IsNef (projectiveSpacePairModel k 3).I (spaceModelDivisor k 3 m).toReal ∧
      IsNef (projectiveSpacePairModel k 3).I
        ((spaceModelDivisor k 3 m).toReal - (projectiveSpacePairModel k 3).P.KΔ) ∧
      IsBig ((spaceModelDivisor k 3 m).toReal - (projectiveSpacePairModel k 3).P.KΔ) ∧
      sections (spaceModelDivisor k 3 m) ≠ ⊥ :=
  projectiveSpace_effectiveNonVanishing_instance m

/-- F2 for S57, as an existence statement. Let `k` have characteristic zero. Some pair of dimension 4 and some Cartier divisor `D` satisfy all the hypotheses of `EffectiveNonVanishing k 4`, and `D` has a nonzero section. The pair is `(ℙ⁴, 0)` and `D` is the hyperplane `H`. This does not check the witness `E⁴/⟨ρ⟩` of the source of S57. -/
theorem exists_effectiveNonVanishing_instance_four :
    ∃ (A : PairModel k) (D : Divisor ℤ A.X), A.X.dim = 4 ∧ IsKlt A.P ∧ IsCartier D ∧
      IsNef A.I D.toReal ∧ IsNef A.I (D.toReal - A.P.KΔ) ∧ IsBig (D.toReal - A.P.KΔ) ∧
      sections D ≠ ⊥ :=
  ⟨projectiveSpacePairModel k 3, _, projectiveSpace4_effectiveNonVanishing_instance 1⟩

end Model

end MinimalModel

end
