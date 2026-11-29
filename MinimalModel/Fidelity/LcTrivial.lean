/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.Abundance

/-!
# Fidelity: the vocabulary of S47

Checks of spec 06.3 for the vocabulary of `LcTrivial.lean`, which the statement S47 (`BSemiampleness`) uses.

* The boundary divisor of an lc-trivial fibration is unique (`IsBoundaryPart.unique`). The definition gives each coefficient as a least upper bound, so it fixes the divisor.
* The `ℚ`-linear equivalence of `ℝ`-divisors is reflexive and symmetric, and it gives the `ℝ`-linear equivalence of `Basic.lean` (`QLinEquivR.rLinEquiv`).
* A semiample `ℚ`-divisor is semiample in the sense of `Basic.lean` (`IsQSemiample.isSemiample`), and the zero divisor is a semiample `ℚ`-divisor (`isQSemiample_zero`).
* A pair with a rational boundary is a sub-pair, with the same divisor `K + Δ` (`Pair.toSubPair`).

There is no instance of an lc-trivial fibration here. An instance needs a contraction with its pullback of functions and a computation of the log discrepancies over its generic point, which is not cheap.
-/

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

/-- The order of the function `1` along each prime divisor is zero. -/
theorem ordAt_one (P : PrimeDivisor X) : ordAt (1 : FF X) P = 0 := by
  have h := Scheme.ord_mul (X := X.toScheme) (x := P.1) (one_ne_zero (α := FF X)) one_ne_zero
  rw [mul_one] at h
  unfold ordAt
  omega

/-- The zero divisor is the divisor of the function `1` on each set. -/
theorem isDivOn_zero_one (U : Set X.toScheme) : IsDivOn (0 : Divisor ℤ X) 1 U :=
  ⟨one_ne_zero, fun P _ => by simp [ordAt_one]⟩

/-- The zero divisor is Cartier. -/
theorem isCartier_zero : IsCartier (0 : Divisor ℤ X) :=
  fun _ => ⟨⊤, trivial, 1, isDivOn_zero_one _⟩

/-- The zero divisor is free. -/
theorem isFree_zero : IsFree (0 : Divisor ℤ X) :=
  ⟨isCartier_zero, fun _ => ⟨1, 0, by simpa using isDivOn_zero_one Set.univ, le_refl _,
    trivial, fun _ _ => rfl⟩⟩

/-- The zero divisor is a semiample `ℚ`-divisor. -/
theorem isQSemiample_zero : IsQSemiample (0 : Divisor ℝ X) :=
  ⟨1, one_pos, 0, isFree_zero, by simp [Divisor.toReal]⟩

/-- A semiample `ℚ`-divisor is semiample in the sense of `Basic.lean`: if `m D = E` with `E` free, then `D = (1/m) E`. -/
theorem IsQSemiample.isSemiample {D : Divisor ℝ X} (h : IsQSemiample D) : IsSemiample D := by
  obtain ⟨m, hm, E, hE, hD⟩ := h
  refine ⟨1, fun _ => (m : ℝ)⁻¹, fun _ => E, fun _ => by positivity,
    fun _ => ⟨1, one_pos, by simpa using hE⟩, ?_⟩
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have : D = (m : ℝ)⁻¹ • E.toReal := by rw [← hD, smul_smul, inv_mul_cancel₀ hm', one_smul]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [← this]
  unfold RLinEquiv
  rw [sub_self]
  exact Submodule.zero_mem _

/-- The `ℚ`-linear equivalence of `ℝ`-divisors is reflexive. -/
theorem QLinEquivR.refl (D : Divisor ℝ X) : QLinEquivR D D :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩

/-- The `ℚ`-linear equivalence of `ℝ`-divisors is symmetric. -/
theorem QLinEquivR.symm {D D' : Divisor ℝ X} (h : QLinEquivR D D') : QLinEquivR D' D := by
  obtain ⟨N, r, E, hE, h⟩ := h
  refine ⟨N, -r, E, hE, ?_⟩
  rw [← neg_sub, h, ← Finset.sum_neg_distrib]
  simp [neg_smul]

/-- A `ℚ`-linear equivalence of `ℝ`-divisors is an `ℝ`-linear equivalence. -/
theorem QLinEquivR.rLinEquiv {D D' : Divisor ℝ X} (h : QLinEquivR D D') : RLinEquiv D D' := by
  obtain ⟨N, r, E, hE, h⟩ := h
  unfold RLinEquiv
  rw [h]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨E i, hE i, rfl⟩)

/-- The boundary divisor of an lc-trivial fibration is unique. -/
theorem LcTrivialFibration.IsBoundaryPart.unique {F : LcTrivialFibration X} {B B' : Divisor ℝ X}
    (h : F.IsBoundaryPart B) (h' : F.IsBoundaryPart B') : B = B' :=
  Finsupp.ext fun D => (h D).unique (h' D)

/-- A pair with a rational boundary is a sub-pair. -/
def Pair.toSubPair (P : Pair X) (h : P.IsRationalBoundary) : SubPair X := ⟨P.K, P.Δ, h⟩

/-- The sub-pair of a pair has the same divisor `K + Δ`. -/
theorem Pair.toSubPair_kΔ (P : Pair X) (h : P.IsRationalBoundary) : (P.toSubPair h).KΔ = P.KΔ :=
  rfl

end MinimalModel
