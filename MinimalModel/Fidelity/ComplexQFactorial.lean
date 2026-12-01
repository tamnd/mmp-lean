/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ComplexLocalWeil
import MinimalModel.Fidelity.ComplexSpacePoints
import MinimalModel.Kahler.ComplexQFactorial

/-!
# Fidelity: Cartier Weil divisors and `ℚ`-factorial complex spaces

Checks F2 and F3 of spec 06.3 for `MinimalModel/Kahler/ComplexQFactorial.lean`. It does not state S59 `KahlerThreefoldMMP`.

* F2. On the complex line, the Weil divisor of the divisor of `z - q` is the point `q` (`isWeilDivisorOf_lineDivisor`). So each point of the line is a Cartier Weil divisor (`isCartier_linePointWeilDivisor`). The proof computes both sides at each point `x` along the maximal ideal, the only prime ideal of height one: the point `q` is a prime divisor through `x` whose ideal at `x` has the maximal ideal as a minimal prime exactly when `x = q` (`mem_germPrimeDivisors_linePrimeDivisor_iff`).
* F3. The relation sees the coefficients: the point `q` is not the Weil divisor of the zero Cartier divisor (`not_isWeilDivisorOf_zero_linePointWeilDivisor`). A `ℚ`-factorial space is normal, so the cusp `w ^ 2 = z ^ 3` is not `ℚ`-factorial (`cuspComplexSpace_not_isQFactorial`).
-/

open TopologicalSpace CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace MinimalModel

open ReducedComplexSpace

/-- The point `q` is a prime divisor through `x` with the maximal ideal of the local ring at `x` as a component exactly when `x = q`. -/
theorem mem_germPrimeDivisors_linePrimeDivisor_iff
    (q x : complexLineComplexSpace.toLocallyRingedSpace) :
    linePrimeDivisor q ∈ complexLineComplexSpace.germPrimeDivisors x (linePrimeDivisorGerm x).1 ↔
      x = q := by
  refine ⟨fun h => h.1, ?_⟩
  rintro rfl
  refine ⟨rfl, ?_⟩
  change _ ∈ (complexLineComplexSpace.vanishingIdeal {x} x).minimalPrimes
  rw [vanishingIdeal_singleton, Ideal.minimalPrimes_eq_subsingleton_self]
  rfl

/-- **F2.** The Weil divisor of the divisor of `z - q` on the line is the point `q`. -/
theorem isWeilDivisorOf_lineDivisor (q : complexLineComplexSpace.toLocallyRingedSpace) :
    (lineDivisor q).IsWeilDivisorOf (linePointWeilDivisor q) := by
  classical
  intro x hx P
  obtain rfl := eq_linePrimeDivisorGerm x P
  rw [linePointWeilDivisor, WeilDivisor.germCoeff_ofPrime]
  split_ifs with hm
  · obtain rfl := (mem_germPrimeDivisors_linePrimeDivisor_iff q x).1 hm
    rw [localWeil_lineDivisor_self, Finsupp.single_eq_same]
  · rw [localWeil_lineDivisor_of_ne (mt (mem_germPrimeDivisors_linePrimeDivisor_iff q x).2 hm),
      Finsupp.zero_apply]

/-- **F2.** Each point of the line is a Cartier Weil divisor. -/
theorem isCartier_linePointWeilDivisor (q : complexLineComplexSpace.toLocallyRingedSpace) :
    (linePointWeilDivisor q).IsCartier :=
  ⟨lineDivisor q, isWeilDivisorOf_lineDivisor q⟩

/-- **F3.** The point `q` of the line is not the Weil divisor of the zero Cartier divisor. -/
theorem not_isWeilDivisorOf_zero_linePointWeilDivisor
    (q : complexLineComplexSpace.toLocallyRingedSpace) :
    ¬ (0 : complexLineComplexSpace.CartierDivisor).IsWeilDivisorOf (linePointWeilDivisor q) := by
  classical
  intro h
  have h0 := h q (complexLineComplexSpace_isNormal q) (linePrimeDivisorGerm q)
  rw [map_zero, Finsupp.zero_apply, linePointWeilDivisor, WeilDivisor.germCoeff_ofPrime] at h0
  split_ifs at h0 with hm
  · exact zero_ne_one h0
  · exact hm ((mem_germPrimeDivisors_linePrimeDivisor_iff q q).2 rfl)

/-- **F3.** The cusp is not `ℚ`-factorial, because it is not normal. -/
theorem cuspComplexSpace_not_isQFactorial : ¬ cuspComplexSpace.IsQFactorial :=
  fun h => cuspComplexSpace_not_isNormal h.isNormal

end MinimalModel
