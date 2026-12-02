/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ComplexTorusTerminal
import MinimalModel.Kahler.ComplexPrimeCartier

/-!
# Fidelity: the complex torus is `ℚ`-factorial

This file shows that each Weil divisor of a compact complex manifold is Cartier. Thus the complex torus `ℂⁿ / ℤ[i]ⁿ` is `ℚ`-factorial. This is step P7g of the plan `docs/fidelity/S59-instance.md` for the check F2 of S59 (`KahlerThreefoldMMP`). This file does not state S59.

* `ReducedComplexSpace.WeilDivisor.finite_support`: on a compact space, a Weil divisor has a nonzero coefficient on only a finite number of prime divisors. Each point has an open neighbourhood that meets only a finite number of them. A finite number of these neighbourhoods cover the space, and a prime divisor is not empty.
* `ReducedComplexSpace.WeilDivisor.eq_sum_ofPrime`: thus a Weil divisor is a finite sum of prime divisors with integer coefficients.
* `ReducedComplexSpace.WeilDivisor.isCartier_of_compactSpace`: on a compact complex manifold, each Weil divisor is Cartier, because each prime divisor is Cartier (`ReducedComplexSpace.PrimeDivisor.isCartier`).
* `ReducedComplexSpace.isQFactorial_of_compactSpace`: a compact complex manifold that is `ℚ`-Gorenstein is `ℚ`-factorial.
* `ComplexTorus.complexSpace_isQFactorial`: the torus `ℂⁿ / ℤ[i]ⁿ` is `ℚ`-factorial. It is `ℚ`-Gorenstein because its singularities are terminal (`IsTerminal.isQGorenstein`). For `n = 3`, this is the hypothesis `IsQFactorial` of S59 (`ComplexTorus.complexSpace_three_isQFactorial`).
-/

open Set TopologicalSpace

namespace MinimalModel

namespace ReducedComplexSpace

variable {X : ReducedComplexSpace}

/-- On a compact space, a Weil divisor has a nonzero coefficient on only a finite number of prime divisors. -/
theorem WeilDivisor.finite_support [CompactSpace X.toLocallyRingedSpace] (D : X.WeilDivisor) :
    (Function.support D.1).Finite := by
  choose U hU hxU hfin using D.2
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩
  refine (t.finite_toSet.biUnion fun x _ => hfin x).subset fun Z hZ => ?_
  obtain ⟨z, hz⟩ := Z.2.1.2.1
  obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.mp (ht (mem_univ z))
  exact mem_iUnion₂.mpr ⟨x, hxt, hZ, z, hz, hzx⟩

open scoped Classical in
/-- On a compact space, a Weil divisor is the finite sum of its prime divisors with their coefficients. -/
theorem WeilDivisor.eq_sum_ofPrime [CompactSpace X.toLocallyRingedSpace] (D : X.WeilDivisor) :
    D = ∑ Z ∈ D.finite_support.toFinset, D.1 Z • WeilDivisor.ofPrime Z := by
  apply Subtype.ext
  funext Z'
  simp only [AddSubgroup.val_finset_sum, AddSubgroup.coe_zsmul, Finset.sum_apply, Pi.smul_apply,
    WeilDivisor.ofPrime, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finite.mem_toFinset, Function.mem_support]
  split_ifs with h
  · rfl
  · exact not_not.mp h

/-- A multiple of a Cartier Weil divisor by an integer is Cartier. -/
theorem WeilDivisor.IsCartier.zsmul {D : X.WeilDivisor} (h : D.IsCartier) (m : ℤ) :
    (m • D).IsCartier := by
  cases m with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using h.nsmul k
  | negSucc k => simpa only [negSucc_zsmul] using (h.nsmul (k + 1)).neg

/-- **Each Weil divisor of a compact complex manifold is Cartier.** -/
theorem WeilDivisor.isCartier_of_compactSpace [CompactSpace X.toLocallyRingedSpace]
    (hX : ∀ x, X.IsRegularAt x) (D : X.WeilDivisor) : D.IsCartier := by
  classical
  rw [D.eq_sum_ofPrime]
  exact Finset.sum_induction _ WeilDivisor.IsCartier (fun _ _ h h' => h.add h')
    WeilDivisor.isCartier_zero fun Z _ => (PrimeDivisor.isCartier hX Z).zsmul _

/-- **A compact complex manifold that is `ℚ`-Gorenstein is `ℚ`-factorial.** -/
theorem isQFactorial_of_compactSpace [CompactSpace X.toLocallyRingedSpace]
    (hX : ∀ x, X.IsRegularAt x) (hG : X.IsQGorenstein) : X.IsQFactorial :=
  ⟨isNormal_of_forall_isRegularAt hX,
    fun D => (WeilDivisor.isCartier_of_compactSpace hX D).isQCartier, hG⟩

end ReducedComplexSpace

namespace ComplexTorus

variable (n : ℕ)

/-- **F2.** The torus `ℂⁿ / ℤ[i]ⁿ` is `ℚ`-factorial. -/
theorem complexSpace_isQFactorial : (complexSpace n).IsQFactorial :=
  ReducedComplexSpace.isQFactorial_of_compactSpace (complexSpace_isRegularAt n)
    (complexSpace_isTerminal n).isQGorenstein

/-- **F2.** The torus `ℂ³ / ℤ[i]³` is `ℚ`-factorial. This is the hypothesis `IsQFactorial` of S59 (`KahlerThreefoldMMP`). -/
theorem complexSpace_three_isQFactorial : (complexSpace 3).IsQFactorial :=
  complexSpace_isQFactorial 3

end ComplexTorus

end MinimalModel
