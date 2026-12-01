/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ComplexWeilDivisors
import MinimalModel.Kahler.ComplexLocalWeil

/-!
# Fidelity: the local Weil divisor of a Cartier divisor at a normal point

Checks F2 and F3 of spec 06.3 for `MinimalModel/Kahler/ComplexLocalWeil.lean` on the complex line, which is normal. It does not state S59 `KahlerThreefoldMMP`.

* F2: at a point `p` of the line, the maximal ideal of the local ring is the only prime divisor through `p` (`eq_linePrimeDivisorGerm`). The local Weil divisor at `p` of the divisor of `z - p` is this prime divisor with coefficient one (`localWeil_lineDivisor_self`), and at another point it is zero (`localWeil_lineDivisor_of_ne`).
* F3: the local Weil divisor at `p` of the negative of the divisor of `z - p` has coefficient `-1` (`localWeil_neg_lineDivisor_self`), so the map sees the sign of a divisor and does not send every divisor to an effective one.
-/

open TopologicalSpace CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace MinimalModel

open ReducedComplexSpace

/-- The maximal ideal of the local ring of the line at `p`, as a prime divisor through `p`. -/
def linePrimeDivisorGerm (p : complexLineComplexSpace.toLocallyRingedSpace) :
    complexLineComplexSpace.PrimeDivisorGerm p :=
  ⟨IsLocalRing.maximalIdeal _, (complexLine_isPrimeDivisorGerm_iff p _).2 rfl⟩

/-- F2: the maximal ideal is the only prime divisor through `p`. -/
theorem eq_linePrimeDivisorGerm (p : complexLineComplexSpace.toLocallyRingedSpace)
    (q : complexLineComplexSpace.PrimeDivisorGerm p) : q = linePrimeDivisorGerm p :=
  Subtype.ext ((complexLine_isPrimeDivisorGerm_iff p q.1).1 q.2)

/-- F2: at `p`, the local Weil divisor of the divisor of `z - p` is the point `p` with coefficient one. -/
theorem localWeil_lineDivisor_self (p : complexLineComplexSpace.toLocallyRingedSpace) :
    (lineDivisor p).localWeil (complexLineComplexSpace_isNormal p) =
      Finsupp.single (linePrimeDivisorGerm p) 1 := by
  ext q
  rw [eq_linePrimeDivisorGerm p q, Finsupp.single_eq_same]
  exact orderAt_lineDivisor_self p

/-- F2: at a point `q` other than `p`, the local Weil divisor of the divisor of `z - p` is zero. -/
theorem localWeil_lineDivisor_of_ne {p q : complexLineComplexSpace.toLocallyRingedSpace}
    (h : q ≠ p) : (lineDivisor p).localWeil (complexLineComplexSpace_isNormal q) = 0 := by
  refine CartierDivisor.localWeil_eq_zero _ ?_
  by_contra hq
  have : q ∈ (lineDivisor p).support := hq
  rw [support_lineDivisor] at this
  exact h this

/-- F3: at `p`, the local Weil divisor of the negative of the divisor of `z - p` has the coefficient `-1`, so it is not effective. -/
theorem localWeil_neg_lineDivisor_self (p : complexLineComplexSpace.toLocallyRingedSpace) :
    (-lineDivisor p).localWeil (complexLineComplexSpace_isNormal p) =
      Finsupp.single (linePrimeDivisorGerm p) (-1) := by
  rw [map_neg, localWeil_lineDivisor_self, Finsupp.single_neg]

end MinimalModel
