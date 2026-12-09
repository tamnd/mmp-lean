/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.Hypotheses

/-!
# The Hodge index theorem

The statement of the Hodge index theorem on a smooth projective surface, the work of row T3-02 of spec 07.4. A smooth projective surface is a `PairModel` with `PairModel.IsSmoothSurface`, as in the statements of family B in `MinimalModel/Statements/LowDim.lean`. The intersection number of two divisors is `Surface.inter` of `MinimalModel/Statements/Hypotheses.lean`, the intersection form of Hartshorne V.1.1.

The theorem holds in every characteristic, so the statement asks for `k` algebraically closed and not for characteristic zero.
-/

universe u

namespace MinimalModel

open AlgebraicGeometry

variable (k : Type u) [Field k]

/-- The Hodge index theorem (Hartshorne, Algebraic Geometry, Theorem V.1.9). Let `X` be a smooth projective surface over an algebraically closed field `k`, let `H` be an ample divisor on `X`, and let `D` be a divisor with `H · D = 0`. If `D` is not numerically equivalent to zero, that is `D · C ≠ 0` for some curve `C`, then `D² < 0`. -/
def HodgeIndexTheorem [IsAlgClosed k] : Prop :=
  ∀ A : PairModel k, A.IsSmoothSurface → ∀ H D : Divisor ℤ A.X, IsRelAmple H A.X.str →
    Surface.inter A.I H.toReal D.toReal = 0 → (∃ C : Curve A.X, A.I.dot D.toReal C ≠ 0) →
      Surface.inter A.I D.toReal D.toReal < 0

end MinimalModel
