/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.Basic

/-!
# The named hypothesis H6: intersection numbers of a divisor and a curve

The named hypothesis H6 of the surface program S5 (spec 09.2, rule 2), `IntersectionNumberBasics`. It is stated with the predicate `IsIntersectionNumber D C d` of `Basic.lean`, and not with a structure `IntersectionData`.

The structure `IntersectionData` asks that its value `D · C` on a Cartier divisor `D` is an integer `d` with `IsIntersectionNumber D C d`. `IsIntersectionNumber` computes the degree of `𝒪(D)` on the normalization of the curve `C` from choices: a rational function `g` that moves `D`, and local equations of `D + div g` near the centres of the places of `C`. That the result does not depend on the choices, and the local positivity of the result, are not in Lean. H6 states them. With H6, the value `D · C` of each `IntersectionData` on a Cartier divisor is fixed, `D · div f = 0` holds, and the intersection numbers of effective divisors without common curve are nonnegative; later files prove them from H6.

The hypothesis asks for `k` algebraically closed and not for characteristic zero, because each source theorem holds in every characteristic.
-/

universe u

open AlgebraicGeometry Order

namespace MinimalModel

variable (k : Type u) [Field k]

/-- H6, the basic properties of the intersection number `D · C` of a Cartier divisor `D` and a curve `C` on a smooth projective surface. It is a named hypothesis of S5, discharged later. Let `X` be a smooth projective surface over an algebraically closed field `k`, let `D` be a Cartier divisor of `X` and let `C` be a curve of `X`.

1. The intersection number is well defined: if `IsIntersectionNumber D C d` and `IsIntersectionNumber D C d'`, then `d = d'`. Here `d` is the degree of the restriction of `𝒪(D)` to the normalization `C̃` of `C`, and the degree of a line bundle on `C̃` does not depend on the rational section that computes it, because a principal divisor on the complete nonsingular curve `C̃` has degree zero (Hartshorne II.6.10, and Hartshorne V.1.1 and its proof; Beauville, Complex Algebraic Surfaces, Chapter I).
2. If `D` is effective and the closure of `C` is not in the support of `D`, then `D · C ≥ 0`, and `D · C ≥ 1` when the closure of `C` meets the support of `D`. Then `D · C` is the sum of the local intersection multiplicities of `D` and `C` at the points of `D ∩ C`, and each of them is at least one (Hartshorne V.1.4 and its proof; Beauville, Complex Algebraic Surfaces, Chapter I).

The condition `C ∉ supp D` says that no prime divisor `P` with `D P ≠ 0` specializes to the generic point of `C`. On a surface it says `D C = 0`. -/
def IntersectionNumberBasics [IsAlgClosed k] : Prop :=
  ∀ X : NormalVariety k, IsProjective X → X.IsSmooth → X.dim = 2 →
    (∀ D : Divisor ℤ X, IsCartier D → ∀ (C : Curve X) (d d' : ℤ),
      IsIntersectionNumber D C d → IsIntersectionNumber D C d' → d = d') ∧
    ∀ D : Divisor ℤ X, IsCartier D → 0 ≤ D → ∀ C : Curve X, C.1 ∉ D.supp → ∀ d : ℤ,
      IsIntersectionNumber D C d → 0 ≤ d ∧ ((∃ p ∈ D.supp, C.1 ⤳ p) → 1 ≤ d)

end MinimalModel
