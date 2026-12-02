/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.CartierDivisor
import MinimalModel.Toric.SimplicialQCartier
import MinimalModel.Toric.ClassGroup

/-!
# The toric variety of a simplicial fan is `ℚ`-factorial

The third part of step C3 of milestone S6. Let `Σ` be a simplicial fan. Then `X_Σ` is
`ℚ`-factorial (Cox, Little and Schenck, Proposition 4.2.7). Let `E` be a Weil divisor of `X_Σ`.
By step C2, `E = D + div f` with `D` a torus-invariant divisor. By step C3, a positive multiple
`c D` is Cartier on the fan, so it is Cartier on `X_Σ`. A principal divisor is Cartier, and a sum
of Cartier divisors is Cartier. So `c E` is Cartier.

## Main results

* `IsPrincipal.isCartier`, `IsCartier.add`, `IsPrincipal.nsmul`: a principal divisor is Cartier,
  a sum of Cartier divisors is Cartier, and a multiple of a principal divisor is principal.
* `Fan.isQFactorial_of_isSimplicialFan`: the toric variety of a simplicial fan is `ℚ`-factorial.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

/-- A principal divisor is Cartier: on all of `X` it is the divisor of one rational function. -/
theorem IsPrincipal.isCartier {D : Divisor ℤ X} (h : IsPrincipal D) : IsCartier D := by
  obtain ⟨φ, hφ, hD⟩ := h
  exact fun _ => ⟨⊤, _root_.trivial, φ, hφ, fun P _ => hD P (Set.mem_univ _)⟩

/-- A sum of Cartier divisors is Cartier. Near a point `x`, if `D = div φ` on `U` and
`E = div ψ` on `V`, then `D + E = div (φ ψ)` on `U ∩ V`. -/
theorem IsCartier.add {D E : Divisor ℤ X} (hD : IsCartier D) (hE : IsCartier E) :
    IsCartier (D + E) := by
  intro x
  obtain ⟨U, hxU, φ, hφ, hD⟩ := hD x
  obtain ⟨V, hxV, ψ, hψ, hE⟩ := hE x
  exact ⟨U ⊓ V, ⟨hxU, hxV⟩, φ * ψ, mul_ne_zero hφ hψ, fun P hP => by
    rw [Finsupp.add_apply, hD P hP.1, hE P hP.2, ordAt_mul_of_ne_zero hφ hψ]⟩

/-- A multiple of a principal divisor is principal. -/
theorem IsPrincipal.nsmul {D : Divisor ℤ X} (h : IsPrincipal D) (m : ℕ) :
    IsPrincipal (m • D) := by
  induction m with
  | zero =>
    rw [zero_nsmul]
    exact isPrincipal_zero
  | succ m ih =>
    rw [succ_nsmul]
    exact ih.add h

end MinimalModel

namespace MinimalModel.Toric.Fan

variable {n : ℕ} (k : Type u) [Field k] (F : Fan n) (hF : F.cones.Nonempty)

/-- **The toric variety of a simplicial fan is `ℚ`-factorial** (Cox, Little and Schenck,
Proposition 4.2.7). Let `E` be a Weil divisor of `X_Σ`. Then `E - D` is principal for a
torus-invariant divisor `D` (`exists_isPrincipal_sub_toDivisor`). The divisor `D` is `ℚ`-Cartier on
the fan (`isQCartier_of_isSimplicialFan`), so `c D` is Cartier on the fan for some `c > 0`, and
thus Cartier on `X_Σ` (`isCartier_toDivisor`). So `c E = c (E - D) + c D` is Cartier. -/
theorem isQFactorial_of_isSimplicialFan (h : F.IsSimplicialFan) :
    IsQFactorial (F.toNormalVariety k hF) := by
  intro E
  obtain ⟨D, hD⟩ := F.exists_isPrincipal_sub_toDivisor k hF E
  obtain ⟨c, hc, hcD⟩ := F.isQCartier_of_isSimplicialFan h D
  refine ⟨c, hc, ?_⟩
  have e : (c : ℤ) • E = c • (E - F.toDivisor k hF D) + F.toDivisor k hF (c • D) := by
    rw [toDivisor_nsmul, smul_sub, sub_add_cancel, natCast_zsmul]
  rw [e]
  exact (hD.nsmul c).isCartier.add (F.isCartier_toDivisor k hF hcD)

end MinimalModel.Toric.Fan
