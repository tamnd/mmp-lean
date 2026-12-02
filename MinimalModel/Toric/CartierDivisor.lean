/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.CharacterDivisor

/-!
# Torus-invariant Cartier divisors

The first part of step C3 of milestone S6. The file `Toric/Divisor.lean` defines the Cartier and
`ℚ`-Cartier conditions for a torus-invariant divisor `D = Σ a_ρ D_ρ` on the fan: for each cone `σ`
there is `m_σ ∈ M` with `⟨m_σ, u_ρ⟩ = -a_ρ` for the rays `ρ` of `σ` (Cox, Little and Schenck,
Theorem 4.2.8). Here we show that these conditions make the Weil divisor `Σ a_ρ D_ρ` of `X_Σ`
Cartier and `ℚ`-Cartier in the sense of `Statements/Basic.lean`. On the chart `U_σ` the divisor is
the divisor of the character `χ^{-m_σ}`: the prime divisors that meet `U_σ` are the `D_ρ` for the
rays `ρ` of `σ` and the prime divisors that meet the torus.

## Main results

* `Fan.rayPoint_mem_range_toricChart_iff`: the point of `D_ρ` lies in the chart `U_σ` exactly when
  `ρ` is a ray of `σ`.
* `Fan.isDivOn_toDivisor_of_dotProduct_eq`: if `⟨m, u_ρ⟩ = a_ρ` for the rays `ρ` of `σ`, then
  `Σ a_ρ D_ρ` is the divisor of `χ^m` on `U_σ`.
* `Fan.isCartier_toDivisor`, `Fan.isQCartier_toDivisor`: a torus-invariant divisor that is Cartier
  (`ℚ`-Cartier) on the fan is Cartier (`ℚ`-Cartier) on `X_Σ`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace MinimalModel.Toric

variable {n : ℕ} (k : Type u) [Field k]

namespace Fan

variable (F : Fan n)

/-- **The point of `D_ρ` lies in the chart `U_σ` exactly when `ρ` is a ray of `σ`.** If it lies in
`U_σ`, then it comes from the chart of a common face `τ` of `ρ` and `σ`. This face is `ρ` or the zero
cone, and the point of `D_ρ` does not lie in the torus. -/
theorem rayPoint_mem_range_toricChart_iff (ρ : F.Ray) (σ : F.Cone) :
    F.rayPoint k ρ ∈ Set.range (F.toricChart k σ) ↔ ρ.1 ≤ σ.1 := by
  refine ⟨fun ⟨y, hy⟩ => ?_, fun hρ => ⟨_, F.toricChart_orbitPoint_ray k ρ hρ⟩⟩
  have hF : F.cones.Nonempty := ⟨ρ.1, F.rays_subset ρ.2⟩
  have e : F.toricChart k (F.rayCone ρ) (orbitPoint k (F.isFaceOf_latticeCone_generator ρ).le) =
      F.toricChart k σ y := hy.symm
  obtain ⟨⟨τ, hτ⟩, h, h', z, hz, -⟩ := (F.toricChart_eq_toricChart_iff k).mp e
  have hface : τ.IsFaceOf (latticeCone {F.generator ρ}) := by
    rw [F.latticeCone_generator ρ]
    exact F.isFaceOf_of_le_of_mem (F.rays_subset ρ.2) hτ h
  rcases eq_bot_or_eq_of_isFaceOf_latticeCone_singleton hface with rfl | hτeq
  · exfalso
    have e' : F.toricChart k ⟨⊥, hτ⟩ z = F.rayPoint k ρ := by
      rw [rayPoint, ← hz, ← F.affineToricMap_toricChart k (τ := ⟨⊥, hτ⟩) (σ := F.rayCone ρ) h,
        Scheme.Hom.comp_apply]
    exact F.torusPoint_ne_rayDivisor k hF ρ z e'
  · rw [← F.latticeCone_generator ρ, ← hτeq]
    exact h'

variable (hF : F.cones.Nonempty)

/-- **A torus-invariant divisor is the divisor of a character on a chart.** Let `σ` be a cone of the
fan and `m ∈ M` with `⟨m, u_ρ⟩ = a_ρ` for each ray `ρ` of `σ`. Then on the chart `U_σ` the divisor
`Σ a_ρ D_ρ` is the divisor of `χ^m`. -/
theorem isDivOn_toDivisor_of_dotProduct_eq (D : F.TDivisor ℤ) (σ : F.Cone) (m : Fin n → ℤ)
    (hm : ∀ ρ : F.Ray, ρ.1 ≤ σ.1 → m ⬝ᵥ F.generator ρ = D ρ) :
    IsDivOn (F.toDivisor k hF D) (F.character k hF m) (Set.range (F.toricChart k σ)) := by
  refine ⟨F.character_ne_zero k hF m, fun P hP => ?_⟩
  rcases F.exists_torusPoint_or_eq_rayDivisor k hF P with ⟨y, hy⟩ | ⟨ρ, rfl⟩
  · rw [F.ordAt_character_of_mem_torus k hF P ⟨y, hy⟩ m]
    exact F.toDivisor_of_forall_ne k hF _ P fun ρ hρ =>
      F.torusPoint_ne_rayDivisor k hF ρ y (hy.trans (congrArg Subtype.val hρ))
  · rw [toDivisor_rayDivisor, ordAt_character]
    exact (hm ρ ((F.rayPoint_mem_range_toricChart_iff k ρ σ).mp hP)).symm

/-- **A torus-invariant Cartier divisor is Cartier** (Cox, Little and Schenck, Theorem 4.2.8). If
`D = Σ a_ρ D_ρ` is Cartier on the fan, the Weil divisor `Σ a_ρ D_ρ` of `X_Σ` is Cartier: on the
chart `U_σ` it is the divisor of `χ^{-m_σ}`. -/
theorem isCartier_toDivisor {D : F.TDivisor ℤ} (h : F.IsCartier D) :
    MinimalModel.IsCartier (F.toDivisor k hF D) := by
  intro x
  obtain ⟨σ, y, rfl⟩ := F.exists_toricChart_eq k x
  obtain ⟨m, hm⟩ := h σ.1 σ.2
  refine ⟨(F.toricChart k σ).opensRange, ⟨y, rfl⟩, F.character k hF (-m), ?_⟩
  refine F.isDivOn_toDivisor_of_dotProduct_eq k hF D σ (-m) fun ρ hρ => ?_
  have e : m ⬝ᵥ F.generator ρ = -D ρ := hm ρ hρ
  rw [neg_dotProduct, e, neg_neg]

/-- The Weil divisor of `c • D` is `c • ` the Weil divisor of `D`. -/
theorem toDivisor_nsmul (c : ℕ) (D : F.TDivisor ℤ) :
    F.toDivisor k hF (c • D) = c • F.toDivisor k hF D :=
  Finsupp.mapDomain_smul c D

/-- **A torus-invariant `ℚ`-Cartier divisor is `ℚ`-Cartier.** If a positive multiple of
`D = Σ a_ρ D_ρ` is Cartier on the fan, the Weil divisor `Σ a_ρ D_ρ` of `X_Σ` is `ℚ`-Cartier. -/
theorem isQCartier_toDivisor {D : F.TDivisor ℤ} (h : F.IsQCartier D) :
    MinimalModel.IsQCartier (F.toDivisor k hF D).toRat := by
  obtain ⟨c, hc, hD⟩ := h
  refine ⟨c, hc, F.toDivisor k hF (c • D), F.isCartier_toDivisor k hF hD, ?_⟩
  rw [toDivisor_nsmul]
  ext P
  simp [Divisor.toRat]

end Fan

end MinimalModel.Toric
