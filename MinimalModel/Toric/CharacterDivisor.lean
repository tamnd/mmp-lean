/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.RayPrime
import MinimalModel.Toric.TorusOrder

/-!
# The divisor of a character

The third part of step C2 of milestone S6. Each prime divisor of the toric variety `X_Σ` either meets
the torus `T_N` or is the divisor `D_ρ` of a ray `ρ` of `Σ` (Cox, Little and Schenck, Section 4.1).
Take a chart `U_σ = Spec k[S_σ]` that contains the generic point, with prime `p` of height one. If
`p` contains no monomial, it misses the monomial that cuts out the torus in `U_σ`, so the point is
in the torus. If `p` contains a monomial, it is the orbit ideal `I_ρ` of a ray `ρ` of `σ`
(`exists_ray_eq_orbitIdeal`), so the point is the point of `D_ρ`.

With the orders of `χ^m` along the `D_ρ` (`ordAt_character`) and on the torus
(`ordAt_character_of_mem_torus`), this gives the divisor of a character:
`div χ^m = Σ_ρ ⟨m, u_ρ⟩ D_ρ` (Cox, Little and Schenck, Proposition 4.1.2).

## Main results

* `comap_orbitIdeal`: for cones `τ ≤ ρ ≤ σ`, the orbit ideal `I_τ` of `k[S_ρ]` pulls back to the
  orbit ideal `I_τ` of `k[S_σ]`.
* `Fan.toricChart_orbitPoint_ray`: the point of a chart `U_σ` with the prime `I_ρ`, for a ray `ρ`
  in `σ`, is the point of `D_ρ`.
* `Fan.exists_torusPoint_or_eq_rayDivisor`: each prime divisor of `X_Σ` meets the torus or is a
  `D_ρ`.
* `Fan.rayDivisor_injective`: distinct rays give distinct prime divisors.
* `Fan.toDivisor`, `Fan.charDivisor`: the Weil divisor `Σ a_ρ D_ρ` of a torus-invariant divisor,
  and the torus-invariant divisor `Σ_ρ ⟨m, u_ρ⟩ D_ρ`.
* `Fan.isDivOn_character`, `Fan.isPrincipal_charDivisor`: `div χ^m = Σ_ρ ⟨m, u_ρ⟩ D_ρ`, so this
  divisor is principal.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AddMonoidAlgebra Order

namespace MinimalModel.Toric

variable {n : ℕ} (k : Type u) [Field k]

/-- The projection onto `τ^⊥` commutes with the map `k[S_σ] → k[S_ρ]` for cones `τ ≤ ρ ≤ σ`. -/
theorem orbitProj_dualMonoidMap {σ ρ τ : PointedCone ℝ (NR n)} (h₁ : τ ≤ ρ) (h₂ : ρ ≤ σ)
    (x : AddMonoidAlgebra k (dualMonoid σ)) :
    orbitProj k h₁ (dualMonoidMap k h₂ x) = dualMonoidMap k h₂ (orbitProj k (h₁.trans h₂) x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p r =>
    rw [dualMonoidMap_single, orbitProj_single, orbitProj_single]
    by_cases hp : IsPerp τ (p : Fin n → ℤ)
    · have hp' : IsPerp τ ((AddSubmonoid.inclusion (dualMonoid_anti h₂) p : dualMonoid ρ) :
          Fin n → ℤ) := hp
      rw [ite_eq_left hp', ite_eq_left hp, dualMonoidMap_single]
    · have hp' : ¬IsPerp τ ((AddSubmonoid.inclusion (dualMonoid_anti h₂) p : dualMonoid ρ) :
          Fin n → ℤ) := hp
      rw [ite_eq_right hp', ite_eq_right hp, map_zero]

/-- For cones `τ ≤ ρ ≤ σ`, the orbit ideal `I_τ` of `k[S_ρ]` pulls back to the orbit ideal `I_τ` of
`k[S_σ]` along the map `k[S_σ] → k[S_ρ]`. -/
theorem comap_orbitIdeal {σ ρ τ : PointedCone ℝ (NR n)} (h₁ : τ ≤ ρ) (h₂ : ρ ≤ σ) :
    (orbitIdeal k h₁).comap (dualMonoidMap k h₂) = orbitIdeal k (h₁.trans h₂) := by
  ext x
  rw [Ideal.mem_comap, orbitIdeal, orbitIdeal, RingHom.mem_ker, RingHom.mem_ker,
    orbitProj_dualMonoidMap, map_eq_zero_iff _ (dualMonoidMap_injective k h₂)]

namespace Fan

variable (F : Fan n)

/-- The point of a chart `U_σ` with the prime `I_ρ`, for a ray `ρ` of the fan in `σ`, is the point
of `D_ρ`. -/
theorem toricChart_orbitPoint_ray {σ : F.Cone} (ρ : F.Ray) (hρ : ρ.1 ≤ σ.1) :
    F.toricChart k σ (orbitPoint k hρ) = F.rayPoint k ρ := by
  rw [rayPoint, ← F.affineToricMap_toricChart k (τ := F.rayCone ρ) (σ := σ) hρ,
    Scheme.Hom.comp_apply]
  refine congrArg (fun z => F.toricChart k σ z) (PrimeSpectrum.ext ?_)
  show orbitIdeal k hρ =
    (orbitIdeal k (F.isFaceOf_latticeCone_generator ρ).le).comap (dualMonoidMap k hρ)
  have hcongr : ∀ {τ : PointedCone ℝ (NR n)} (h : τ ≤ σ.1), τ = ρ.1 →
      orbitIdeal k h = orbitIdeal k hρ := by
    rintro _ _ rfl
    rfl
  rw [comap_orbitIdeal]
  exact (hcongr _ (F.latticeCone_generator ρ)).symm

variable (hF : F.cones.Nonempty)

/-- **Each prime divisor of `X_Σ` meets the torus or is a `D_ρ`.** Let `P` be a prime divisor of
the toric variety of a fan with a cone. Then the generic point of `P` lies in the torus, or `P` is
the divisor `D_ρ` of a ray `ρ` of the fan. -/
theorem exists_torusPoint_or_eq_rayDivisor (P : PrimeDivisor (F.toNormalVariety k hF)) :
    (∃ y, F.torusPoint k hF y = P.1) ∨ ∃ ρ, P = F.rayDivisor k hF ρ := by
  obtain ⟨σ, y, hy⟩ := F.exists_toricChart_eq k P.1
  by_cases hm : ∃ m : dualMonoid σ.1, single m (1 : k) ∈ y.asIdeal
  · obtain ⟨m, hm⟩ := hm
    have hcoh : coheight y = 1 := by
      rw [← coheight_isOpenImmersion (F.toricChart k σ) y, hy]
      exact P.2
    have hp : y.asIdeal.height = 1 :=
      (idealHeight_eq_coheight (CommRingCat.of (AddMonoidAlgebra k (dualMonoid σ.1))) y).trans
        hcoh
    have := PrimeSpectrum.isPrime (R := AddMonoidAlgebra k (dualMonoid σ.1)) y
    obtain ⟨ρ, hρ, hpρ⟩ := F.exists_ray_eq_orbitIdeal k σ.2 y.asIdeal hp hm
    refine Or.inr ⟨ρ, Subtype.ext ?_⟩
    rw [rayDivisor_coe, ← F.toricChart_orbitPoint_ray k (σ := σ) ρ hρ, ← hy]
    exact congrArg (fun z => F.toricChart k σ z) (PrimeSpectrum.ext hpρ)
  · push Not at hm
    have hσ := F.rational σ.1 σ.2
    obtain ⟨m, hm', h, -⟩ :=
      exists_dualMonoid_eq_sup_of_isFaceOf hσ (bot_isFaceOf (F.stronglyConvex σ.1 σ.2))
    have hle : (F.torusCone hF).1 ≤ σ.1 := bot_le
    have hy' : y ∈ Set.range (affineToricMap k hle) := by
      rw [opensRange_affineToricMap k hσ hm' h hle]
      exact (PrimeSpectrum.mem_basicOpen _ _).mpr (hm _)
    obtain ⟨z, hz⟩ := hy'
    refine Or.inl ⟨z, ?_⟩
    rw [← hy, ← hz, torusPoint, ← F.affineToricMap_toricChart k hle, Scheme.Hom.comp_apply]

/-- **Distinct rays give distinct prime divisors.** The order of `χ^m` along `D_ρ` is `⟨m, u_ρ⟩`,
so `D_ρ` fixes the primitive generator `u_ρ`, and so the ray `ρ`. -/
theorem rayDivisor_injective : Function.Injective (F.rayDivisor k hF) := by
  intro ρ ρ' h
  have hgen : F.generator ρ = F.generator ρ' := by
    funext i
    have e := (F.ordAt_character k hF ρ (Pi.single i 1)).symm.trans
      ((congrArg (ordAt (F.character k hF (Pi.single i 1))) h).trans
        (F.ordAt_character k hF ρ' (Pi.single i 1)))
    rwa [single_dotProduct, single_dotProduct, one_mul, one_mul] at e
  apply Subtype.ext
  rw [← F.latticeCone_generator ρ, ← F.latticeCone_generator ρ', hgen]

/-- The divisors `D_ρ` miss the torus: `χ^m` has order `⟨m, u_ρ⟩` along `D_ρ`, and this is `1` for
some `m`, while `χ^m` has order zero at the points of the torus. -/
theorem torusPoint_ne_rayDivisor (ρ : F.Ray) (y : affineToric k (⊥ : PointedCone ℝ (NR n))) :
    F.torusPoint k hF y ≠ (F.rayDivisor k hF ρ).1 := by
  intro h
  obtain ⟨c, hc⟩ := (F.isPrimitive_generator ρ).exists_dotProduct_eq_one
  have e := F.ordAt_character_of_mem_torus k hF (F.rayDivisor k hF ρ) ⟨y, h⟩ c
  rw [F.ordAt_character k hF ρ c, hc] at e
  exact one_ne_zero e

/-- The Weil divisor `Σ a_ρ D_ρ` of `X_Σ` of a torus-invariant divisor `Σ a_ρ D_ρ`. -/
def toDivisor (D : F.TDivisor ℤ) : Divisor ℤ (F.toNormalVariety k hF) :=
  Finsupp.mapDomain (F.rayDivisor k hF) D

theorem toDivisor_rayDivisor (D : F.TDivisor ℤ) (ρ : F.Ray) :
    F.toDivisor k hF D (F.rayDivisor k hF ρ) = D ρ :=
  Finsupp.mapDomain_apply_of_injective (F.rayDivisor_injective k hF) D ρ

/-- The Weil divisor of a torus-invariant divisor vanishes at the prime divisors other than the
`D_ρ`. -/
theorem toDivisor_of_forall_ne (D : F.TDivisor ℤ) (P : PrimeDivisor (F.toNormalVariety k hF))
    (hP : ∀ ρ, P ≠ F.rayDivisor k hF ρ) : F.toDivisor k hF D P = 0 :=
  Finsupp.mapDomain_of_notMem_range D P (by
    rintro ⟨ρ, rfl⟩
    exact hP ρ rfl)

/-- The torus-invariant divisor `Σ_ρ ⟨m, u_ρ⟩ D_ρ` of the character `χ^m`. -/
def charDivisor (m : Fin n → ℤ) : F.TDivisor ℤ :=
  Finsupp.equivFunOnFinite.symm fun ρ => m ⬝ᵥ F.generator ρ

theorem charDivisor_apply (m : Fin n → ℤ) (ρ : F.Ray) : F.charDivisor m ρ = m ⬝ᵥ F.generator ρ :=
  rfl

/-- **The divisor of a character** (Cox, Little and Schenck, Proposition 4.1.2). On the toric
variety of a fan with a cone, `div χ^m = Σ_ρ ⟨m, u_ρ⟩ D_ρ`. -/
theorem isDivOn_character (m : Fin n → ℤ) :
    IsDivOn (F.toDivisor k hF (F.charDivisor m)) (F.character k hF m) Set.univ := by
  refine ⟨F.character_ne_zero k hF m, fun P _ => ?_⟩
  rcases F.exists_torusPoint_or_eq_rayDivisor k hF P with ⟨y, hy⟩ | ⟨ρ, rfl⟩
  · rw [F.ordAt_character_of_mem_torus k hF P ⟨y, hy⟩ m]
    exact F.toDivisor_of_forall_ne k hF _ P fun ρ hρ =>
      F.torusPoint_ne_rayDivisor k hF ρ y (hy.trans (congrArg Subtype.val hρ))
  · rw [toDivisor_rayDivisor, ordAt_character, charDivisor_apply]

/-- The divisor `Σ_ρ ⟨m, u_ρ⟩ D_ρ` of `X_Σ` is principal: it is `div χ^m`. -/
theorem isPrincipal_charDivisor (m : Fin n → ℤ) :
    IsPrincipal (F.toDivisor k hF (F.charDivisor m)) :=
  ⟨_, F.isDivOn_character k hF m⟩

end Fan

end MinimalModel.Toric
