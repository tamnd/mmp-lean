/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import MinimalModel.Statements.LinearSystems

/-!
# Global functions and the spaces of sections of divisors

This file proves the first facts about the space of sections `sections D` of a divisor `D` on a normal variety `X` over a field `k`, and about its dimension `h0 D`.

* On a normal variety that is proper over an algebraically closed field `k`, the map `k → Γ(X, 𝒪_X)` is bijective (`MinimalModel.NormalVariety.bijective_toΓ`). The global functions are integral over `k`, because `X → Spec k` is universally closed (Mathlib's `isIntegral_appTop_of_universallyClosed`), and `Γ(X, 𝒪_X)` is a domain.
* `sections D` is the set of rational functions `φ` with `φ = 0` or `D + div φ ≥ 0` (`MinimalModel.mem_sections_iff`), that is the space `RRSpace D` of `MinimalModel/Statements/LinearSystems.lean` (`MinimalModel.sections_eq_RRSpace`).
* `D ≤ D'` gives `sections D ≤ sections D'`, and `h0 D ≤ h0 D'` when `sections D'` has finite dimension (`MinimalModel.sections_mono`, `MinimalModel.h0_mono`).
* The constants are sections of `0`, so `1 ≤ h0 0` when `sections 0` has finite dimension (`MinimalModel.one_le_h0_zero`).
* If `E` is the divisor of `f`, then multiplication by `f` maps `sections D` onto `sections (D - E)` (`MinimalModel.sections_sub_eq_map`). So linearly equivalent divisors have the same `h0` (`MinimalModel.h0_eq_of_isPrincipal_sub`).

The equality `h0 0 = 1` on a proper normal variety over an algebraically closed field is `Γ(X, 𝒪_X) = k` (above) together with algebraic Hartogs: a rational function with no poles along the prime divisors is a global function. This file gives `1 ≤ h0 0`. The equality is `MinimalModel.h0_zero_eq_one` in `MinimalModel/Surface/Hartogs.lean`.

The function `h0 D` is `Module.finrank k (sections D)`, which is `0` when `sections D` has infinite dimension. So the statements about `h0` that need a finite dimension say so.

This is step A2 of milestone S5.
-/

universe u

open AlgebraicGeometry CategoryTheory

namespace MinimalModel

variable {k : Type u} [Field k]

namespace NormalVariety

variable (X : NormalVariety k)

/-- On a normal variety that is universally closed over `k`, the global functions are integral over `k`. -/
theorem isIntegral_toΓ [UniversallyClosed X.str] : X.toΓ.IsIntegral := by
  show ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.str.appTop).hom.IsIntegral
  apply RingHom.isIntegral_respectsIso.2 (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
  exact isIntegral_appTop_of_universallyClosed X.str

/-- On a normal variety that is universally closed over an algebraically closed field `k`, each global function is a constant: the map `k → Γ(X, 𝒪_X)` is bijective. -/
theorem bijective_toΓ [IsAlgClosed k] [UniversallyClosed X.str] : Function.Bijective X.toΓ := by
  have : Nonempty (⊤ : X.toScheme.Opens) := ⟨⟨genericPoint X.toScheme, trivial⟩⟩
  exact IsAlgClosed.ringHom_bijective_of_isIntegral X.toΓ X.isIntegral_toΓ

/-- On a normal variety that is proper over an algebraically closed field `k`, the map `k → Γ(X, 𝒪_X)` is bijective. -/
theorem bijective_toΓ_of_isProper [IsAlgClosed k] (hX : IsProper X.str) :
    Function.Bijective X.toΓ := by
  have := hX
  exact X.bijective_toΓ

/-- On a projective normal variety over an algebraically closed field `k`, the map `k → Γ(X, 𝒪_X)` is bijective. -/
theorem bijective_toΓ_of_isProjective [IsAlgClosed k] (hX : IsProjective X) :
    Function.Bijective X.toΓ :=
  X.bijective_toΓ_of_isProper hX.1

end NormalVariety

variable {X : NormalVariety k}

/-! ## The order of vanishing -/

/-- The order of a product of nonzero functions is the sum of the orders. -/
theorem ordAt_mul_of_ne_zero {φ ψ : FF X} (hφ : φ ≠ 0) (hψ : ψ ≠ 0) (P : PrimeDivisor X) :
    ordAt (φ * ψ) P = ordAt φ P + ordAt ψ P :=
  Scheme.ord_mul hφ hψ

/-- The order of the inverse is minus the order. -/
theorem ordAt_inv {f : FF X} (hf : f ≠ 0) (P : PrimeDivisor X) : ordAt f⁻¹ P = -ordAt f P := by
  have h := ordAt_mul_of_ne_zero (inv_ne_zero hf) hf P
  rw [inv_mul_cancel₀ hf, ← map_one (algebraMap k (FF X)), ordAt_algebraMap] at h
  omega

/-! ## The space of sections -/

/-- The space of sections `sections D` is the space `RRSpace D`. -/
theorem sections_eq_RRSpace (D : Divisor ℤ X) : sections D = RRSpace D := by
  apply le_antisymm
  · unfold sections
    rw [Submodule.span_le]
    rintro φ ⟨-, hφ⟩
    exact mem_RRSpace_iff.mpr (Or.inr fun P => by rw [add_comm]; exact hφ P)
  · intro φ hφ
    rcases mem_RRSpace_iff.mp hφ with rfl | hφ
    · exact Submodule.zero_mem _
    by_cases h0 : φ = 0
    · rw [h0]
      exact Submodule.zero_mem _
    exact Submodule.subset_span ⟨h0, fun P => by rw [add_comm]; exact hφ P⟩

/-- A rational function is a section of `D` when it is `0` or `D + div φ ≥ 0`. -/
theorem mem_sections_iff {D : Divisor ℤ X} {φ : FF X} :
    φ ∈ sections D ↔ φ = 0 ∨ ∀ P, 0 ≤ D P + ordAt φ P := by
  rw [sections_eq_RRSpace, mem_RRSpace_iff]
  exact or_congr Iff.rfl (forall_congr' fun P => by rw [add_comm])

/-- A larger divisor has more sections. -/
theorem sections_mono {D D' : Divisor ℤ X} (h : D ≤ D') : sections D ≤ sections D' := by
  intro φ hφ
  rw [mem_sections_iff] at hφ ⊢
  exact hφ.imp_right fun hφ P => (hφ P).trans (by linarith [h P])

/-- If `D ≤ D'` and `sections D'` has finite dimension, then so has `sections D`. -/
theorem finiteDimensional_sections_of_le {D D' : Divisor ℤ X} (h : D ≤ D')
    [FiniteDimensional k (sections D')] : FiniteDimensional k (sections D) :=
  Module.Finite.of_injective (Submodule.inclusion (sections_mono h))
    (Submodule.inclusion_injective _)

/-- `h0` is monotone, where the larger space of sections has finite dimension. -/
theorem h0_mono {D D' : Divisor ℤ X} (h : D ≤ D') [FiniteDimensional k (sections D')] :
    h0 D ≤ h0 D' :=
  Submodule.finrank_mono (sections_mono h)

/-- The constants are sections of the zero divisor. -/
theorem algebraMap_mem_sections_zero (c : k) : algebraMap k (FF X) c ∈ sections (0 : Divisor ℤ X) :=
  mem_sections_iff.mpr (Or.inr fun P => by rw [ordAt_algebraMap, Finsupp.zero_apply, add_zero])

/-- The function `1` is a section of the zero divisor. -/
theorem one_mem_sections_zero : (1 : FF X) ∈ sections (0 : Divisor ℤ X) := by
  rw [← map_one (algebraMap k (FF X))]
  exact algebraMap_mem_sections_zero 1

/-- `h0 0 ≥ 1` when `sections 0` has finite dimension. -/
theorem one_le_h0_zero [FiniteDimensional k (sections (0 : Divisor ℤ X))] :
    1 ≤ h0 (0 : Divisor ℤ X) :=
  Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨1, one_mem_sections_zero⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩

/-! ## Linear equivalence -/

/-- If `E` is the divisor of `f`, then multiplication by `f` maps the sections of `D` onto the sections of `D - E`. -/
theorem sections_sub_eq_map {D E : Divisor ℤ X} {f : FF X} (hE : IsDivOn E f Set.univ) :
    sections (D - E) = (sections D).map (LinearMap.mulLeft k f) := by
  have hf := hE.1
  ext ψ
  rw [Submodule.mem_map, mem_sections_iff]
  constructor
  · intro hψ
    refine ⟨f⁻¹ * ψ, mem_sections_iff.mpr ?_, by simp [hf]⟩
    rcases hψ with rfl | hψ
    · exact Or.inl (mul_zero _)
    by_cases h0 : ψ = 0
    · exact Or.inl (by rw [h0, mul_zero])
    refine Or.inr fun P => ?_
    rw [ordAt_mul_of_ne_zero (inv_ne_zero hf) h0, ordAt_inv hf, ← hE.2 P trivial]
    have := hψ P
    rw [Finsupp.sub_apply] at this
    linarith
  · rintro ⟨φ, hφ, rfl⟩
    rw [mem_sections_iff] at hφ
    rcases hφ with rfl | hφ
    · exact Or.inl (by simp)
    by_cases h0 : φ = 0
    · exact Or.inl (by simp [h0])
    refine Or.inr fun P => ?_
    rw [LinearMap.mulLeft_apply, ordAt_mul_of_ne_zero hf h0, ← hE.2 P trivial, Finsupp.sub_apply]
    linarith [hφ P]

/-- Multiplication by a nonzero rational function gives a linear equivalence between the sections of `D` and those of `D - E`, where `E` is the divisor of the function. -/
noncomputable def sectionsSubEquiv {D E : Divisor ℤ X} {f : FF X} (hE : IsDivOn E f Set.univ) :
    sections D ≃ₗ[k] sections (D - E) :=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft k f) (mul_right_injective₀ hE.1)
    (sections D)).trans (LinearEquiv.ofEq _ _ (sections_sub_eq_map hE).symm)

/-- If `E` is principal, then `D` and `D - E` have the same `h0`. -/
theorem h0_sub_eq {D E : Divisor ℤ X} (hE : IsPrincipal E) : h0 (D - E) = h0 D := by
  obtain ⟨f, hf⟩ := hE
  exact (sectionsSubEquiv (D := D) hf).finrank_eq.symm

/-- Linearly equivalent divisors have the same `h0`: if `D - D'` is principal, then `h0 D = h0 D'`. -/
theorem h0_eq_of_isPrincipal_sub {D D' : Divisor ℤ X} (h : IsPrincipal (D - D')) : h0 D = h0 D' := by
  have := h0_sub_eq (D := D) h
  rw [sub_sub_cancel] at this
  exact this.symm

/-- If `E` is principal, then `sections D` has finite dimension exactly when `sections (D - E)` has. -/
theorem finiteDimensional_sections_sub_iff {D E : Divisor ℤ X} (hE : IsPrincipal E) :
    FiniteDimensional k (sections (D - E)) ↔ FiniteDimensional k (sections D) := by
  obtain ⟨f, hf⟩ := hE
  exact ⟨fun _ => Module.Finite.equiv (sectionsSubEquiv (D := D) hf).symm,
    fun _ => Module.Finite.equiv (sectionsSubEquiv (D := D) hf)⟩

end MinimalModel
