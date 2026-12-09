/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.SchemeHartogs
import MinimalModel.Fidelity.SmoothLc
import MinimalModel.Surface.Sections

/-!
# The algebraic Hartogs property on a normal variety

Let `X` be a normal variety over a field `k`. This file applies the algebraic Hartogs property of `MinimalModel/ForMathlib/SchemeHartogs.lean` to `X`.

* A rational function with no pole along the prime divisors through a point `x` is in the stalk at `x` (`MinimalModel.exists_algebraMap_stalk_eq_of_ordAt_nonneg`). So `X` has the Hartogs property `IsHartogsAt x` at each point (`MinimalModel.NormalVariety.isHartogsAt`).
* Let `W` be a nonempty open set of `X`. A rational function with no pole along the prime divisors that meet `W` is a section of `𝒪_X` on `W` (`MinimalModel.exists_germToFunctionField_eq_of_ordAt_nonneg`). A section on `W` has no pole along these prime divisors (`MinimalModel.ordAt_germToFunctionField_nonneg`).
* The sections of the zero divisor are the global functions (`MinimalModel.mem_sections_zero_iff`).
* Let `k` be algebraically closed and let `X` be proper over `k`. Then the sections of the zero divisor are the constants, and `h0 0 = 1` (`MinimalModel.sections_zero_eq_span_one`, `MinimalModel.h0_zero_eq_one`).

The source is Hartshorne, Algebraic Geometry, Proposition II.6.3A, and Theorem I.3.4 with Exercise II.4.5 for `Γ(X, 𝒪_X) = k`.

The Hartogs property at each point is the gap (ii) of the hypothesis H6 (`IntersectionNumberBasics`). So the general uniqueness theorem `MinimalModel.IsIntersectionNumber.eq` now needs only the condition on the residue field of the curve.

This is part 2 of the step A-gap of milestone S5.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

/-- The open set `X` of a normal variety is not empty. It contains the generic point. -/
instance NormalVariety.nonempty_top (X : NormalVariety k) : Nonempty (⊤ : X.toScheme.Opens) :=
  ⟨⟨genericPoint X.toScheme, trivial⟩⟩

/-- The algebraic Hartogs property at a point. On a normal variety, a rational function `f` with `ord_Q f ≥ 0` at each prime divisor `Q` through a point `x` is in the stalk at `x`. This is Hartshorne, Algebraic Geometry, Proposition II.6.3A. -/
theorem exists_algebraMap_stalk_eq_of_ordAt_nonneg (x : X.toScheme) {f : FF X}
    (h : ∀ Q : PrimeDivisor X, Q.1 ⤳ x → 0 ≤ ordAt f Q) :
    ∃ s : X.toScheme.presheaf.stalk x, algebraMap _ (FF X) s = f :=
  Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg X.isNormal.isIntegrallyClosed_stalk x
    fun y hy hyx => h ⟨y, hy⟩ hyx

/-- A normal variety has the Hartogs property at each point. This closes the gap (ii) of the hypothesis H6. -/
theorem NormalVariety.isHartogsAt (X : NormalVariety k) (x : X.toScheme) : IsHartogsAt x :=
  fun _ _ h => RingHom.mem_range.mpr (exists_algebraMap_stalk_eq_of_ordAt_nonneg x h)

/-- Let `W` be a nonempty open set of a normal variety. A rational function `f` with `ord_Q f ≥ 0` at each prime divisor `Q` that meets `W` is a section of `𝒪_X` on `W`. -/
theorem exists_germToFunctionField_eq_of_ordAt_nonneg (W : X.toScheme.Opens) [Nonempty W]
    {f : FF X} (h : ∀ Q : PrimeDivisor X, Q.1 ∈ W → 0 ≤ ordAt f Q) :
    ∃ t : Γ(X.toScheme, W), X.toScheme.germToFunctionField W t = f :=
  Scheme.exists_germToFunctionField_eq_of_ord_nonneg X.isNormal.isIntegrallyClosed_stalk W
    fun y hy hyW => h ⟨y, hy⟩ hyW

/-- A section of `𝒪_X` on an open set `W` has no pole along the prime divisors that meet `W`. -/
theorem ordAt_germToFunctionField_nonneg (W : X.toScheme.Opens) [Nonempty W]
    (t : Γ(X.toScheme, W)) (Q : PrimeDivisor X) (hQ : Q.1 ∈ W) :
    0 ≤ ordAt (X.toScheme.germToFunctionField W t) Q := by
  have := X.isNormal.isIntegrallyClosed_stalk Q.1
  exact Scheme.ord_germToFunctionField_nonneg W t Q.2 hQ

/-- On a normal variety, the sections of the zero divisor are the global functions: a rational function has no pole along the prime divisors if and only if it is in `Γ(X, 𝒪_X)`. -/
theorem mem_sections_zero_iff {f : FF X} :
    f ∈ sections (0 : Divisor ℤ X) ↔
      ∃ t : Γ(X.toScheme, ⊤), X.toScheme.germToFunctionField ⊤ t = f := by
  rw [mem_sections_iff]
  constructor
  · rintro (rfl | h)
    · exact ⟨0, map_zero _⟩
    refine exists_germToFunctionField_eq_of_ordAt_nonneg ⊤ fun Q _ => ?_
    have := h Q
    rwa [Finsupp.zero_apply, zero_add] at this
  · rintro ⟨t, rfl⟩
    refine Or.inr fun Q => ?_
    rw [Finsupp.zero_apply, zero_add]
    exact ordAt_germToFunctionField_nonneg ⊤ t Q trivial

/-- On a normal variety that is proper over an algebraically closed field `k`, the sections of the zero divisor are the constants. -/
theorem sections_zero_eq_span_one [IsAlgClosed k] (hX : IsProper X.str) :
    sections (0 : Divisor ℤ X) = Submodule.span k {(1 : FF X)} := by
  apply le_antisymm
  · intro f hf
    obtain ⟨t, rfl⟩ := mem_sections_zero_iff.mp hf
    obtain ⟨c, rfl⟩ := (X.bijective_toΓ_of_isProper hX).2 t
    rw [Submodule.mem_span_singleton]
    exact ⟨c, (Algebra.algebraMap_eq_smul_one c).symm⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact one_mem_sections_zero

/-- On a normal variety that is proper over an algebraically closed field `k`, `h0 0 = 1`. -/
theorem h0_zero_eq_one [IsAlgClosed k] (hX : IsProper X.str) : h0 (0 : Divisor ℤ X) = 1 := by
  rw [h0, sections_zero_eq_span_one hX]
  exact finrank_span_singleton one_ne_zero

/-- On a normal variety that is proper over an algebraically closed field `k`, the sections of the zero divisor have finite dimension. -/
theorem finiteDimensional_sections_zero [IsAlgClosed k] (hX : IsProper X.str) :
    FiniteDimensional k (sections (0 : Divisor ℤ X)) :=
  Module.finite_of_finrank_pos (by
    have h := h0_zero_eq_one (X := X) hX
    unfold h0 at h
    omega)

end MinimalModel
