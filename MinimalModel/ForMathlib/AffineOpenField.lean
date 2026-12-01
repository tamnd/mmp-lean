/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.KrullDimension.Zero

/-!
# An affine open set whose ring of sections is a field

Let `U` be an affine open set of a scheme `X`. If the ring of sections of `X` on `U` is a field, then `U` has at most one point (`AlgebraicGeometry.IsAffineOpen.subsingleton_of_isField`). The points of `U` are the prime ideals of the ring of sections, and a field has exactly one prime ideal.

This is a general fact that is not in Mathlib in this form. It can go upstream.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- An affine open set whose ring of sections is a field has at most one point. -/
theorem IsAffineOpen.subsingleton_of_isField {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (h : IsField Γ(X, U)) : (U : Set X).Subsingleton := by
  have : IsReduced Γ(X, U) := by
    let _ := h.toField
    infer_instance
  have : Nontrivial Γ(X, U) := h.nontrivial
  have : Subsingleton (PrimeSpectrum Γ(X, U)) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr h
  intro x hx y hy
  have hx' : x ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hx
  have hy' : y ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hy
  obtain ⟨p, rfl⟩ := hx'
  obtain ⟨q, rfl⟩ := hy'
  rw [Subsingleton.elim (α := PrimeSpectrum Γ(X, U)) p q]

end AlgebraicGeometry
