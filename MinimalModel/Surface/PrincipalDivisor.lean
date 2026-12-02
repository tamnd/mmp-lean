/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.LinearSystems

/-!
# The divisor of a rational function

On a normal variety `X` over a field `k`, a nonzero rational function `φ` has order `0` along all but finitely many prime divisors (`MinimalModel.finite_ordAt_ne_zero`). So `φ` has a divisor `div φ` (`MinimalModel.divisorOf`), and `div φ` is principal (`MinimalModel.isPrincipal_divisorOf`). A nonzero section `φ` of a divisor `D` gives the effective divisor `D + div φ` of the linear system `|D|` (`MinimalModel.exists_isLinSysMember`).

The proof of finiteness: `φ` is a unit on a nonempty open set `W` (Mathlib's `AlgebraicGeometry.exists_isUnit_germ_eq`), so its order is `0` at each prime divisor in `W`. The complement of `W` is a finite union of irreducible closed sets, since `X` is a Noetherian space. A prime divisor outside `W` is the generic point of one of these sets, because its coheight is one.

This is part of step A3 of milestone S5.
-/

universe u

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

/-- A prime divisor outside a nonempty open set `W` is the generic point of each irreducible closed set outside `W` that contains it. -/
theorem PrimeDivisor.eq_genericPoint_of_mem {W : X.toScheme.Opens}
    (hW : (W : Set X.toScheme).Nonempty) {t : Set X.toScheme} (ht : IsClosed t)
    (hti : IsIrreducible t) (htW : t ⊆ (W : Set X.toScheme)ᶜ) (P : PrimeDivisor X) (hP : P.1 ∈ t) :
    P.1 = hti.genericPoint := by
  have hg := hti.isGenericPoint_genericPoint_closure
  rw [ht.closure_eq] at hg
  have hgP : hti.genericPoint ⤳ P.1 := hg.specializes hP
  have hgW : hti.genericPoint ∉ (W : Set X.toScheme) := htW hg.mem
  obtain ⟨w, hw⟩ := hW
  have hηW : genericPoint X.toScheme ∈ (W : Set X.toScheme) :=
    ((genericPoint_spec X.toScheme).mem_open_set_iff W.isOpen).mpr ⟨w, Set.mem_univ _, hw⟩
  have hgη : hti.genericPoint < genericPoint X.toScheme :=
    lt_of_le_not_ge ((genericPoint_spec X.toScheme).specializes (Set.mem_univ _))
      fun h => hgW ((show hti.genericPoint ⤳ genericPoint X.toScheme from h).mem_open W.isOpen hηW)
  by_contra hne
  have hlt : P.1 < hti.genericPoint :=
    lt_of_le_not_ge hgP fun h => hne ((show P.1 ⤳ hti.genericPoint from h).antisymm hgP).eq
  have h1 := coheight_add_one_le hlt
  have h2 := coheight_add_one_le hgη
  rw [P.2] at h1
  have h3 : coheight (genericPoint X.toScheme) + 1 + 1 ≤ 1 := (add_le_add h2 le_rfl).trans h1
  have h4 : (1 : ℕ∞) + 1 ≤ 1 := (add_le_add le_add_self le_rfl).trans h3
  exact lt_irrefl 1 ((ENat.add_one_le_iff ENat.one_ne_top).mp h4)

/-- A rational function that is the image of a unit on an open set `W` has order zero along each prime divisor in `W`. -/
theorem ordAt_eq_zero_of_isUnit {φ : FF X} {W : X.toScheme.Opens} [Nonempty W]
    {u : Γ(X.toScheme, W)} (hu : IsUnit u) (hφ : X.toScheme.germToFunctionField W u = φ)
    {P : PrimeDivisor X} (hP : P.1 ∈ W) : ordAt φ P = 0 := by
  rw [← hφ]
  exact Scheme.ord_of_isUnit hu hP

/-- A rational function has order zero along all but finitely many prime divisors. -/
theorem finite_ordAt_ne_zero (φ : FF X) : {P : PrimeDivisor X | ordAt φ P ≠ 0}.Finite := by
  by_cases hφ : φ = 0
  · convert Set.finite_empty
    ext P
    simp [hφ, ordAt]
  obtain ⟨W, -, u, hW, hu, hu'⟩ := exists_isUnit_germ_eq X.toScheme φ hφ
  have : IsNoetherian X.toScheme :=
    { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }
  obtain ⟨S, hSf, hSc, hSi, hS⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible W.isOpen.isClosed_compl
  have hWne : (W : Set X.toScheme).Nonempty := by
    obtain ⟨w⟩ := hW
    exact ⟨w.1, w.2⟩
  have := hSf.to_subtype
  refine (Set.finite_range fun t : S => (hSi t.1 t.2).genericPoint).preimage
    Subtype.val_injective.injOn |>.subset fun P hP => ?_
  have hPW : P.1 ∉ (W : Set X.toScheme) := fun h => hP (ordAt_eq_zero_of_isUnit hu' hu h)
  have hPS : P.1 ∈ ⋃₀ S := hS ▸ hPW
  obtain ⟨t, htS, hPt⟩ := hPS
  have htW : t ⊆ (W : Set X.toScheme)ᶜ := hS ▸ Set.subset_sUnion_of_mem htS
  exact ⟨⟨t, htS⟩,
    (PrimeDivisor.eq_genericPoint_of_mem hWne (hSc t htS) (hSi t htS) htW P hPt).symm⟩

/-- The divisor `div φ` of a rational function `φ`: its coefficient at a prime divisor `P` is the order of `φ` along `P`. -/
noncomputable def divisorOf (φ : FF X) : Divisor ℤ X :=
  Finsupp.ofSupportFinite (fun P => ordAt φ P) (finite_ordAt_ne_zero φ)

@[simp]
theorem divisorOf_apply (φ : FF X) (P : PrimeDivisor X) : divisorOf φ P = ordAt φ P := rfl

/-- A nonzero rational function is the divisor of `div φ` on all of `X`. -/
theorem isDivOn_divisorOf {φ : FF X} (hφ : φ ≠ 0) : IsDivOn (divisorOf φ) φ Set.univ :=
  ⟨hφ, fun _ _ => rfl⟩

/-- The divisor of a nonzero rational function is principal. -/
theorem isPrincipal_divisorOf {φ : FF X} (hφ : φ ≠ 0) : IsPrincipal (divisorOf φ) :=
  ⟨φ, isDivOn_divisorOf hφ⟩

/-- `D` is the divisor of `φ` on all of `X` exactly when `φ ≠ 0` and `D = div φ`. -/
theorem isDivOn_univ_iff {D : Divisor ℤ X} {φ : FF X} :
    IsDivOn D φ Set.univ ↔ φ ≠ 0 ∧ D = divisorOf φ :=
  ⟨fun h => ⟨h.1, Finsupp.ext fun P => h.2 P trivial⟩,
    fun h => h.2 ▸ isDivOn_divisorOf h.1⟩

/-- A nonzero section `φ` of `D` gives the effective member `D + div φ` of the linear system `|D|`. -/
theorem exists_isLinSysMember {D : Divisor ℤ X} {φ : FF X} (hφ : φ ∈ RRSpace D) (h0 : φ ≠ 0) :
    ∃ E : Divisor ℤ X, 0 ≤ E ∧ IsLinSysMember D φ E := by
  refine ⟨D + divisorOf φ, Finsupp.le_def.mpr fun P => ?_, hφ, h0, fun P _ => ?_⟩
  · have := (mem_RRSpace_iff.mp hφ).resolve_left h0 P
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, divisorOf_apply]
    linarith
  · rw [add_sub_cancel_left, divisorOf_apply]

end MinimalModel
