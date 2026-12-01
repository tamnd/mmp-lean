/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.FlopSpace
import MinimalModel.Fidelity.SpaceChart

/-!
# The charts of the small resolution of the projective quadric cone

Let `X` be the small resolution of the projective quadric cone of `MinimalModel/Fidelity/FlopSpace.lean`. This file makes the six vertex charts `𝔸³ ⟶ X` charts in the sense of `MinimalModel.SpaceChart` (`MinimalModel.flopSpaceChart`), and draws the first consequences.

* Each point of `X` is in the range of one of the six charts (`MinimalModel.exists_mem_range_flopSpaceChart`).
* So `X` has the Hartogs property at each point (`MinimalModel.isHartogsAt_flopSpace`).
* The generic point of `X` has height three (`MinimalModel.height_genericPoint_flopSpace`).
* Each place of a curve of `X` has a centre on the curve, because `X` is proper (`MinimalModel.Place.exists_isPlaceCentre_flopSpace`).
* The residue field at a curve of `X` is essentially of finite type over `k`, of transcendence degree at most one. So, in characteristic zero, a nonzero function on a curve of `X` has finitely many zeros and poles (`MinimalModel.Place.finite_lt_one_flopSpace`, `MinimalModel.Place.finite_one_lt_flopSpace`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable (k : Type u) [Field k]

/-- The chart `𝔸³ ⟶ X` at the vertex `c` of the polytope, as a chart of the normal variety `X`. -/
def flopSpaceChart (c : Fin 6) : SpaceChart 3 (flopSpace k) where
  hom := flopChart k c
  isOpenImmersion := inferInstanceAs (IsOpenImmersion (flopChart k c))
  comp_str := flopChart_comp_FlopXStr k c

theorem flopSpaceChart_hom (c : Fin 6) : (flopSpaceChart k c).hom = flopChart k c :=
  rfl

/-- Each point of `X` is in the range of one of the six charts. -/
theorem exists_mem_range_flopSpaceChart (x : (flopSpace k).toScheme) :
    ∃ c, x ∈ Set.range (flopSpaceChart k c).hom :=
  exists_mem_range_flopChart k x

/-- The threefold `X` has the Hartogs property at each point. -/
theorem isHartogsAt_flopSpace (x : (flopSpace k).toScheme) : IsHartogsAt x := by
  obtain ⟨c, y, rfl⟩ := exists_mem_range_flopSpaceChart k x
  exact (flopSpaceChart k c).isHartogsAt_hom y

/-- The generic point of `X` has height three. -/
theorem height_genericPoint_flopSpace : height (genericPoint (flopSpace k).toScheme) = 3 := by
  have h := height_genericPoint (flopSpace k)
  rw [topologicalKrullDim_flopSpace] at h
  exact WithBot.coe_injective h

variable {k}

/-- Each place of a curve of `X` has a centre on the curve. -/
theorem Place.exists_isPlaceCentre_flopSpace {C : Curve (flopSpace k)} (w : Place C) :
    ∃ p : (flopSpace k).toScheme, ∃ h : C.1 ⤳ p, IsPlaceCentre w p h := by
  have := isProper_flopSpace k
  exact w.exists_isPlaceCentre

/-- The residue field at a curve of `X` is a `k`-algebra that is essentially of finite type, and its transcendence degree over `k` is at most one. -/
theorem essFiniteType_and_trdeg_residueField_flopSpace (C : Curve (flopSpace k)) :
    letI := ((flopSpace k).toResidueField C.1).toAlgebra
    Algebra.EssFiniteType k ((flopSpace k).toScheme.residueField C.1) ∧
      Algebra.trdeg k ((flopSpace k).toScheme.residueField C.1) ≤ 1 := by
  obtain ⟨c, hc⟩ := exists_mem_range_flopSpaceChart k C.1
  exact (flopSpaceChart k c).essFiniteType_and_trdeg_residueField C hc

/-- Let `k` have characteristic zero. A nonzero function on a curve of `X` has finitely many zeros: there are finitely many places `w` with `w f < 1`. -/
theorem Place.finite_lt_one_flopSpace [CharZero k] {C : Curve (flopSpace k)}
    {f : (flopSpace k).toScheme.residueField C.1} (hf : f ≠ 0) :
    {w : Place C | w.1 f < 1}.Finite := by
  obtain ⟨c, hc⟩ := exists_mem_range_flopSpaceChart k C.1
  exact (flopSpaceChart k c).finite_lt_one hc hf

/-- Let `k` have characteristic zero. A nonzero function on a curve of `X` has finitely many poles: there are finitely many places `w` with `w f > 1`. -/
theorem Place.finite_one_lt_flopSpace [CharZero k] {C : Curve (flopSpace k)}
    {f : (flopSpace k).toScheme.residueField C.1} (hf : f ≠ 0) :
    {w : Place C | 1 < w.1 f}.Finite := by
  obtain ⟨c, hc⟩ := exists_mem_range_flopSpaceChart k C.1
  exact (flopSpaceChart k c).finite_one_lt hc hf

end MinimalModel
