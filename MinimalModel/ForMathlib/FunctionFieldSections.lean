/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Sections from rational functions

Let `X` be an integral scheme, and let `W` be a nonempty open set of `X`. Let `φ` be a rational function on `X` that is in the image of the stalk at each point of `W`. Then `φ` is the image of a section of `𝒪_X` on `W` (`AlgebraicGeometry.Scheme.exists_germToFunctionField_eq`). The proof glues the local sections of `φ`. Two local sections agree on the intersection of their open sets, because the map from the sections to the function field is injective and two nonempty open sets of `X` meet.

This is a general fact that is not in Mathlib. It can go upstream.
-/

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme

/-- Let `X` be an integral scheme, and let `W` be a nonempty open set of `X`. A rational function that is in the image of the stalk at each point of `W` is the image of a section on `W`. -/
theorem exists_germToFunctionField_eq {X : Scheme.{u}} [IsIntegral X] (W : X.Opens) [Nonempty W]
    (φ : X.functionField)
    (h : ∀ w ∈ W, ∃ s : X.presheaf.stalk w, algebraMap (X.presheaf.stalk w) X.functionField s = φ) :
    ∃ t : Γ(X, W), X.germToFunctionField W t = φ := by
  choose s hs using h
  have hU : ∀ w : W, ∃ (U : X.Opens) (m : (w : X) ∈ U) (r : Γ(X, U)),
      X.presheaf.germ U w m r = s w w.2 := fun w => X.presheaf.exists_germ_eq _
  choose U hwU r hr using hU
  let U' : W → X.Opens := fun w => U w ⊓ W
  let r' : ∀ w, Γ(X, U' w) := fun w => X.presheaf.map (homOfLE inf_le_left).op (r w)
  have key : ∀ (w : W) (V : X.Opens) [Nonempty V] (i : V ⟶ U' w),
      X.germToFunctionField V (X.presheaf.map i.op (r' w)) = φ := by
    intro w V _ i
    have hw : (w : X) ∈ U w := hwU w
    have : Nonempty (U w) := ⟨⟨w, hw⟩⟩
    simp only [r', germToFunctionField, TopCat.Presheaf.germ_res_apply]
    rw [← algebraMap_germ_eq_germToFunctionField (X := X) (U := U w) (x := (w : X)) hw, hr, hs]
  have hne : ∀ w : W, ((U' w : X.Opens) : Set X).Nonempty := fun w => ⟨w, hwU w, w.2⟩
  have hcompat : TopCat.Presheaf.IsCompatible X.sheaf.1 U' r' := by
    intro i j
    have hij : Nonempty (U' i ⊓ U' j : X.Opens) := by
      obtain ⟨x, hx⟩ := nonempty_preirreducible_inter (U' i).isOpen (U' j).isOpen (hne i) (hne j)
      exact ⟨⟨x, hx⟩⟩
    refine germToFunctionField_injective X (U' i ⊓ U' j) ?_
    change X.germToFunctionField _ (X.presheaf.map _ (r' i)) =
      X.germToFunctionField _ (X.presheaf.map _ (r' j))
    rw [key, key]
  have hcover : W ≤ iSup U' := fun x hx =>
    Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hwU _, hx⟩
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf U' W
    (fun w => homOfLE inf_le_right) hcover r' hcompat
  refine ⟨t, ?_⟩
  obtain ⟨w⟩ := ‹Nonempty W›
  have : Nonempty (U' w) := ⟨⟨w.1, hwU w, w.2⟩⟩
  have h1 := key w (U' w) (𝟙 _)
  rw [CategoryTheory.op_id, X.presheaf.map_id, CategoryTheory.id_apply] at h1
  rw [← h1, ← ht w]
  exact (TopCat.Presheaf.germ_res_apply X.presheaf _ _ _ t).symm

end AlgebraicGeometry.Scheme
