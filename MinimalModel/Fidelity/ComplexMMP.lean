/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ComplexTerminal
import MinimalModel.Kahler.ComplexMMP

/-!
# Fidelity: divisorial contractions, flips and programs

Checks F2 and F3 of spec 06.3 for `MinimalModel/Kahler/ComplexMMP.lean`. It does not state S59 `KahlerThreefoldMMP`.

* F2. The identity of a normal space is a bimeromorphic contraction (`isBimeromorphicContraction_id`), so the condition is not empty. A space whose canonical class is nef has a program to a space whose canonical class is nef, the program with no step (`exists_isKahlerMMPProgram_of_isCanonicalNef`), and programs can be composed (`IsKahlerMMPProgram.trans`).
* F3. The identity is an isomorphism near each point, so its exceptional locus is empty (`exceptionalLocus_id`). So the identity is neither a divisorial contraction (`not_isDivisorialContraction_id`) nor a small contraction (`not_isSmallContraction_id`), and no flip starts from the identity (`not_isFlip_id`). So each step of a program changes the space.

No divisorial contraction or flip of a compact Kähler space is built here. That needs the blow-up of a complex space, which is not defined yet.
-/

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace MinimalModel

namespace ReducedComplexSpace

variable (X : ReducedComplexSpace)

/-- The identity is an isomorphism near each point. -/
theorem isLocalIsoAt_id (y : X.toLocallyRingedSpace) : (𝟙 X : X ⟶ X).IsLocalIsoAt y :=
  ⟨⊤, trivial, (⊤ : TopologicalSpace.Opens X.toLocallyRingedSpace).isOpenEmbedding', fun y' _ => by
    change IsIso (LocallyRingedSpace.Hom.stalkMap (𝟙 X.toLocallyRingedSpace) y')
    rw [LocallyRingedSpace.stalkMap_id]
    exact (Iso.refl _).isIso_hom⟩

/-- **F3.** The exceptional locus of the identity is empty. -/
theorem exceptionalLocus_id : (𝟙 X : X ⟶ X).exceptionalLocus = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun y hy => hy (X.isLocalIsoAt_id y)

/-- The identity is proper and bimeromorphic. -/
theorem isBimeromorphic_id : (𝟙 X : X ⟶ X).IsBimeromorphic :=
  ⟨isProperMap_id, ∅, isAnalyticSubset_empty X, interior_empty, by simp,
    ⟨fun _ _ => Set.notMem_empty _, fun _ _ _ _ h => h, fun x _ => ⟨x, Set.notMem_empty _, rfl⟩⟩,
    fun y _ => X.isLocalIsoAt_id y⟩

/-- **F2.** The identity of a normal space is a bimeromorphic contraction. -/
theorem isBimeromorphicContraction_id (hX : X.IsNormal) :
    (𝟙 X : X ⟶ X).IsBimeromorphicContraction :=
  ⟨X.isBimeromorphic_id, hX⟩

/-- **F3.** The identity is not a divisorial contraction: its exceptional locus is empty, and a prime divisor is not empty. -/
theorem not_isDivisorialContraction_id : ¬ (𝟙 X : X ⟶ X).IsDivisorialContraction := by
  rintro ⟨-, -, ⟨E, hE⟩, -⟩
  obtain ⟨y, hy⟩ := E.2.1.2.1
  rw [exceptionalLocus_id] at hE
  rw [← hE] at hy
  exact hy

/-- **F3.** The identity is not a small contraction: its exceptional locus is empty. -/
theorem not_isSmallContraction_id : ¬ (𝟙 X : X ⟶ X).IsSmallContraction := by
  rintro ⟨-, hne, -⟩
  rw [exceptionalLocus_id] at hne
  exact Set.not_nonempty_empty hne

/-- **F3.** No flip starts from the identity. -/
theorem not_isFlip_id {Xp : ReducedComplexSpace} (fp : Xp ⟶ X) : ¬ (𝟙 X : X ⟶ X).IsFlip fp :=
  fun h => X.not_isSmallContraction_id h.1

/-- **F2.** A space whose canonical class is nef has a program to a space whose canonical class is nef: the program with no step. -/
theorem exists_isKahlerMMPProgram_of_isCanonicalNef (hX : X.IsCanonicalNef) :
    ∃ X', IsKahlerMMPProgram X X' ∧ X'.IsCanonicalNef :=
  ⟨X, .refl X, hX⟩

end ReducedComplexSpace

end MinimalModel
