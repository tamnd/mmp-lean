/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Kahler.ComplexPositivity

/-!
# Divisorial contractions, flips and programs of the Kähler minimal model program

This file is the second part of layer 4 of the vocabulary of route R9 (the Kähler setting). It gives the steps of the minimal model program for compact Kähler spaces and the programs made of them, as in Höring-Peternell (Minimal models for Kähler threefolds, Invent. Math. 203 (2016), Section 2 and Theorem 1.1). It does not state S59 `KahlerThreefoldMMP`.

* `Hom.exceptionalLocus f`: the points of the source near which `f` is not an isomorphism onto an open set.
* `Hom.IsBimeromorphicContraction f`: `f` is proper and bimeromorphic, and its target is normal. By Zariski's main theorem its fibres are connected, so it is a contraction in the sense of Höring and Peternell.
* `Hom.IsDivisorialContraction f`: `f` is a bimeromorphic contraction onto a `ℚ`-factorial space, its exceptional locus is a prime divisor, and `-K` of the source is ample relative to `f`: for some `m > 0`, the dual of the line bundle `ω^{[m]}` of some data `T` (`LineBundle.inv`, `LineBundle.IsRelAmple`) is ample relative to `f`.
* `Hom.IsSmallContraction f`: `f` is a bimeromorphic contraction whose exceptional locus is not empty and contains no prime divisor. The exceptional locus of a bimeromorphic map is analytic, so this says that it has codimension at least two.
* `Hom.IsFlip f f⁺`: `f : X → Z` is a small contraction with `-K_X` ample relative to `f`, and `f⁺ : X⁺ → Z` is a bimeromorphic contraction from a `ℚ`-factorial space whose exceptional locus contains no prime divisor, with `K_{X⁺}` ample relative to `f⁺`.
* `IsKahlerMMPProgram X X'`: there is a finite sequence of divisorial contractions and flips from `X` to `X'`. Each new space is `ℚ`-factorial and compact Kähler, and it has terminal singularities.

Höring and Peternell also ask that the relative Picard number of each step is one, so that each step contracts a `K`-negative extremal ray. This file omits it, because the Picard group of a complex space and its relative version are not defined yet. For a divisorial contraction onto a `ℚ`-factorial space whose exceptional locus is one prime divisor, the relative Picard number is one anyway. The flips are not required to be extremal (relative Picard number one), so the class of programs is wider than that of Höring and Peternell, and an existence statement about these programs is weaker than theirs. The reviewers of the checks F5 and F6 should check this deviation. The steps of a program are still `K`-negative, by the condition on `-K`. The exceptional locus of a bimeromorphic map is not shown to be analytic, and the target of a divisorial contraction is not shown to be compact.

The checks F2 and F3 are in `MinimalModel/Fidelity/ComplexMMP.lean`.
-/

open CategoryTheory

noncomputable section

namespace MinimalModel

namespace ReducedComplexSpace

namespace Hom

variable {X Y : ReducedComplexSpace} (f : Y ⟶ X)

/-- The exceptional locus of `f`: the points of the source near which `f` is not an isomorphism onto an open set. -/
def exceptionalLocus : Set Y.toLocallyRingedSpace :=
  {y | ¬ f.IsLocalIsoAt y}

/-- `f` is a bimeromorphic contraction: it is proper and bimeromorphic, and its target is normal. -/
def IsBimeromorphicContraction : Prop :=
  f.IsBimeromorphic ∧ X.IsNormal

/-- `f` is a divisorial contraction: a bimeromorphic contraction onto a `ℚ`-factorial space whose exceptional locus is a prime divisor, such that `-K` of the source is ample relative to `f`. -/
def IsDivisorialContraction : Prop :=
  f.IsBimeromorphicContraction ∧ X.IsQFactorial ∧ (∃ E : Y.PrimeDivisor, f.exceptionalLocus = E.1) ∧
    ∃ (m : ℕ) (T : Y.CanonicalPowerFrame m), 0 < m ∧ T.L.inv.IsRelAmple f

/-- `f` is a small contraction: a bimeromorphic contraction whose exceptional locus is not empty and contains no prime divisor. -/
def IsSmallContraction : Prop :=
  f.IsBimeromorphicContraction ∧ f.exceptionalLocus.Nonempty ∧
    ∀ E : Y.PrimeDivisor, ¬ E.1 ⊆ f.exceptionalLocus

/-- `f⁺ : X⁺ → Z` is the flip of `f : X → Z`. The map `f` is a small contraction with `-K_X` ample relative to `f`. The map `f⁺` is a bimeromorphic contraction from a `ℚ`-factorial space whose exceptional locus contains no prime divisor, and `K_{X⁺}` is ample relative to `f⁺`.

The map `f` is not required to be extremal (relative Picard number one), as it is in Höring and Peternell, because the relative Picard group is not defined yet. So this is a wider class of flips than theirs, and the reviewers of the checks F5 and F6 should check this deviation. -/
def IsFlip {Z Xp : ReducedComplexSpace} (f : Y ⟶ Z) (fp : Xp ⟶ Z) : Prop :=
  f.IsSmallContraction ∧ (∃ (m : ℕ) (T : Y.CanonicalPowerFrame m), 0 < m ∧ T.L.inv.IsRelAmple f) ∧
    Xp.IsQFactorial ∧ fp.IsBimeromorphicContraction ∧
    (∀ E : Xp.PrimeDivisor, ¬ E.1 ⊆ fp.exceptionalLocus) ∧
    ∃ (m : ℕ) (T : Xp.CanonicalPowerFrame m), 0 < m ∧ T.L.IsRelAmple fp

end Hom

/-- A program of the Kähler minimal model program from `X` to `X'`: a finite sequence of divisorial contractions and flips. Each new space is `ℚ`-factorial and compact Kähler, and it has terminal singularities.

The flips are not required to be extremal (relative Picard number one), so these programs form a wider class than those of Höring and Peternell, and an existence statement about them is weaker than theirs. The reviewers of the checks F5 and F6 should check this deviation. -/
inductive IsKahlerMMPProgram : ReducedComplexSpace → ReducedComplexSpace → Prop
  /-- The program with no step. -/
  | refl (X : ReducedComplexSpace) : IsKahlerMMPProgram X X
  /-- A divisorial contraction `f : X → Y`, followed by a program from `Y`. -/
  | divisorial {X Y X' : ReducedComplexSpace} (f : X ⟶ Y) : f.IsDivisorialContraction →
      Y.IsTerminal → Y.IsCompactKahler → IsKahlerMMPProgram Y X' → IsKahlerMMPProgram X X'
  /-- The flip `f⁺ : X⁺ → Z` of `f : X → Z`, followed by a program from `X⁺`. -/
  | flip {X Z Xp X' : ReducedComplexSpace} (f : X ⟶ Z) (fp : Xp ⟶ Z) : f.IsFlip fp →
      Xp.IsTerminal → Xp.IsCompactKahler → IsKahlerMMPProgram Xp X' → IsKahlerMMPProgram X X'

/-- Two programs can be composed. -/
theorem IsKahlerMMPProgram.trans {X Y Z : ReducedComplexSpace} (h : IsKahlerMMPProgram X Y)
    (h' : IsKahlerMMPProgram Y Z) : IsKahlerMMPProgram X Z := by
  induction h with
  | refl => exact h'
  | divisorial f hf hY hK _ ih => exact .divisorial f hf hY hK (ih h')
  | flip f fp hf hT hK _ ih => exact .flip f fp hf hT hK (ih h')

end ReducedComplexSpace

end MinimalModel
