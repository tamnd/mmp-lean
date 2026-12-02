/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Kahler.ComplexMMP

/-!
# The minimal model program for compact Kähler threefolds

The statement S59 of family H of spec 06.2.2, planned at S6. It uses the reduced complex spaces of `MinimalModel/Kahler/ComplexSpace.lean`, the Kähler forms of `MinimalModel/Kahler/KahlerSpace.lean`, the `ℚ`-factorial spaces of `MinimalModel/Kahler/ComplexQFactorial.lean`, the terminal singularities of `MinimalModel/Kahler/ComplexTerminal.lean`, the positivity of the canonical class of `MinimalModel/Kahler/ComplexPositivity.lean` and the programs of `MinimalModel/Kahler/ComplexMMP.lean`. It is in its own file so that the pinned statements of the other files do not change.

The checks F2 and F3 are in `MinimalModel/Fidelity/KahlerMMP.lean`.
-/

namespace MinimalModel

open ReducedComplexSpace

/-- S59, the minimal model program for compact Kähler threefolds (Höring and Peternell, Minimal models for Kähler threefolds, Invent. Math. 203 (2016), Theorem 1.1). Let `X` be a normal `ℚ`-factorial compact Kähler space of pure dimension three with terminal singularities. If the canonical class `K_X` is pseudoeffective, then a program of the Kähler minimal model program from `X` ends with a space `X'` whose canonical class is nef. By the definition of a program, `X'` is again `ℚ`-factorial and compact Kähler with terminal singularities, so `X'` is a minimal model of `X`.

This is the "some program" form of the source: Höring and Peternell show that a program exists, and the statement does not claim that each program ends (spec 06.2.3). The case where `K_X` is not pseudoeffective, where the program ends with a Mori fibre space (Höring and Peternell, Mori fibre spaces for Kähler threefolds, J. Math. Sci. Univ. Tokyo 22 (2015)), is not stated, because Mori fibre spaces of complex spaces are not defined yet. The flips are not required to be extremal (relative Picard number one), so the statement is weaker than Höring and Peternell's: it asks for a program in a wider class of programs (see `MinimalModel/Kahler/ComplexMMP.lean`). The relative Picard group of a complex space is not defined yet. The reviewers of the checks F5 and F6 should check this deviation. -/
def KahlerThreefoldMMP : Prop :=
  ∀ X : ReducedComplexSpace, X.IsCompactKahler → (∀ x, X.dimAt x = 3) → X.IsQFactorial →
    X.IsTerminal → X.IsCanonicalPseudoeffective →
      ∃ X' : ReducedComplexSpace, IsKahlerMMPProgram X X' ∧ X'.IsCanonicalNef

end MinimalModel
