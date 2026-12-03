/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ComplexMMP
import MinimalModel.Fidelity.ComplexPositivity
import MinimalModel.Fidelity.ComplexTorusQFactorial
import MinimalModel.Fidelity.KahlerSpaces
import MinimalModel.Statements.KahlerMMP

/-!
# Fidelity: the minimal model program for compact Kähler threefolds

Checks F2 and F3 of spec 06.3 for S59 `KahlerThreefoldMMP` of `MinimalModel/Statements/KahlerMMP.lean`.

* F2. On each open set of `ℂⁿ` the canonical class is nef and pseudoeffective (`ofOpen_isCanonicalNef`, `ofOpen_isCanonicalPseudoeffective`), so the point is a compact Kähler space whose canonical class is nef (`pointComplexSpace_isCanonicalNef`). A space whose canonical class is nef satisfies the conclusion of S59, with the program with no step (`kahlerThreefoldMMP_of_isCanonicalNef`). A program from a `ℚ`-factorial compact Kähler space with terminal singularities ends with such a space (`IsKahlerMMPProgram.isTerminal_isCompactKahler_isQFactorial`). So the space that S59 gives is a minimal model in the sense of Höring and Peternell: it is `ℚ`-factorial and compact Kähler with terminal singularities, and its canonical class is nef (`KahlerThreefoldMMP.exists_minimalModel`).
* F2. The torus `ℂ³ / ℤ[i]³` meets all the hypotheses of S59 (`complexTorus_kahlerThreefoldMMP_hypotheses`). Its canonical bundle is trivial, with the frame `dz₁ ∧ dz₂ ∧ dz₃` (`ComplexManifold.translationFrame`), so its canonical class is nef and pseudoeffective (`ComplexTorus.complexSpace_isCanonicalNef`, `ComplexTorus.complexSpace_isCanonicalPseudoeffective`). The program with no step gives the conclusion of S59 for the torus (`complexTorus_kahlerThreefoldMMP`).
* F3. Each half of the conclusion is needed. Without the condition that the canonical class of the end is nef, the statement holds with the program with no step (`kahlerThreefoldMMP_without_nef`). Without the program, it holds with the point as the end (`kahlerThreefoldMMP_without_program`).

The torus is the instance of the plan `docs/fidelity/S59-instance.md`. This file contains step P8 of that plan. The point meets all the hypotheses of S59 but the dimension (`pointComplexSpace_isCompactKahler`, `pointComplexSpace_isCanonicalNef`).
-/

namespace MinimalModel

open ReducedComplexSpace

namespace ComplexLocalModel

variable {n : ℕ} {V : Set (Fin n → ℂ)} (hV : IsOpen V)

/-- **F2.** On an open set of `ℂⁿ`, the canonical class is nef. -/
theorem ofOpen_isCanonicalNef : (ofOpen hV).toReducedComplexSpace.IsCanonicalNef :=
  ⟨1, canonicalPowerFrame hV, one_pos, LineBundle.trivial_isNef (isKahler _) ⊤⟩

/-- **F2.** On an open set of `ℂⁿ`, the canonical class is pseudoeffective. -/
theorem ofOpen_isCanonicalPseudoeffective :
    (ofOpen hV).toReducedComplexSpace.IsCanonicalPseudoeffective :=
  ⟨1, canonicalPowerFrame hV, one_pos, LineBundle.trivial_isPseudoeffective ⊤⟩

end ComplexLocalModel

/-- **F2.** The canonical class of the point is nef. -/
theorem pointComplexSpace_isCanonicalNef : pointComplexSpace.IsCanonicalNef :=
  ComplexLocalModel.ofOpen_isCanonicalNef isOpen_univ

namespace ReducedComplexSpace

/-- **F2.** A program from a `ℚ`-factorial compact Kähler space with terminal singularities ends with such a space. -/
theorem IsKahlerMMPProgram.isTerminal_isCompactKahler_isQFactorial {X X' : ReducedComplexSpace}
    (h : IsKahlerMMPProgram X X') (hT : X.IsTerminal) (hK : X.IsCompactKahler)
    (hQ : X.IsQFactorial) : X'.IsTerminal ∧ X'.IsCompactKahler ∧ X'.IsQFactorial := by
  revert hT hK hQ
  induction h with
  | refl => exact fun hT hK hQ => ⟨hT, hK, hQ⟩
  | divisorial f hf hY hKY _ ih => exact fun _ _ _ => ih hY hKY hf.2.1
  | flip f fp hf hT' hK' _ ih => exact fun _ _ _ => ih hT' hK' hf.2.2.1

end ReducedComplexSpace

/-- **F2.** A space whose canonical class is nef satisfies the conclusion of S59, with the program with no step. -/
theorem kahlerThreefoldMMP_of_isCanonicalNef (X : ReducedComplexSpace) (hX : X.IsCanonicalNef) :
    ∃ X' : ReducedComplexSpace, IsKahlerMMPProgram X X' ∧ X'.IsCanonicalNef :=
  X.exists_isKahlerMMPProgram_of_isCanonicalNef hX

/-- **F2.** S59 gives a minimal model in the sense of Höring and Peternell: a program to a `ℚ`-factorial compact Kähler space with terminal singularities whose canonical class is nef. -/
theorem KahlerThreefoldMMP.exists_minimalModel (h : KahlerThreefoldMMP) (X : ReducedComplexSpace)
    (hK : X.IsCompactKahler) (hd : ∀ x, X.dimAt x = 3) (hQ : X.IsQFactorial) (hT : X.IsTerminal)
    (hX : X.IsCanonicalPseudoeffective) :
    ∃ X' : ReducedComplexSpace, IsKahlerMMPProgram X X' ∧ X'.IsTerminal ∧ X'.IsCompactKahler ∧
      X'.IsQFactorial ∧ X'.IsCanonicalNef := by
  obtain ⟨X', hp, hN⟩ := h X hK hd hQ hT hX
  exact ⟨X', hp, (hp.isTerminal_isCompactKahler_isQFactorial hT hK hQ).1,
    (hp.isTerminal_isCompactKahler_isQFactorial hT hK hQ).2.1,
    (hp.isTerminal_isCompactKahler_isQFactorial hT hK hQ).2.2, hN⟩

/-- **F3.** Without the condition that the canonical class of the end is nef, S59 is trivial: the program with no step works. -/
theorem kahlerThreefoldMMP_without_nef :
    ∀ X : ReducedComplexSpace, X.IsCompactKahler → (∀ x, X.dimAt x = 3) → X.IsQFactorial →
      X.IsTerminal → X.IsCanonicalPseudoeffective → ∃ X' : ReducedComplexSpace, IsKahlerMMPProgram X X' :=
  fun X _ _ _ _ _ => ⟨X, .refl X⟩

/-- **F3.** Without the program, S59 is trivial: the point is a compact Kähler space whose canonical class is nef. -/
theorem kahlerThreefoldMMP_without_program :
    ∀ X : ReducedComplexSpace, X.IsCompactKahler → (∀ x, X.dimAt x = 3) → X.IsQFactorial →
      X.IsTerminal → X.IsCanonicalPseudoeffective →
        ∃ X' : ReducedComplexSpace, X'.IsCompactKahler ∧ X'.IsCanonicalNef :=
  fun _ _ _ _ _ _ => ⟨pointComplexSpace, pointComplexSpace_isCompactKahler,
    pointComplexSpace_isCanonicalNef⟩

namespace ComplexTorus

variable (n : ℕ)

/-- **F2.** The canonical class of the torus `ℂⁿ / ℤ[i]ⁿ` is nef. The frame `dz₁ ∧ ⋯ ∧ dzₙ` makes the canonical bundle trivial, and the trivial line bundle on a Kähler space is nef. -/
theorem complexSpace_isCanonicalNef : (complexSpace n).IsCanonicalNef :=
  ⟨1, ComplexManifold.translationFrame (m := n) (M := Torus n) (hasTranslationCharts n), one_pos,
    LineBundle.trivial_isNef (isKahler n) ⊤⟩

/-- **F2.** The canonical class of the torus `ℂⁿ / ℤ[i]ⁿ` is pseudoeffective. This is the hypothesis `IsCanonicalPseudoeffective` of S59 (`KahlerThreefoldMMP`) for `n = 3`. -/
theorem complexSpace_isCanonicalPseudoeffective : (complexSpace n).IsCanonicalPseudoeffective :=
  ⟨1, ComplexManifold.translationFrame (m := n) (M := Torus n) (hasTranslationCharts n), one_pos,
    LineBundle.trivial_isPseudoeffective ⊤⟩

end ComplexTorus

/-- **F2.** The torus `ℂ³ / ℤ[i]³` meets all the hypotheses of S59. It is compact Kähler, of dimension three at each point, `ℚ`-factorial, with terminal singularities, and its canonical class is pseudoeffective. -/
theorem complexTorus_kahlerThreefoldMMP_hypotheses :
    (ComplexTorus.complexSpace 3).IsCompactKahler ∧ (∀ x, (ComplexTorus.complexSpace 3).dimAt x = 3) ∧
      (ComplexTorus.complexSpace 3).IsQFactorial ∧ (ComplexTorus.complexSpace 3).IsTerminal ∧
        (ComplexTorus.complexSpace 3).IsCanonicalPseudoeffective :=
  ⟨ComplexTorus.isCompactKahler 3, ComplexTorus.complexSpace_three_dimAt,
    ComplexTorus.complexSpace_three_isQFactorial, ComplexTorus.complexSpace_three_isTerminal,
    ComplexTorus.complexSpace_isCanonicalPseudoeffective 3⟩

/-- **F2.** The torus `ℂ³ / ℤ[i]³` is an instance of S59. It meets all the hypotheses of S59, and the program with no step gives the conclusion, because the canonical class of the torus is nef. -/
theorem complexTorus_kahlerThreefoldMMP :
    ((ComplexTorus.complexSpace 3).IsCompactKahler ∧
      (∀ x, (ComplexTorus.complexSpace 3).dimAt x = 3) ∧ (ComplexTorus.complexSpace 3).IsQFactorial ∧
        (ComplexTorus.complexSpace 3).IsTerminal ∧
          (ComplexTorus.complexSpace 3).IsCanonicalPseudoeffective) ∧
      ∃ X' : ReducedComplexSpace, IsKahlerMMPProgram (ComplexTorus.complexSpace 3) X' ∧
        X'.IsCanonicalNef :=
  ⟨complexTorus_kahlerThreefoldMMP_hypotheses,
    kahlerThreefoldMMP_of_isCanonicalNef _ (ComplexTorus.complexSpace_isCanonicalNef 3)⟩

end MinimalModel
