/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.PointPairs
import MinimalModel.Statements.OtherSettings

/-!
# Fidelity: S58 and the programs that end

Checks F2 and F3 of spec 06.3 for the statement S58 of family H.

* F3 for S58: without the condition that the program is complete, S58 is trivial. The program of length zero is finite on each model (`exists_finite_program`). So the condition that the last model is minimal or a Mori fibre space carries the content of the statement.
* S58 is the weaker form of spec 06.2.3. If each program from a model ends (`EveryProgramEnds`, the form of S18), then some program from it is complete. So the form of S18 over a perfect field of characteristic `p ≥ 5` gives S58.
* F2 for the conclusion of S58 in dimension 0: the model `(Spec k, 0)` has a complete program, the program of length zero. This holds over each field, also over a perfect field of positive characteristic.

There is no F2 for S58 in dimension 3 here: an instance needs a projective 3-fold with its intersection numbers, which is not cheap.
-/

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace MinimalModel

section General

variable {k : Type u} [Field k]

/-- The program `q` of length `n`, with one more step from its last model to `B`. -/
def Program.snoc {A : PairModel k} (q : Program A) (n : ℕ) (hn : q.len = n) (B : PairModel k)
    (h : IsMMPStep (q.model n) B) : Program A where
  len := (n + 1 : ℕ)
  model i := if i ≤ n then q.model i else B
  start := by simp [q.start]
  step i hi := by
    have hi' : i < n + 1 := by exact_mod_cast hi
    rcases (Nat.lt_succ_iff.mp hi').lt_or_eq with hlt | rfl
    · have h1 : i + 1 ≤ n := hlt
      simp only [hlt.le, h1, ite_true]
      exact q.step i (by rw [hn]; exact_mod_cast hlt)
    · simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false]
      exact h

/-- The last model of `q.snoc n hn B h` is `B`. -/
theorem Program.snoc_model_succ {A : PairModel k} (q : Program A) (n : ℕ) (hn : q.len = n)
    (B : PairModel k) (h : IsMMPStep (q.model n) B) : (q.snoc n hn B h).model (n + 1) = B := by
  simp [Program.snoc]

/-- If each program from `A` ends, then some program from `A` is complete. Extend a program by one step as long as its last model is not minimal and not a Mori fibre space. This never stops only if there is an infinite program. -/
theorem EveryProgramEnds.exists_isComplete {A : PairModel k} (h : EveryProgramEnds A) :
    ∃ q : Program A, q.IsComplete := by
  by_contra hno
  simp only [not_exists] at hno
  let S : Set (PairModel k) := {B | ∃ (q : Program A) (n : ℕ), q.len = n ∧ q.model n = B}
  have hstep : ∀ B ∈ S, ∃ B' ∈ S, IsMMPStep B B' := by
    rintro B ⟨q, n, hn, rfl⟩
    rcases h.2 q n hn with hm | hm | ⟨B', hB'⟩
    · exact absurd ⟨n, hn, Or.inl hm⟩ (hno q)
    · exact absurd ⟨n, hn, Or.inr hm⟩ (hno q)
    · exact ⟨B', ⟨q.snoc n hn B' hB', n + 1, rfl, q.snoc_model_succ n hn B' hB'⟩, hB'⟩
  choose f hfS hf using hstep
  have hA : A ∈ S := ⟨Program.trivial A, 0, rfl, rfl⟩
  let g : ℕ → S := fun i => Nat.rec ⟨A, hA⟩ (fun _ b => ⟨f b.1 b.2, hfS b.1 b.2⟩) i
  exact h.1 ⟨fun i => (g i).1, rfl, fun i => hf (g i).1 (g i).2⟩

end General

section CharP

variable (k : Type u) [Field k]

/-- S58 without the condition that the program is complete: some program is finite. -/
def CharP3foldLcMMPFinite [PerfectField k] (p : ℕ) [CharP k p] : Prop :=
  5 ≤ p → ∀ A : PairModel k, A.X.dim = 3 → IsLc A.P → ∃ q : Program A, q.len ≠ ⊤

/-- F3 for S58: the variant without the completeness of the program holds, with the program of length zero. -/
theorem charP3foldLcMMPFinite [PerfectField k] (p : ℕ) [CharP k p] : CharP3foldLcMMPFinite k p :=
  fun _ A _ _ => exists_finite_program A

/-- The form of S18 over `k` gives S58: if each program from each projective lc 3-fold over `k` ends, then some program from it is complete. -/
theorem charP3foldLcMMP_of_everyProgramEnds [PerfectField k] (p : ℕ) [CharP k p]
    (h : ∀ A : PairModel k, A.X.dim = 3 → IsLc A.P → EveryProgramEnds A) : CharP3foldLcMMP k p :=
  fun _ A hd hlc => (h A hd hlc).exists_isComplete

end CharP

section Point

variable (k : Type u) [Field k]

/-- F2 for the conclusion of S58 in dimension 0: the model `(Spec k, 0)` is lc and it has a complete program, the program of length zero. -/
theorem pointModel_exists_isComplete :
    IsLc (pointModel k).P ∧ ∃ q : Program (pointModel k), q.IsComplete :=
  ⟨pointPair_isLc k, Program.trivial _, 0, rfl, Or.inl (pointModel_isMinimal k)⟩

end Point

end MinimalModel
