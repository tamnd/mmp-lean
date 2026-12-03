/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Relation
import MinimalModel.Statements.Basic

/-!
# Route R1: the uniform bound in the proof of Hashizume's Theorem 7.2 (part HASH1)

This file checks the part HASH1 of the claim record `claims/arXiv-2609-33679.yaml` of tamnd/mmp: Hashizume, "Full termination of MMP for klt pairs with big boundaries", arXiv:2609.33679 v2, Theorem 7.2, the second and third paragraphs of the proof, and the proof of Theorem 1.1. The statement S25 (`MinimalModel.TerminationBig`) is the main claim of the paper. It is not proved here.

The part is a form of König's lemma. Assume that no infinite sequence of steps starts at a model, and that each model has finitely many next steps up to isomorphism. Then one number `N` bounds the length of each program from the model.

The file has two steps.

* Step 1 has no geometry. A relation `step` on a type `α` and a relation `r` are given. The hypothesis `compat` says that `r` is compatible with `step` on the states that a chain from `a₀` reaches. The hypothesis `fin` says that at each such state, a finite set of next states represents each next state up to `r`. If no infinite chain of steps starts at `a₀`, then one `N` bounds the length of each finite chain from `a₀` (`exists_bound_of_finite_branching`). The relation `r` need not be an equivalence.
* Step 2 applies step 1 to `step = IsMMPStep` on `PairModel k`. If `¬ HasInfiniteProgram A`, then there is `N` with `p.len ≤ N` for each `p : Program A` (`exists_len_le_of_finite_branching`).

The two hypotheses of step 2 are named hypotheses. In the paper they come from the finiteness of the `(K + Δ)`-negative extremal rays when the boundary is big (Lemma 2.7 and BCHM Corollary 3.8.2), from the fact that each ray gives one contraction, and from the uniqueness of the flip. The relation `r` is the marked isomorphism of the paper. Lean has no isomorphism of pairs, so `r` is a variable. The third hypothesis of HASH1, that each step gives a new marked model, is not necessary here.

What is not checked: termination itself, which is the first hypothesis of HASH1, and the finiteness of the next steps. So this file does not prove Theorem 1.1 or S25. It checks that, in the proof of Theorem 7.2, termination and the finite branching give one bound for all programs.

## Main results

* `MinimalModel.exists_bound_of_finite_branching`: König's lemma in the form of step 1.
* `MinimalModel.exists_len_le_of_finite_branching`: the uniform bound on the length of the programs from a pair model.
-/

universe u v

open Relation

namespace MinimalModel

section Konig

variable {α : Type v}

/-- There is a chain of `n` steps of the relation `step` from `a`. -/
def HasChain (step : α → α → Prop) (a : α) (n : ℕ) : Prop :=
  ∃ f : ℕ → α, f 0 = a ∧ ∀ i < n, step (f i) (f (i + 1))

variable {step r : α → α → Prop} {a₀ : α}

/-- A chain of `n` steps gives a chain of `m` steps when `m ≤ n`. -/
theorem HasChain.mono {a : α} {m n : ℕ} (h : HasChain step a n) (hmn : m ≤ n) :
    HasChain step a m := by
  obtain ⟨f, hf0, hf⟩ := h
  exact ⟨f, hf0, fun i hi => hf i (lt_of_lt_of_le hi hmn)⟩

/-- A chain of `n + 1` steps from `a` is a step from `a` to `b` and a chain of `n` steps from `b`. -/
theorem hasChain_succ {a : α} {n : ℕ} :
    HasChain step a (n + 1) ↔ ∃ b, step a b ∧ HasChain step b n := by
  constructor
  · rintro ⟨f, hf0, hf⟩
    refine ⟨f 1, ?_, fun i => f (i + 1), rfl, fun i hi => hf (i + 1) (Nat.succ_lt_succ hi)⟩
    rw [← hf0]
    exact hf 0 (Nat.succ_pos n)
  · rintro ⟨b, hab, g, hg0, hg⟩
    refine ⟨fun i => Nat.casesOn (motive := fun _ => α) i a g, rfl, fun i hi => ?_⟩
    cases i with
    | zero =>
      show step a (g 0)
      rw [hg0]
      exact hab
    | succ j =>
      show step (g j) (g (j + 1))
      exact hg j (Nat.lt_of_succ_lt_succ hi)

/-- A chain moves along the relation `r`, when `r` is compatible with the steps on the states that a chain from `a₀` reaches. -/
theorem HasChain.transport
    (compat : ∀ a a' b, ReflTransGen step a₀ a → ReflTransGen step a₀ a' → r a a' → step a b →
      ∃ b', step a' b' ∧ r b b') :
    ∀ (n : ℕ) {a a' : α}, ReflTransGen step a₀ a → ReflTransGen step a₀ a' → r a a' →
      HasChain step a n → HasChain step a' n := by
  intro n
  induction n with
  | zero =>
    intro a a' _ _ _ _
    exact ⟨fun _ => a', rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    intro a a' ha ha' haa' h
    obtain ⟨b, hab, hb⟩ := hasChain_succ.1 h
    obtain ⟨b', hab', hbb'⟩ := compat a a' b ha ha' haa' hab
    exact hasChain_succ.2 ⟨b', hab', ih (ha.tail hab) (ha'.tail hab') hbb' hb⟩

/-- If the chains from a state `a` that a chain from `a₀` reaches have no bound, then a next state has the same property. The proof is the pigeonhole principle on the finite set of next states that represents each next state up to `r`. -/
theorem exists_step_forall_hasChain
    (compat : ∀ a a' b, ReflTransGen step a₀ a → ReflTransGen step a₀ a' → r a a' → step a b →
      ∃ b', step a' b' ∧ r b b')
    (fin : ∀ a, ReflTransGen step a₀ a →
      ∃ s : Finset α, (∀ c ∈ s, step a c) ∧ ∀ b, step a b → ∃ c ∈ s, r b c)
    {a : α} (ha : ReflTransGen step a₀ a) (h : ∀ n, HasChain step a n) :
    ∃ c, step a c ∧ ∀ n, HasChain step c n := by
  have h1 : ∀ n, ∃ b, step a b ∧ HasChain step b n := fun n => hasChain_succ.1 (h (n + 1))
  choose b hab hb using h1
  obtain ⟨s, hs, hsr⟩ := fin a ha
  have h2 : ∀ n, ∃ c ∈ s, r (b n) c := fun n => hsr (b n) (hab n)
  choose c hcs hc using h2
  obtain ⟨c₀, hc₀⟩ := Finite.exists_infinite_fiber (fun n => (⟨c n, hcs n⟩ : s))
  refine ⟨c₀.1, hs _ c₀.2, fun m => ?_⟩
  obtain ⟨n, hn, hmn⟩ := (Set.infinite_coe_iff.mp hc₀).exists_gt m
  have hcn : c n = c₀.1 := congrArg Subtype.val (show (⟨c n, hcs n⟩ : s) = c₀ from hn)
  have hr : r (b n) c₀.1 := by
    rw [← hcn]
    exact hc n
  exact (HasChain.transport compat n (ha.tail (hab n)) (ha.tail (hs _ c₀.2)) hr (hb n)).mono
    hmn.le

/-- If the chains from `a₀` have no bound, then an infinite chain of steps starts at `a₀`. -/
theorem exists_seq_of_forall_hasChain
    (compat : ∀ a a' b, ReflTransGen step a₀ a → ReflTransGen step a₀ a' → r a a' → step a b →
      ∃ b', step a' b' ∧ r b b')
    (fin : ∀ a, ReflTransGen step a₀ a →
      ∃ s : Finset α, (∀ c ∈ s, step a c) ∧ ∀ b, step a b → ∃ c ∈ s, r b c)
    (h : ∀ n, HasChain step a₀ n) :
    ∃ f : ℕ → α, f 0 = a₀ ∧ ∀ i, step (f i) (f (i + 1)) := by
  have hnext : ∀ x : {a : α // ReflTransGen step a₀ a ∧ ∀ n, HasChain step a n},
      ∃ y : {a : α // ReflTransGen step a₀ a ∧ ∀ n, HasChain step a n}, step x.1 y.1 := by
    intro x
    obtain ⟨c, hc, hcn⟩ := exists_step_forall_hasChain compat fin x.2.1 x.2.2
    exact ⟨⟨c, x.2.1.tail hc, hcn⟩, hc⟩
  choose next hnext using hnext
  let x₀ : {a : α // ReflTransGen step a₀ a ∧ ∀ n, HasChain step a n} :=
    ⟨a₀, ReflTransGen.refl, h⟩
  refine ⟨fun i => (next^[i] x₀).1, rfl, fun i => ?_⟩
  show step (next^[i] x₀).1 (next^[i + 1] x₀).1
  rw [Function.iterate_succ_apply']
  exact hnext _

/-- König's lemma, step 1 of HASH1. Let `r` be compatible with `step` on the states that a chain from `a₀` reaches, and let each such state have a finite set of next states that represents each next state up to `r`. If no infinite chain of steps starts at `a₀`, then one `N` bounds the length of each chain from `a₀`. -/
theorem exists_bound_of_finite_branching
    (compat : ∀ a a' b, ReflTransGen step a₀ a → ReflTransGen step a₀ a' → r a a' → step a b →
      ∃ b', step a' b' ∧ r b b')
    (fin : ∀ a, ReflTransGen step a₀ a →
      ∃ s : Finset α, (∀ c ∈ s, step a c) ∧ ∀ b, step a b → ∃ c ∈ s, r b c)
    (hno : ¬ ∃ f : ℕ → α, f 0 = a₀ ∧ ∀ i, step (f i) (f (i + 1))) :
    ∃ N : ℕ, ∀ n, HasChain step a₀ n → n ≤ N := by
  by_contra hN
  push Not at hN
  refine hno (exists_seq_of_forall_hasChain compat fin fun n => ?_)
  obtain ⟨m, hm, hnm⟩ := hN n
  exact hm.mono hnm.le

end Konig

section Program

variable {k : Type u} [Field k]

/-- Step 2 of HASH1: the uniform bound on the length of the programs from a pair model `A`. Let `r` be a relation on the models, for example the marked isomorphism of Hashizume. Assume that `r` is compatible with the steps on the models that a sequence of steps from `A` reaches, and that each such model has a finite set of next models that represents each next model up to `r`. If no infinite sequence of steps starts at `A`, then one `N` bounds the length of each program from `A`. Both assumptions are named hypotheses: in the paper they come from Lemma 2.7, BCHM Corollary 3.8.2, one contraction for each ray and the uniqueness of the flip. -/
theorem exists_len_le_of_finite_branching {A : PairModel k}
    (r : PairModel k → PairModel k → Prop)
    (compat : ∀ B B' C, ReflTransGen IsMMPStep A B → ReflTransGen IsMMPStep A B' → r B B' →
      IsMMPStep B C → ∃ C', IsMMPStep B' C' ∧ r C C')
    (fin : ∀ B, ReflTransGen IsMMPStep A B →
      ∃ s : Finset (PairModel k), (∀ C ∈ s, IsMMPStep B C) ∧ ∀ C, IsMMPStep B C → ∃ C' ∈ s, r C C')
    (h : ¬ HasInfiniteProgram A) :
    ∃ N : ℕ, ∀ p : Program A, p.len ≤ N := by
  obtain ⟨N, hN⟩ := exists_bound_of_finite_branching compat fin h
  refine ⟨N, fun p => ?_⟩
  by_cases ht : p.len = ⊤
  · exfalso
    refine h ⟨p.model, p.start, fun i => p.step i ?_⟩
    rw [ht]
    exact ENat.natCast_lt_top i
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ht
    have hc : HasChain IsMMPStep A n := ⟨p.model, p.start, fun i hi => p.step i (by
      rw [← hn]
      exact_mod_cast hi)⟩
    rw [← hn]
    exact_mod_cast hN n hc

end Program

end MinimalModel
