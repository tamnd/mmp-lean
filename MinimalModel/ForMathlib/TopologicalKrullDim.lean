/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Topology.KrullDimension

/-!
# The Krull dimension of a space with an open cover

Let `α` be a topological space, covered by the ranges of open embeddings `fᵢ : βᵢ → α`. This file shows that the Krull dimension of `α` is at most every common bound of the Krull dimensions of the `βᵢ` (`topologicalKrullDim_le_of_isOpenEmbedding_cover`). If all the `βᵢ` have the same dimension `n`, then `α` has dimension `n` (`topologicalKrullDim_eq_of_isOpenEmbedding_cover`).

The proof restricts a chain of irreducible closed sets to an open set that meets the smallest set of the chain.

These are general facts that are not in Mathlib. They can go upstream.
-/

open Order Set TopologicalSpace Topology

variable {α : Type*} [TopologicalSpace α]

/-- If the ranges of open embeddings `fᵢ : βᵢ → α` cover `α`, then the Krull dimension of `α` is at most every common bound of the Krull dimensions of the `βᵢ`. -/
theorem topologicalKrullDim_le_of_isOpenEmbedding_cover {ι : Type*} {β : ι → Type*}
    [∀ i, TopologicalSpace (β i)] (f : ∀ i, β i → α) (hf : ∀ i, IsOpenEmbedding (f i))
    (hcov : ∀ x, ∃ i, x ∈ range (f i)) {n : WithBot ℕ∞}
    (hn : ∀ i, topologicalKrullDim (β i) ≤ n) : topologicalKrullDim α ≤ n := by
  unfold topologicalKrullDim krullDim
  refine iSup_le fun p => ?_
  obtain ⟨x, hx⟩ := p.head.isIrreducible.nonempty
  obtain ⟨i, y, rfl⟩ := hcov x
  have hmem : ∀ j, p j ∈ {V : IrreducibleCloseds α | (f i ⁻¹' V).Nonempty} := fun j =>
    ⟨y, (p.monotone (Fin.zero_le j) : p 0 ≤ p j) hx⟩
  let q : LTSeries {V : IrreducibleCloseds α | (f i ⁻¹' V).Nonempty} :=
    ⟨p.length, fun j => ⟨p j, hmem j⟩, fun j => p.step j⟩
  let e := (IrreducibleCloseds.orderIsoOfIsOpenEmbedding (f i) (hf i)).symm
  exact (LTSeries.length_le_krullDim (q.map e e.strictMono)).trans (hn i)

/-- If the ranges of open embeddings `fᵢ : βᵢ → α` cover `α` and every `βᵢ` has Krull dimension `n`, then `α` has Krull dimension `n`. -/
theorem topologicalKrullDim_eq_of_isOpenEmbedding_cover {ι : Type*} [Nonempty ι] {β : ι → Type*}
    [∀ i, TopologicalSpace (β i)] (f : ∀ i, β i → α) (hf : ∀ i, IsOpenEmbedding (f i))
    (hcov : ∀ x, ∃ i, x ∈ range (f i)) {n : WithBot ℕ∞}
    (hn : ∀ i, topologicalKrullDim (β i) = n) : topologicalKrullDim α = n := by
  refine le_antisymm (topologicalKrullDim_le_of_isOpenEmbedding_cover f hf hcov fun i => (hn i).le) ?_
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (hn i).symm.le.trans (hf i).isInducing.topologicalKrullDim_le
