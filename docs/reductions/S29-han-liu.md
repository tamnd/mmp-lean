# S29 proved-mod: the plan for the reduction of Han and Liu

S29 `HanLiuReduction` (`MinimalModel/Statements/Termination.lean`) says: in dimension `d`, assume the ACC for the global mlds of enc pairs with coefficients in a finite set (`EncMldACC k d` of `Boundedness.lean`), and the termination of `ℚ`-factorial terminal flips (`QFactorialTerminalTermination k d`). Then each sequence of lc flips terminates in each dimension `m ≤ d` (`Termination k m`). This file is the plan for proving S29 modulo named hypotheses, the status `proved-mod` of spec 14.2. Each hypothesis is a `def … : Prop` in a new pinned file, never an `axiom`, like H1 to H6 of S5, and each one is a published theorem.

## The source

J. Han and J. Liu, "On termination of flips and exceptionally non-canonical singularities", Geom. Topol. 29 (2025) 399-441, arXiv:2209.13122, Section 4.1. The proof of Theorem 1.1 there has two parts.

- **The klt case.** Let `(X_i, B_i)` be klt flips of dimension `d`. Let `D(X_i, B_i)≤1` be the exceptional divisors with log discrepancy at most one (Definition 4.2). These sets are finite and decrease, so they are constant from some `i₀` on. For each such divisor `E`, the log discrepancies `a(E, X_i, B_i)` do not decrease, and their values lie in a set `⋃ Γ_i` with the DCC. Lemma 4.3 and the ACC for enc pairs give that this set also has the ACC, so the log discrepancies become constant from some `i₁` on. Then the source extracts the divisors of `D(X_{i₁}, B_{i₁})≤1` on a `ℚ`-factorial model (BCHM Corollary 1.4.3), which is terminal, and lifts the flips to an infinite sequence of `ℚ`-factorial terminal flips. This contradicts the second hypothesis.
- **The general case.** Lemma 4.1 moves both hypotheses from dimension `d` down to each dimension `m ≤ d`. Induction on the dimension and the klt case give the termination of klt flips in each dimension up to `m`. Special termination then gives the termination of lc flips in dimension `m`.

## The named hypotheses

The new pinned file is `MinimalModel/Statements/HanLiuHypotheses.lean`. It defines three helpers and five hypotheses.

- `KltTermination k n`: each sequence of flips of a projective klt pair of dimension `n` is finite. This is the klt case of S20 `Termination`.
- `exceptionalDivisorsLeOne P`: the set `D(X, Δ)≤1` of Definition 4.2, the divisorial valuations of `k(X)` that are exceptional over `X` with a log discrepancy at most one.
- `exceptionalLogDiscrepanciesLeOne P`: the set `Γ` of Lemma 4.3, the exceptional log discrepancies in `[0, 1]`.

| Name | Content | Source |
| --- | --- | --- |
| HL1 `HanLiuDimensionDescent` | For `d ≥ 2`, `EncMldACC k d` gives `EncMldACC k m` for each `m ≤ d`, and `QFactorialTerminalTermination k d` gives it for each `m ≤ d`. | Han and Liu, Lemma 4.1. The proof takes the product with an elliptic curve (KM98 Proposition 2.36; Chen and Han, Lemma 3.3). |
| HL2 `LcTerminationOfKltTermination` | If `KltTermination k m` holds for each `m ≤ d`, then `Termination k d` holds. | Special termination: Lazić, Moraga and Tsakanikas, arXiv:2007.06458, Lemma 2.14, from Fujino, Foundations of the minimal model program, Lemmas 4.3.8 and 4.9.3. The source needs only `ℚ`-factorial klt pairs, so this form is weaker. Han and Liu cite Shokurov 2004, Fujino 2007, Chen and Tsakanikas, Lemma 2.17(1), and Han and Li 2022. |
| HL3 `FlipLogDiscrepancies` | (1) A log discrepancy depends only on the valuation. (2) For a klt pair, `D(X, Δ)≤1` is finite. (3) A flip keeps the dimension and is a birational map `σ` over the base. A divisor exceptional over the flipped model is exceptional over the old one, and `a(E, X_A, Δ_A) ≤ a(E, X_B, Δ_B)`. | KM98 Definition 2.25, Proposition 2.36(2) and Lemma 3.38; Chen and Tsakanikas, Lemma 2.17. |
| HL4 `HanLiuEncSequence` | Take klt pairs `(X_i, B_i)` of dimension `d` with coefficients in a finite set `Γ ⊆ [0, 1]`, with `1 ≤ #Γ_i ≤ N`. If `⋃ Γ_i` has the DCC but not the ACC, then there are enc pairs of dimension `d` with coefficients in a finite set whose global mlds increase strictly. | Han and Liu, Lemma 4.3, with finite coefficients. It drops the conclusions on `ℚ`-factoriality and on the bound for the mlds. Its proof uses Liu 2018, Lemma 5.3. |
| HL5 `TerminalLiftOfFlips` | Take klt flips of dimension `d` that keep the log discrepancy of each divisor in `D(X_i, B_i)≤1`. Then some projective `ℚ`-factorial terminal pair of dimension `d` has an infinite sequence of flips. | The claim in the proof of Theorem 1.1 of Han and Liu; BCHM Corollary 1.4.3; compare Chen and Tsakanikas, Lemma 2.18. |

HL3 holds the facts about log discrepancies that the vocabulary does not prove yet. `LogDiscrepancyIs` is a relation, and it has no lemma for uniqueness or for flips. The bridge `IsBirMapOver` of `BasicRelative.lean` carries the flip as an isomorphism of function fields. HL4 and HL5 are the two deep inputs of the klt case. HL1 and HL2 are the two deep inputs of the general case.

## The proof

The new file is `MinimalModel/Reductions/HanLiu.lean`.

| Step | Content | Lines |
| --- | --- | --- |
| R1 | The combinatorial core, with no geometry. A decreasing sequence of finite sets is constant from some index on. A monotone sequence with values in a set with the ACC is constant from some index on. A finite union of the ranges of monotone sequences is partially well ordered, so it has the DCC. Together these give `exists_stable_of_acc`: the sets and the values on them become constant. | about 100 |
| R2 | Valuations along a sequence of flips. A divisorial valuation pulled back along an isomorphism of function fields of varieties of the same dimension is divisorial (`IsDivisorial.comap`). The composite `τ_i : k(X_i) ≅ k(X_0)` of the first `i` flips. The sets `D_i` and the log discrepancies `b_i` moved to `k(X_0)`. | about 100 |
| R3 | The klt case `kltTermination_of_hypotheses`. HL3 makes each model klt and the sets `D_i` finite and decreasing, with nondecreasing log discrepancies. HL4 and `EncMldACC` give the ACC that `exists_stable_of_acc` needs. HL5 applied to the shifted sequence contradicts `QFactorialTerminalTermination`. | about 150 |
| R4 | `Reductions.hanLiu`, by strong induction on `m ≤ d`. Dimension zero is `termination_zero`. For `m ≥ 1`, HL1 gives the two hypotheses in dimension `m`, R3 gives `KltTermination k m`, the induction gives it below `m`, and HL2 concludes. | about 30 |

The total is about 400 lines of proof and 100 lines of statements. The index files change as usual: `MinimalModel.lean`, `MinimalModel/Fidelity/Axioms.lean` (the import, the files sentence, the module list, and the five hypotheses in the statements list), `formalization.yaml` (the hypotheses as `kind: statement`, `status: known`, and the theorem as `status: proved-mod`), `manifests/statements.sha256` and `CHANGELOG.md`.

The main theorem has this form.

```lean
theorem Reductions.hanLiu (h1 : HanLiuDimensionDescent k) (h2 : LcTerminationOfKltTermination k)
    (h3 : FlipLogDiscrepancies k) (h4 : HanLiuEncSequence k) (h5 : TerminalLiftOfFlips k)
    (d : ℕ) : HanLiuReduction k d
```

## Faithfulness

- HL1, HL2 and HL4 are published lemmas in the forms their sources state, or in weaker forms. HL3 collects textbook facts. HL5 is a claim inside a published proof, and its proof there is half a page.
- HL5 only asks the flips to keep the log discrepancies of `D(X_i, B_i)≤1`. That is all the source uses: from that point on, no divisor of `D(X_i, B_i)≤1` is contracted, so each step of the lifted program is a flip.
- The vocabulary asks every model to be projective, as `Termination` does. The source does not. The lifted flips are projective, since each one is a step of a program over the projective base of a flip.

## Status

S29 is `proved-mod` HL1 to HL5. The proof in parts R1 to R4 is `MinimalModel.Reductions.hanLiu` in `MinimalModel/Reductions/HanLiu.lean`. Discharging a hypothesis is separate work. HL3 needs uniqueness and monotonicity of log discrepancies in the vocabulary. HL1 needs products of varieties. HL2, HL4 and HL5 need the MMP with scaling and the extraction of divisors (BCHM Corollary 1.4.3), so they are far off.
