# Changelog

All changes that a user can see are in this file. The format follows Keep a Changelog, and the versions follow Semantic Versioning.

## Unreleased

## v0.0.18 - 2026-11-30

### Added

- The projective line `ℙ¹ = Proj k[X₀, X₁]` as a normal variety over `k` (`MinimalModel.projectiveLine`) in the new file `MinimalModel/Fidelity/ProjectiveLine.lean`. It is the first projective model of positive dimension. The file shows that the structure morphism is proper, that two charts `𝔸¹ ⟶ ℙ¹` cover `ℙ¹`, and that `ℙ¹` has dimension one. It describes the points: the prime divisors are the points of the chart `0` and the point `∞`, and the generic point is the only curve. It gives a `k`-algebra isomorphism of the function field of `ℙ¹` with the function field of `𝔸¹`. The general lemmas that are not in Mathlib are in the new folder `MinimalModel/ForMathlib/`, so they can go upstream: the graded ring `k[X₀, X₁]` and its localizations, the integrality of `Proj` of a graded domain, the Krull dimension of a space with an open cover, and the stalks along an open immersion.
- Divisors, degrees, ampleness and intersection numbers on the projective line `ℙ¹`. The new file `MinimalModel/Fidelity/ProjectiveLineDivisors.lean` shows that each divisor of `ℙ¹` is Cartier (`isCartier_projectiveLine`), that the divisor of `X₁ / X₀` is `[0] - [∞]`, that `[∞]` is ample relative to `ℙ¹ → Spec k`, so that `ℙ¹` is projective (`isProjective_projectiveLine`), and that each place of the generic curve of `ℙ¹` has a centre. It gives the intersection numbers of `ℙ¹` (`intersectionDataProjectiveLine`): the intersection number of a divisor with the only curve is its degree. The new file `MinimalModel/Fidelity/Places.lean` has the general part: on a normal variety whose generic point is the only curve, the places of this curve that have a centre are the prime divisors, and the degree of divisors gives intersection numbers (`intersectionDataOfCurve`). The general lemmas that are not in Mathlib are in the new files `MinimalModel/ForMathlib/ValuationDVR.lean` (the valuation of a discrete valuation ring and the order of vanishing) and `MinimalModel/ForMathlib/FunctionFieldOpenImmersion.lean` (the isomorphism of function fields given by an open immersion and the order of vanishing along it).
- The canonical divisor of the projective line `ℙ¹` and a model of `PairModel`. The new file `MinimalModel/Fidelity/ProjectiveLineCanonical.lean` shows that the divisor of the form `dt`, where `t = X₁ / X₀`, is `-2 [∞]` (`projectiveLineCanonical`). The derivation `d/dt` of each chart is a derivation of `k(ℙ¹)`, and the two charts glue by `dt = -t² d(1 / t)`. The pair `(ℙ¹, 0)` with this canonical divisor, the intersection numbers of `ℙ¹` and the projectivity of `ℙ¹` give `projectiveLinePairModel : PairModel k`, so the structure `PairModel` has a model.
- The checks F2 of spec 06.3 for S04, S33 and S60 on the projective line `ℙ¹`, so these statements have an instance of positive dimension. The new file `MinimalModel/Fidelity/ProjectiveLineF2.lean` shows that the pair `(ℙ¹, 0)` is klt and satisfies the conclusion of the cone theorem with `K · C = -2` (S04, `projectiveLinePairModel_coneTheorem`), and that the lc pair `(ℙ¹, [0] + [∞])` of dimension one has a minimal model (S33, `projectiveLineLcModel_minimalModelConj`). The new file `MinimalModel/Fidelity/ProjectiveLineFoliation.lean` gives the foliation `T_X` of a normal variety, shows that it has rank one on `ℙ¹` with canonical divisor `-2 [∞]`, and shows that the triple `(ℙ¹, T_X, 0)` meets all the hypotheses of S60, with `K_ℱ` not pseudo-effective (`tangentFoliatedModelP1_hypotheses`). The new file `MinimalModel/Fidelity/ProjectiveLineDegree.lean` shows that each place of `ℙ¹` has degree one, so the degree of a divisor is the sum of its coefficients. The new file `MinimalModel/Fidelity/ProjectiveLinePrincipal.lean` shows that a principal divisor of `ℙ¹` has degree zero, so a pseudo-effective divisor has degree at least zero. The new file `MinimalModel/ForMathlib/KaehlerBot.lean` has the general lemmas on the Kähler differentials over the bottom intermediate field.
- The projective plane `ℙ² = Proj k[X₀, X₁, X₂]` and the affine plane `𝔸² = Spec k[T₀, T₁]` as smooth normal varieties of dimension two over `k` (`MinimalModel.projectivePlane`, `MinimalModel.affinePlane`) in the new file `MinimalModel/Fidelity/ProjectivePlane.lean`. It is the first smooth surface of the project, and the base for the checks F2 of S11 and S12. The file shows that the structure morphism of `ℙ²` is proper, that three charts `𝔸² ⟶ ℙ²` cover `ℙ²`, that `ℙ²` is smooth over `k`, and that it has dimension two. The new file `MinimalModel/ForMathlib/HomogeneousLocalizationFin.lean` has the general part, which can go upstream: the degree zero part of the localization of `k[X₀, ..., Xₙ]` at `Xᵢ` is a polynomial ring in `n` variables.
- Divisors, the degree and an ample divisor on the projective plane `ℙ²`. The new file `MinimalModel/Fidelity/AffinePlaneDivisors.lean` shows that each prime divisor of the affine plane `𝔸²` is the divisor of a polynomial, because `k[T₀, T₁]` is a unique factorization domain, and that a polynomial of total degree `d` has order `-d` along the line at infinity (`ordAt_aeval_inv_coordDivisor`). The new file `MinimalModel/Fidelity/ProjectivePlaneDivisors.lean` shows that each divisor of `ℙ²` is Cartier (`isCartier_projectivePlane`), that a principal divisor has degree zero (`planeDegree_eq_zero_of_isPrincipal`), that each divisor `D` is linearly equivalent to `deg D · L`, where `L` is the line `X₀ = 0` (`isPrincipal_sub_planeDegree`), that `L` is ample relative to `ℙ² → Spec k`, and that `ℙ²` is projective (`isProjective_projectivePlane`). The new file `MinimalModel/ForMathlib/MvPolynomialHomogeneous.lean` has general facts on homogeneous components and the total degree of multivariate polynomials, which can go upstream.
- Places of the curves of the projective plane `ℙ²`. The new file `MinimalModel/Fidelity/ProjectivePlanePlaces.lean` shows that each place of a curve of a universally closed variety has a centre on the curve (`Place.exists_isPlaceCentre`), so each place of a curve of `ℙ²` has a centre (`Place.exists_isPlaceCentre_projectivePlane`). It shows that the residue field at a curve of `ℙ²` is essentially of finite type over `k` and has transcendence degree at most one (`essFiniteType_and_trdeg_residueField`). Over a field of characteristic zero, a nonzero function on a curve of `ℙ²` has finitely many zeros and finitely many poles (`Place.finite_lt_one_projectivePlane`, `Place.finite_one_lt_projectivePlane`). The new file `MinimalModel/ForMathlib/ValuativeCentre.lean` gives the centre of a valuation from the valuative criterion. The new file `MinimalModel/ForMathlib/FinitePoles.lean` shows that a field of transcendence degree at most one has finitely many places where a given element has a zero. Its proof uses the integral closure of `k[t]`, which is a Dedekind domain. These general facts can go upstream.

## v0.0.17 - 2026-11-30

### Added

- The fidelity checks F1 to F3 of spec 06.3 for the statements S04, S10, S11, S12, S20, S22 and S33 of milestone S0. The new file `MinimalModel/Fidelity/Axioms.lean` makes the build fail when one of these statements is not a `Prop` definition, when it uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`, or when a statement file declares an `axiom` or an `opaque`. The new file `MinimalModel/Fidelity/Milestone0.lean` shows that each lc model with no curves has a minimal model (S33), that each model with no curves satisfies the conclusions of S04, S20 and S22, and that S20 and S22 with "some program is finite" in place of "each program is finite" hold in each dimension.
- The statement S60 `AlgIntFoliationMMP` (Liu-Meng-Xie, Theorem 1.4) in `MinimalModel/Statements/OtherSettings.lean` (family H), with its vocabulary in the new file `MinimalModel/Statements/Foliations.lean`: algebraically integrable foliations, given by the field of their rational first integrals, the canonical divisor of a foliation, foliated triples, their discrepancies and lc singularities, and the steps of the program for foliated triples, with scaling and Mori fibre spaces. The new file `MinimalModel/Fidelity/Foliations.lean` has the checks F2 and F3 for S60, and `MinimalModel/Fidelity/Axioms.lean` now also checks S60 and the new file.

## v0.0.16 - 2026-11-29

### Added

- The statement S47 `BSemiampleness` (Bakker-Filipazzi-Mauri-Tsimerman, Theorem 1.5, and Hu-Liu-Shen, Corollary 5.10) in `MinimalModel/Statements/Abundance.lean`, with its vocabulary in the new file `MinimalModel/Statements/LcTrivial.lean` (lc-trivial fibrations, the boundary divisor, Shokurov's moduli divisor and b-semiampleness) and the fidelity checks `MinimalModel/Fidelity/LcTrivial.lean`.
- The statement S58 `CharP3foldLcMMP` (Hashizume-Nakamura-Tanaka, Theorem 1.1, and Hacon-Witaszek for p = 5) in the new file `MinimalModel/Statements/OtherSettings.lean` (family H), with the fidelity checks `MinimalModel/Fidelity/OtherSettings.lean`. The check of the instances in `MinimalModel/Fidelity/Instances.lean` now also reads `OtherSettings.lean`, and it asks S58 for `[PerfectField k]` and `[CharP k p]`.

### Changed

- The intersection numbers of `Basic.lean` count each place of a curve with its degree over `k` (`Place.degree`). Over an algebraically closed field each degree is one, so the statements of families A to G do not change.

### Fixed

- The statements of families A to G were stated over every field. The family files put `[IsAlgClosed k] [CharZero k]` on a `variable` line, but Lean adds an instance argument of a `variable` line to a definition only when the definition uses it, and no statement uses these instances. So the types of 59 statements had `[Field k]` only. This includes S01 `KleimanCriterion`, which did not assume that `k` is algebraically closed. Each statement of `Foundations.lean`, `LowDim.lean`, `Termination.lean`, `Models.lean`, `Abundance.lean`, `Boundedness.lean` and `Effective.lean` now has the instances in its own signature, as spec 06.2.3 says. S01 has `[IsAlgClosed k]` only, because it holds in each characteristic. The new file `MinimalModel/Fidelity/Instances.lean` makes the build fail when a statement of these files does not have the instances.

## v0.0.15 - 2026-11-29

### Added

- Toric flips, part 14: toric steps have a projective base, and the toric minimal model program S39 is proved (`MinimalModel.toricMMP`).

## v0.0.5 - 2026-11-29

### Added

- Toric flips, part 13: the second conjunct of ToricMMP fails for abstract steps (a counterexample through a non-projective twisted fan, documented), the degree obstruction lemmas, and toricMMP_of_isAmple (#47).
- Toric flips, part 11: termination of the toric program for every sequence of abstract toric steps, conjunct 1 of ToricMMP (#45).
- Toric flips, part 12: the divisorial step, the Mori fibre space case, preservation of completeness, simpliciality and rationality along steps, and the trichotomy at a last model with an ample divisor (#46).
- Toric flips, part 10: relative Picard number one and -D ample over the contraction fan, and the existence of toric flips, Fan.IsExtremalRay.flipExists (#44).
- Toric flips, part 9: the strict transform of a divisor negative on the wall is ample over the contraction fan, and the flipped fan is a toric step on the side of F⁺ (#43).
- Toric flips, part 8: the flipped fan F⁺ (Fan.IsExtremalRay.flippedFan), a complete simplicial fan with the same support and rays as F that refines the contraction.
- Toric flips, part 7: the contraction of an extremal ray (Fan.contractionFan), a complete quasi-fan refined by F, birational when J₋ is nonempty and small with the same rays when J₋ has at least two indices.
- Toric flips, part 6: the star of an extremal ray is the join of the circuit cones with the link (Fan.IsExtremalRay.star_iff), with Reid's support function and the exchange lemma.
- Toric flips, part 5 (MinimalModel/Toric/ConeClosed.lean, FlipSupport.lean): conic Carathéodory, finitely generated cones are closed, Farkas' lemma, faces of finitely generated cones are exposed; the cone of curves of a simplicial fan is finitely generated and closed, and each extremal ray has a nef divisor that supports it.
- CI checks that formalization.yaml parses.
- Toric flips, part 4 (MinimalModel/Toric/FlipStar.lean): in a complete fan each facet of a maximal cone is a wall with a neighbour across it, and the neighbour across a wall of an extremal ray is the wall joined with a ray of J+.
- Toric flips, part 3 (MinimalModel/Toric/FlipRay.lean): the curve class of a wall, the cone of curves and its extremal rays; two walls on one extremal ray are proportional, with the same sets J+ and J-, and the cone of J- lies in each of their walls.
- Toric flips, part 2 (MinimalModel/Toric/FlipFan.lean): the circuit of a wall of a simplicial fan, unique up to scale, with both cones of the wall in the circuit fan; the join of a circuit with a simplex, and the same support for the joined fan and its flip.
- Toric flips, part 1 (MinimalModel/Toric/Flip.lean): circuits and their two triangulations; the circuit fan is a simplicial fan, and it and the flipped fan have the same support.
- The segmented full build of the bridge (bridge-full.yml, scripts/bridge-full.sh, bridge/full.txt, bridge/heavy.txt), and the map of S10 to S19 to the theorems of AxiomMath/MMP and the vocabulary gaps of each, in bridge/README.md.
- `MinimalModel/Statements/Shokurov.lean` pins the statement of `MinimalModel.shokurovLemma`, and the comparator checks the proof against the pinned statement.
- `MinimalModel/Reductions/Shokurov.lean`: the abstract Shokurov lemma `MinimalModel.shokurovLemma` (O-R4-1), proved from Mathlib alone. Over an axiomatic sequence of steps, a lower semicontinuous invariant on compact loci with values in an ACC set, whose minimum strictly improves at each step, makes the sequence finite. With the forms `not_exists_chain_of_acc` and `shokurovLemma_pi` (Dickson's lemma).
- The statement S36 `Sarkisov` (Hacon-McKernan, Theorem 1.3), with the vocabulary of `MinimalModel/Statements/Sarkisov.lean`: Mori fibre spaces, flops, the Sarkisov links of types I to IV, Sarkisov chains and runs of the program, and the fidelity checks `MinimalModel/Fidelity/Sarkisov.lean`.
- The statement S27 `GeneralizedLcFlips` (Hu-Liu), with the vocabulary of generalized pairs in `MinimalModel/Statements/GeneralizedPairs.lean`: birational models, the pullback of ℝ-Cartier divisors, nef parts as b-divisors, generalized pairs, their log discrepancies and generalized lc, and the fidelity checks `MinimalModel/Fidelity/GeneralizedPairs.lean`.
- The bridge package `MinimalModelBridge` builds in CI (`.github/workflows/bridge.yml`). It compares varieties, normal schemes, prime divisors and divisors with ℤ, ℚ and ℝ coefficients with those of AxiomMath/MMP, and restates the AxiomMath Kawamata-Viehweg theorem as `KawamataViehwegSNC` (O-R2-3, the statement).
- The statement S03 `KollarTorsionFree`: Kollár's injectivity theorem and torsion-freeness (with M = 0), with multiplication by a rational function on sections and cohomology in `Cohomology.lean` and the fidelity checks `MinimalModel/Fidelity/Cohomology.lean`.
- The statements S37 `FanoTypeMDS` (BCHM Corollary 1.3.1, over a point), S53 `BAB` (Birkar, Theorem 1.1) and S55 `ConeConj` (Totaro, Conjecture 1.1, over a point), with `MinimalModel/Statements/Cones.lean` and the fidelity checks `MinimalModel/Fidelity/Cones.lean`.
- The workflow `eval` elaborates the Lean texts of the eval sets of tamnd/mmp (spec 10.9): each known answer of `eval/tasks`, each faithful and planted statement of `eval/statements` and each definition of `eval/audit`, with `scripts/eval.py elab` of tamnd/mmp. It runs on demand and on a change to the workflow.
- `MinimalModel/Fidelity/ToricCone.lean`: the checks F2 and F3 for the pinned statement `ToricConeTheorem`. The cones `c12` and `c20` of `ℙ²` are a wall pair. By the statement, `-K` has degree `0` or more on their wall, and `K` is not nef. The variants with degree `0` or less, and with degree more than `0`, are false.
- `MinimalModel/Fidelity/Surfaces.lean`: F3 for S10, S11, S12 and S33, and F2 for S33 in dimension 0. Without the condition `(K + Δ) · y ≥ 0`, the conclusion of the cone theorem holds with no rays. Without the condition that `E` maps to the point, Castelnuovo's theorem holds with the identity. Without the condition on the output, or without the map, the program for surfaces is trivial. Without the nef condition, each lc pair is a minimal model of itself. The point satisfies the hypotheses of S33 with `n = 0` and is its own minimal model.

## v0.0.4 - 2026-11-26

### Added

- The statements S01 (Kleiman's criterion), S02 (Kawamata-Viehweg vanishing), S06 (the contraction theorem), S09 (the length of extremal rays), S52 (the Han-Liu conjecture on enc pairs in dimension 4) and S57 (the failure of effective non-vanishing in dimension 4). The new files `Curves.lean`, `Cohomology.lean` and `Enc.lean` give their vocabulary: extremal faces, rational curves, relative positivity, the higher direct images of `𝒪_X(D)` and the enc pairs. `MinimalModel/Fidelity/PointStatements.lean` gives the checks F2 and F3 on the point and the affine line.
- `MinimalModel/Statements/BasicRelative.lean`, `MinimalModel/Toric/Program.lean` and `MinimalModel/Statements/ToricMMP.lean`, with additions to `LowDim.lean`, `Termination.lean`, `Models.lean`, `Abundance.lean` and `Boundedness.lean`: the statements S14 `SurfaceAbundance`, S17 `ThreefoldAbundance`, S29 `HanLiuReduction`, S31 `BCHM`, S39 `ToricMMP`, S43 `AbundanceNuZero`, S45 `GeneralizedAbundance`, S46 `IitakaConj` and S54 `IndexConj`. The new vocabulary is numerical equivalence, the Kodaira dimension, the relative notions and models of BCHM, and the toric program on fans. `MinimalModel/Fidelity/Relative.lean` checks that the relative notions over `Spec k` are the absolute ones.
- The workflow `trust` has a last job, `record`, that writes `replay.json` from the results of leanchecker, lean4lean, nanoda and the comparator, and uploads it as the artifact `replay-record`. mmp reads it for the rows Q3 and Q4 of the trust report.
- `MinimalModel/Statements/Toric.lean`: the pinned statement `ToricConeTheorem` of the toric cone theorem in combinatorial form, and the theorem `toricConeTheorem` that proves it from `Fan.coneTheorem`. `comparator.json` and `Comparator/Challenge.lean` list it, so the job `comparator` of the workflow `trust` checks it (row Q4).
- `MinimalModel/Statements/LinearSystems.lean` and the statement S34 `FinitenessOfModels` (BCHM Theorem E) in `Models.lean`. The new vocabulary is `H⁰(X, 𝒪_X(D))` as a submodule (`RRSpace`), the members of a linear system, very general points of a module, very ample divisors over a base, the rational affine spaces of divisors and the set `L_A(V)` of BCHM Definition 1.1.4. `BasicRelative.lean` adds the weak log canonical models over a base. `MinimalModel/Fidelity/LinearSystems.lean` checks that `0` and `1` are sections, that the members of a linear system are effective, and that the whole space is very general.

### Fixed

- The sources of S43 and S45, checked against the arXiv copies. S43 cites Gongyo, arXiv:1101.1394, Theorem 6.1 and Lemma 6.2 (Theorem 1.2 there is about minimal models), and Nakayama, Corollary V.4.9. S45 `GeneralizedAbundance` now takes the boundary with rational coefficients, `L` a nef Cartier divisor and the semiample divisor `M` a `ℚ`-divisor, as Lazić and Peternell do. The arXiv copy does not number the conjecture, so the docstring names it and no longer says Conjecture 1.1.

## v0.0.3 - 2026-11-26

### Added

- `MinimalModel/Fidelity/Centre.lean` and `MinimalModel/Fidelity/AffineLinePairs.lean`: a valuation has at most one centre on a variety, and the log discrepancy of a prime divisor is `1 - Δ Q` for every pair, so plt, canonical and terminal give klt and plt gives lc with no hypothesis. On a curve each centre of a divisorial valuation is a prime divisor, so `(𝔸¹, 0)` is klt, lc, plt, dlt, terminal and canonical, `(𝔸¹, c[0])` is klt for `c < 1` and `(𝔸¹, c[0])` is lc for `c ≤ 1`.
- `MinimalModel/Statements/Classes.lean`: the class `IsPlt` of purely log terminal pairs (KM98 Definition 2.34) and the implications among the classes of pairs. Klt gives plt and dlt, dlt gives lc, and terminal and canonical give plt when the coefficients are at most one. The implications to klt and lc, and plt to dlt, take the missing facts as hypotheses. The checks show that `(Spec k, 0)` is plt and that `(𝔸¹, 2[0])` is not plt, not klt and not dlt.
- `MinimalModel/Toric/Cone.lean`: the data of a wall, the degree of a divisor on a wall (CLS11 Proposition 6.4.4), and the fact that the degree is nonnegative exactly when the wall inequality holds. On `ℙ²` each prime divisor has degree 1 on each wall, and `-K` is nef.
- `MinimalModel/Toric/ConeTheorem.lean`: the toric cone theorem in combinatorial form, `Fan.coneTheorem`. On a complete simplicial fan, an R-Cartier divisor is nef exactly when its degree on each wall curve is nonnegative. The main step is that a support function on a complete fan is convex exactly when it satisfies the wall inequality at each wall.

## v0.0.2 - 2026-11-26

### Fixed

- The docstring of `MinimalModel.MinimalModelConj` (S33) says that the statement is known for `n ≤ 4` and open for `n ≥ 5`, as spec 01.1 says. The docstrings of `MinimalModel/Fidelity/PointPairs.lean` no longer call the point an F2 instance of S22, because S22 is about dimension 4.

### Added

- `MinimalModel/Fidelity/AffineLine.lean`: the affine line as a normal variety, the Cartier divisor `[0]`, and the canonical divisor `div(dX) = 0`. The checks F3 show that `(𝔸¹, 2[0])` is not lc and that `(𝔸¹, [0])` is not klt.
- The toric files of route R3, steps 3 and 4. `MinimalModel/Toric/Fan.lean` has the primitive lattice points. `MinimalModel/Toric/Divisor.lean` has the primitive generator of a ray with its uniqueness, the Cartier and Q-Cartier conditions on the fan and the support functions. `MinimalModel/Toric/Examples.lean` has the fan of `ℙ²`, which is complete and simplicial, with a Cartier canonical divisor and the wall relation.
- The toric files of route R3, the rays and the wall. Each cone of a fan is spanned by the generators of its rays, an R-Cartier divisor has a unique support function (CLS11 Theorem 4.2.12), and `MinimalModel/Toric/Wall.lean` has the wall relation for adjacent smooth cones with unique integer coefficients.

## v0.0.1 - 2026-11-26

### Added

- `MinimalModel/Statements/Basic.lean`: the vocabulary of the program on Mathlib, with no `sorry`.
- The S0 statements S04, S10, S11, S12, S20, S22, S28, S30, S32, S33, S40, S41, S49 and S50.
- The S1 statements S05, S07, S08, S13, S15, S16, S18, S19, S21, S23, S24, S25, S26, S35, S42, S44, S48, S51 and S56, with the new files `Boundedness.lean` and `Effective.lean` and the new vocabulary for thresholds, scaling, the reduced boundary and complete programs.
- `MinimalModel/Fidelity/Basic.lean`: the first checks F3.
- `MinimalModel/Fidelity/Point.lean`: the first check F2. The point `Spec k` is a pair model, so the type `PairModel k` is not empty.
- `MinimalModel/Fidelity/PointPairs.lean`: more of check F2. The pair `(Spec k, 0)` is klt, lc, terminal, canonical and dlt, and the conclusions of S04, S20 and S22 hold for it.
- `MinimalModel/Toric/Fan.lean`: rational polyhedral cones and fans on `PointedCone`.
- The fan API of route R3, steps 1 and 2. `MinimalModel/Toric/Fan.lean` now has the faces of cones, the trivial fan, the fan of one cone and the fan of `𝔸ⁿ`. `MinimalModel/Toric/Divisor.lean` has the rays, the torus-invariant divisors and the toric canonical divisor `K = -Σ D_ρ`. `MinimalModel/Toric/Examples.lean` has the fan of `ℙ¹`, which is complete and simplicial.
- The workflows `build`, `check`, `trust` and `scorecard`.
