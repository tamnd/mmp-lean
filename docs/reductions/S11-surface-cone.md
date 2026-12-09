# S11 proved-mod: the plan for the cone theorem on surfaces

S11 `SurfaceConeTheorem` (`MinimalModel/Statements/LowDim.lean`) says: for each smooth projective surface `X` over an algebraically closed field of characteristic zero, with the boundary 0, the conclusion `ConeDecomposition` of S04 holds. There is a countable family of curves `C i` with `K · C i < 0`, each one spans an extremal ray of `NE(X)`, each class of `NE(X)` is a class of `NE(X)_{K ≥ 0}` plus a finite nonnegative sum of the classes `[C i]`, and for each ample `H` and each `ε > 0` only finitely many of the rays meet `K + ε H` negatively. This file is the plan for proving S11 modulo named hypotheses, the status `proved-mod` of spec 08.3. The plan uses five of the six hypotheses H1 to H6 of S5 and adds no new one.

## The source

KM98 Theorem 1.24 in dimension 2, with the elementary proof of KM98 Section 1.3 and the structure of the proof of KM98 Theorem 3.15. Hartshorne V.1.9 is the Hodge index theorem. The proof has four parts.

- **Numerical classes.** `N₁(X)` is finite dimensional (the field `finiteDim` of `IntersectionData`). The intersection form of divisors descends to a symmetric form on `N₁(X)`, and the class of a curve `C` is the class of the divisor `C`. The Hodge index theorem makes the form hyperbolic: it is negative definite on the orthogonal complement of an ample class.
- **Curves of negative square.** If `C² < 0`, then each class `z` of `NE(X)` is `a [C] + z'` with `a ≥ 0` and `z' · C ≥ 0`, so `C` spans an extremal ray. If `z² < 0` for a class `z` of `NE(X)`, then `z · C < 0` for some curve `C`, since nef classes have a nonnegative square. If moreover `K · C < 0`, then adjunction gives `C² = K · C = -1`.
- **Local finiteness.** A curve `C` with `K · C < 0` has `C² + K · C ≥ -2`, so `C² ≥ -1`. With `H · C` bounded, the Hodge index theorem bounds the class of `C`. The classes of curves lie in a lattice, so only finitely many of them are `K`-negative with bounded degree. A `K`-negative extremal ray spanned by a curve with `C² > 0` lies in the interior of `NE(X)`, so the Picard number is one.
- **The decomposition.** For `ε > 0`, let `V_ε` be `NE(X)_{K + ε H ≥ 0}` plus the finitely many `K`-negative extremal rays spanned by curves with `(K + ε H) · C < 0`. It is closed. If `V_ε ≠ NE(X)`, a rational divisor `M` is positive on `V_ε \ 0` and negative somewhere on `NE(X)`. Let `t₀` be the least `t` with `M + t H` nef. For a rational `c > t₀`, let `r_c` be the nef threshold of the ample divisor `M + c H` with respect to `K`, and `L_c = M + c H + r_c K`. The rationality theorem makes `r_c` rational, so a multiple of `L_c` is an integral divisor. The face `L_c^⊥ ∩ NE(X)` is nonzero by Kleiman's criterion and `K`-negative, and it contains a `K`-negative extremal ray spanned by a curve `C_c` (the face lemma below). Then `C_c` lies in `V_ε`, so `M · C_c > 0`, and `L_c · C_c = 0` gives `-K · C_c / H · C_c > c / r_c`. But `r_c ≤ (c - t₀) / κ` for a constant `κ > 0`, so the ratio is unbounded as `c → t₀`. This contradicts the compactness of `NE(X) ∩ (H = 1)`. So `NE(X) = V_ε` for each `ε`. Then each `K`-negative extremal ray is one of the rays of the family, and the Minkowski-Carathéodory theorem for the closed cone `NE(X)`, which contains no line, writes each class as a finite sum of classes on extremal rays.

The face lemma: let `L` be a nef integral divisor whose face `F = L^⊥ ∩ NE(X)` is nonzero and `K`-negative. Then `F` has an extremal ray `R` by the Krein-Milman theorem, and `R` is extremal in `NE(X)`. If the generator `e` of `R` has `e² < 0`, the second part gives a curve on `R`. Otherwise `L² = 0` and `e` is a multiple of `L` by the Hodge index theorem. Riemann-Roch gives a section of `m L` for a large `m`, since `K · L < 0`, and the extremality of `R` puts each component of the section on `R`.

## The named hypotheses

The plan uses H1, H2, H3, H5 and H6 of `MinimalModel/Statements/Hypotheses.lean`, `MinimalModel/Statements/Foundations.lean` and `MinimalModel/Statements/IntersectionNumbers.lean`. It does not use H4 `FreeContraction`, and it adds no hypothesis.

| Name | Use |
| --- | --- |
| H1 `RegularSurfacePoints` | Each divisor on a smooth surface is Cartier, so the intersection form is bilinear and the curve classes take integer values on integral divisors. |
| H2 `SurfaceRiemannRoch` | Sections of multiples of divisors of positive square or of positive `-K`-degree. They give the Hodge index theorem, the positive cone inside `NE(X)`, the rationality theorem and the face lemma. |
| H3 `SurfaceIntersectionForm` | The symmetry of the intersection form, and the bound `C² + K · C ≥ -2`, which gives `C² ≥ -1` for each `K`-negative curve. |
| H5 `KleimanCriterion` | A divisor is ample if and only if it is positive on `NE(X) \ 0`. It makes `NE(X) ∩ (H = 1)` compact, it gives the ample divisors `M + c H`, and it makes the faces of nef divisors that are not ample nonzero. |
| H6 `IntersectionNumberBasics` | Ample divisors meet curves positively, and distinct curves meet nonnegatively. |

## The gap in the rationality theorem, and how the plan closes it

Lane E's rationality lemma `MinimalModel.Surface.nefThreshold_eq_div` (`MinimalModel/Surface/Rationality.lean`) takes an integral divisor `H` with `IsRelAmple H`. The divisor `M + c H` of the decomposition is ample in the sense of Kleiman (H5), which gives `IsAmple`: a positive real combination of divisors with `IsRelAmple`, up to `ℝ`-linear equivalence. No hypothesis turns this into `IsRelAmple` for the integral divisor. The plan does not need it. The proof of the rationality lemma uses `IsRelAmple H` only through numerical facts: `H · C > 0` for each curve, `H² > 0`, the Hodge index theorem for `H`, and the vanishing of `h⁰(K - D)` when `H · (K - D) < 0`. Step R5 proves the rationality lemma again, in a new file, for an integral divisor `A` that is positive on each curve. It keeps an auxiliary divisor `H` with `IsRelAmple H`, which `IsProjective X` provides, for the vanishing of `h⁰`. Then `A² > 0` comes from `A ≡ Σ r_i A_i`, and the Hodge index theorem for `A` comes from the hyperbolic form of step R2. So the gap needs more proof, but no new fact.

## The proof

The new files are under `MinimalModel/Surface/Cone/`. They import lane E's files and do not edit them.

| Step | Content | Lines |
| --- | --- | --- |
| R1 | Numerical classes. The map `ψ : Divisor ℝ X → N₁(X)`, `E ↦ (D ↦ D · E)`, is onto `N₁(X)` and sends a curve to its class. The form `Q(ψ E, ψ E') = E · E'` is well defined and symmetric. Finitely many integral divisors separate `N₁(X)`, and on them the curve classes take integer values, so the classes of curves inject into `ℤⁿ` and form a countable set. | about 250 |
| R2 | The real Hodge index theorem. `MinimalModel.Surface.hodgeIndexTheorem` (T3-02) and density give that `Q` is negative definite on the orthogonal complement of an ample class. Consequences: `Q(x, x) Q(h, h) ≤ Q(x, h)²`, a class `x` with `Q(x, x) > 0` has a negative definite orthogonal complement, two orthogonal isotropic classes are proportional, and the classes with bounded `H`-degree and square bounded below form a bounded set. | about 250 |
| R3 | The cone. `NE(X)` lies in `N₁(X)` and is closed and pointed. Kleiman's criterion makes `NE(X) ∩ (H = 1)` compact. Riemann-Roch puts the positive cone inside `NE(X)`. Nef classes have a nonnegative square. The decomposition lemma and the extremality of curves of negative square, and the limit lemma for classes of negative square. | about 400 |
| R4 | Local finiteness. A `K`-negative curve has `C² ≥ -1`, and `C² = K · C = -1` when `C² < 0`. The classes of `K`-negative curves of bounded `H`-degree form a finite set. A `K`-negative extremal ray spanned by a curve of positive square makes `N₁(X)` one dimensional. | about 200 |
| R5 | The rationality theorem for an integral divisor `A` that is positive on each curve, with an auxiliary `IsRelAmple H`: the nef threshold of `A` with respect to `K` is a fraction. A new proof along the lines of `nefThreshold_eq_div`, `inter_self_nefThreshold_nonneg` and `exists_dot_eq_zero_of_inter_self_pos`. | about 600 |
| R6 | The face lemma above. | about 250 |
| R7 | The separation: `NE(X) = V_ε` for each `ε > 0`, with R5 and R6. | about 300 |
| R8 | The Minkowski-Carathéodory theorem for a closed convex cone in a finite dimensional real space that some linear form makes positive away from 0: each point is a finite sum of points on extremal rays. Mathlib has the Krein-Milman theorem (`closure_convexHull_extremePoints`) but not this. The proof is an induction on the dimension through supporting hyperplanes. | about 350 |
| R9 | `Surface.surfaceConeTheorem`. The index type is the set of classes of `K`-negative curves that span extremal rays, countable by R1, and `C i` is a curve of the class `i`. The four clauses of `ConeDecomposition` come from R4, R7 and R8. | about 200 |

The total is about 2800 lines over seven or eight pull requests of at most 800 lines. The index files change as usual: `MinimalModel.lean`, `MinimalModel/Fidelity/Axioms.lean` (the imports and the module list), `formalization.yaml` (the new theorems as `proved-mod`, and S11 `MinimalModel.SurfaceConeTheorem` as `proved-mod` at the last step) and `CHANGELOG.md`. The pinned statement does not change, so `manifests/statements.sha256` does not change.

The main theorem has this form.

```lean
theorem Surface.surfaceConeTheorem [IsAlgClosed k] [CharZero k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k) (h5 : KleimanCriterion k)
    (h6 : IntersectionNumberBasics k) : SurfaceConeTheorem k
```

## Faithfulness

- The hypotheses are the pinned H1, H2, H3, H5 and H6 of S5, unchanged. Each one is a published theorem.
- The proof follows KM98 Theorem 3.15 for the decomposition and KM98 Section 1.3 for the curves. It replaces the base point free theorem of KM98 by the face lemma, which is special to surfaces.
- The index type of `ConeDecomposition` is a set of classes, not of curves. A surface can have uncountably many `K`-negative curves on one ray, such as the fibres of a ruled surface, but their classes form a countable set.

## Status

S11 is `known`. After R9 it is `proved-mod` H1, H2, H3, H5 and H6, through `MinimalModel.Surface.surfaceConeTheorem`. No fact outside these hypotheses is needed. The largest parts are R5, which repeats lane E's rationality proof for divisors that are ample in the sense of Kleiman, and R8, which is general convex geometry and could go to Mathlib.
