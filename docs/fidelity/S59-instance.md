# Check F2 for S59: the plan for a compact Kähler threefold

S59 `KahlerThreefoldMMP` (`MinimalModel/Statements/KahlerMMP.lean`) asks for a reduced complex space `X` that is compact Kähler (`IsCompactKahler`), of dimension three at each point (`dimAt x = 3`), `ℚ`-factorial (`IsQFactorial`), with terminal singularities (`IsTerminal`), and whose canonical class is pseudoeffective (`IsCanonicalPseudoeffective`). The check F2 in `MinimalModel/Fidelity/KahlerMMP.lean` has no space that meets all of these hypotheses. The point meets all of them but the dimension. This file says what an instance needs and what the library does not have yet. No Lean code comes with it.

## The candidate

Take the complex torus `T = ℂ³ / Λ` with `Λ = ℤ[i]³`. As a complex manifold it is the product `E × E × E` of three copies of the elliptic curve `E = ℂ / ℤ[i]`. The vocabulary has no products of reduced complex spaces, so the quotient is the cheaper of the two descriptions. Mathematically `T` meets every hypothesis.

- It is compact, and the flat form `i ∂∂̄ ‖z‖²` is invariant under translations, so it is Kähler.
- It is smooth of dimension three, so it is normal with terminal singularities, and each Weil divisor is Cartier, so it is `ℚ`-factorial.
- The form `dz₁ ∧ dz₂ ∧ dz₃` is invariant under translations, so `K_T` is trivial, hence nef and pseudoeffective.

The program with no step (`IsKahlerMMPProgram.refl`) then gives the conclusion, as in `kahlerThreefoldMMP_of_isCanonicalNef`.

## What the library has

- **Topology.** Mathlib has the compactness of `AddCircle` and the covering map `ℝ → AddCircle`. For a quotient by a properly discontinuous action, it has the `T2` property and the local homeomorphism (`isLocalHomeomorph_of_properlyDiscontinuousSMul` in `Mathlib/Topology/Covering/Quotient.lean`).
- **Local rings.** The stalk at `x` of a local model is a quotient of `ℂ{z₁, …, zₙ}` (`analyticRestrictionSheafCommRing.ofConvergent_surjective`). The ring `ℂ{z₁, …, zₙ}` is a noetherian UFD (`ConvergentPowerSeries.uniqueFactorizationMonoid`) of Krull dimension `n` (`ConvergentPowerSeries.ringKrullDim_eq_card`).
- **Open sets of `ℂⁿ`.** Such an open set is Kähler (`ComplexLocalModel.isKahler`). It has the trivial canonical frame (`ComplexLocalModel.canonicalPowerFrame`) and positive discrepancies for every resolution (`ComplexLocalModel.hasPositiveDiscrepancy`), and its canonical class is nef (`ofOpen_isCanonicalNef`).
- **Dimension one only.** For dimension and normality, only the complex line is done (`complexLineComplexSpace_dimAt`, `complexLineComplexSpace_isNormal`, `complexLineComplexSpace_isTerminal`), through its discrete valuation rings.
- **Germs.** `MinimalModel/Kahler/ComplexSpaceComponents.lean` has the components of analytic germs, with their dimension as the maximum over the minimal primes. `MinimalModel/ForMathlib/GermDimension.lean` has the Krull dimension of an irreducible germ as its manifold dimension at a dense set of points.

## What is missing

The steps are in the order in which they should be built. The line counts are rough estimates.

| Step | Content | Lines |
| --- | --- | --- |
| P1 | For an open set `V` of `ℂⁿ`, the map `ofConvergent` is injective, so the stalk of `ofOpen V` is `ℂ{z₁, …, zₙ}`. Hence `dimAt x = n`, each stalk is a UFD, `ofOpen V` is normal, and it has terminal singularities (with `canonicalPowerFrame` and `hasPositiveDiscrepancy`). The same holds at each regular point of any reduced complex space, through the local isomorphisms. | 300 to 500 |
| P2 | The topological space `T = ℂ³ / Λ`, a quotient by a properly discontinuous action: it is compact and `T2`, and the projection `π` is a local homeomorphism. | 150 to 250 |
| P3 | `T` as a `ReducedComplexSpace`. Its structure sheaf is the sheaf of functions `f` on open sets `W` such that `f ∘ π` is holomorphic on `π⁻¹ W`, and it is a sheaf of local rings. It needs the structure map to `Spec ℂ`, and isomorphisms over `ℂ` from small open sets of `T` to `ofOpen B` for small balls `B`. The library builds no reduced complex space other than a single local model, so this is the first gluing. A general route builds a reduced complex space from a complex manifold, a `ChartedSpace (Fin n → ℂ) M` with holomorphic changes of charts, and gives `T` an atlas of local inverses of `π`. The route would also serve `ℙⁿ`. | 1000 to 2000 |
| P4 | `IsCompactKahler`. Compactness comes from P2. For the Kähler form, take the potential `‖z - a‖²` in the chart at `a`. The difference of two potentials is `2 Re ⟨z, λ⟩` plus a constant for a lattice vector `λ`, so it is pluriharmonic. | 200 to 400 |
| P5 | `dimAt x = 3` and `IsNormal`, from P1 through the charts of P3. | about 100 |
| P6 | `IsTerminal`. The canonical frame has `L` and `K` trivial, the charts of P3 and the units `h = 1`, since the changes of charts are translations with Jacobian determinant `1`. Positive discrepancy: the proof of `ComplexLocalModel.hasPositiveDiscrepancy` only uses the chart of the target at `f y`, so it carries over chart by chart. | 300 to 500 |
| P7 | `IsQFactorial` (see below). | 2500 to 5000 |
| P8 | `IsCanonicalPseudoeffective` from the frame of P6 (`LineBundle.trivial_isPseudoeffective`), the conclusion with `IsKahlerMMPProgram.refl` and `LineBundle.trivial_isNef`, and the F2 lemma for S59 in `MinimalModel/Fidelity/KahlerMMP.lean`. | about 100 |

The total is about 4500 to 9000 lines. Compactness costs P2 and P3, about 1200 to 2300 lines.

### P7, the hard part

P7 is the expensive part, and it does not depend on compactness. It is the same for `ℂ³`, and the library has no space at all that is shown to be `ℚ`-factorial. `ℚ`-Gorenstein follows from the frame of P6 (`IsTerminal.isQGorenstein`). The rest is the theorem that each Weil divisor of a complex manifold is Cartier. On a compact space a Weil divisor is a finite sum of prime divisors, by local finiteness, so it is enough to treat one prime divisor `Z`. This needs four facts.

1. **Purity.** At each point `x` of `Z`, each minimal prime of the ideal of `Z` in `𝓞_x` has height one. `IsPrimeDivisor` only says that the dimension of `Z` at each point is `n - 1`, which is the maximum over the components of the germ. A component of smaller dimension has to be excluded at nearby points where only that component passes, with the dense graph part of `GermDimension.lean`. Then a prime `p` with `dim 𝓞_x / p = n - 1` contains an irreducible `g` with `dim 𝓞_x / (g) = n - 1` (Mathlib's `ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors`), so `p = (g)`.
2. **A local equation.** In the UFD `𝓞_x`, the ideal of `Z` is then generated by a squarefree `f`.
3. **The local equation at nearby points.** The same `f` generates the ideal of `Z` at each point `y` near `x`: reducedness of a hypersurface is an open condition. This is the case of Cartan's coherence theorem for hypersurfaces, by Weierstrass preparation and the discriminant. The library does not have it, and neither does Mathlib.
4. **Gluing.** The local equations glue to a section of `𝓜*/𝓞*`, a `CartierDivisor`. Its local Weil divisor (`CartierDivisor.localWeil`) at `y` is `1` along the height one primes dividing `f_y` and `0` along the others. This is `WeilDivisor.germCoeff` of `WeilDivisor.ofPrime Z`, so `CartierDivisor.IsWeilDivisorOf` holds.

P7 would also give the first positive instance of `IsQFactorial`, which is a gap of the check F2 for the predicate itself.

No shortcut skips P7, since `IsQFactorial` is a hypothesis of S59. A generic torus of dimension at least two has no hypersurfaces, so its `ℚ`-factoriality would hold for that reason alone. But proving that it has no hypersurfaces is harder than P7, and `E × E × E` has many divisors.

## Recommendation

Build P1 first. It is cheap, it gives the first spaces of dimension above one with a known `dimAt`, normality and terminal singularities (`ℂ³` among them), and P5 and P7 need it. Then build P2 to P6 and P8, the compact space without `ℚ`-factoriality, and leave P7 as a milestone of its own. Until P7 is done, the F2 docstring of `MinimalModel/Fidelity/KahlerMMP.lean` should say that the hypotheses of S59 have no instance in dimension three.

## Status

All the steps P1 to P8 are done. The torus `ℂ³ / ℤ[i]³` meets all the hypotheses of S59 (`complexTorus_kahlerThreefoldMMP_hypotheses` in `MinimalModel/Fidelity/KahlerMMP.lean`), and the program with no step gives the conclusion (`complexTorus_kahlerThreefoldMMP`). Step P7 is in the files `MinimalModel/ForMathlib/HeightOnePrincipal.lean`, `MinimalModel/ForMathlib/GermGraph.lean`, `MinimalModel/Kahler/ComplexGraphDimension.lean`, `MinimalModel/Kahler/ComplexPurity.lean`, `MinimalModel/ForMathlib/SquarefreeWeierstrass.lean`, `MinimalModel/ForMathlib/SquarefreeNearby.lean`, `MinimalModel/Kahler/ComplexLocalEquation.lean`, `MinimalModel/Kahler/ComplexPrimeCartier.lean` and `MinimalModel/Fidelity/ComplexTorusQFactorial.lean`.
