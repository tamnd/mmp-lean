/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.Cohomology
import MinimalModel.Statements.Hypotheses

/-!
# Tier T3: the theory of surfaces

The statements of the rows T3-06, T3-07, T3-10, T3-11 and T3-12 of spec 07.4:

* `ZariskiDecomposition` (T3-06): the Zariski decomposition of a pseudo-effective divisor on a smooth projective surface (Zariski 1962; Fujita 1979; Bauer 2009).
* `ArtinContraction` (T3-07): Artin's criterion for the contraction of a connected configuration of curves to a rational singularity (Artin 1962 and 1966; Lipman 1969).
* `LcSurfaceProgram` and `AllCharSurfaceAbundance` (T3-10): the minimal model program for lc surfaces over any field and abundance for lc surfaces in each characteristic (Tanaka 2014 and 2018).
* `LogSurfaceAbundance` (T3-11): abundance for log surfaces that are neither `ℚ`-factorial nor lc (Enokizono and Moriyama, arXiv:2609.12478).
* `AlexeevLiuSmallVolumes` and `AlexeevLiuAccumulation` (T3-12): the surfaces of small volume of Alexeev and Liu, and the accumulation points of the volumes of lc surfaces (arXiv:1612.09116 and 1803.09582).

The helper definitions `Surface.IsNegativeDefiniteOn`, `IsZariskiDecomposition` and `surfaceVolumes` are definitions, not claims.

## The choices

* The intersection number of two divisors on a surface is `Surface.inter` of `Hypotheses.lean`. On a smooth projective surface it is the intersection form of Hartshorne V.1.1. On a normal projective surface it is the intersection number of Mumford when the first divisor is `ℝ`-Cartier, as `K + Δ` is.
* Each source theorem of T3-06, T3-07, T3-11 and T3-12 holds over an algebraically closed field of any characteristic, so these statements ask for `k` algebraically closed and not for characteristic zero. The minimal model program of T3-10 holds over any field.

Each definition has a body, and the file uses none of the escape hatches of spec 09.2.
-/

universe u

namespace MinimalModel

open AlgebraicGeometry CategoryTheory

section Helpers

variable {k : Type u} [Field k] {X : NormalVariety k}

/-- The intersection form is negative definite on the divisors supported in the set `S` of prime divisors: `x² < 0` for each nonzero `ℝ`-divisor `x` whose components are in `S`. When `S` is empty this holds, since `0` is the only such divisor. -/
def Surface.IsNegativeDefiniteOn (I : IntersectionData X) (S : Set (PrimeDivisor X)) : Prop :=
  ∀ x : Divisor ℝ X, x ≠ 0 → (∀ E, E ∉ S → x E = 0) → Surface.inter I x x < 0

/-- `D = P + N` is a Zariski decomposition of the `ℝ`-divisor `D` on a surface: `P` is nef, `N ≥ 0`, `P · E = 0` for each component `E` of `N`, and the intersection form is negative definite on the divisors supported in the support of `N`. This is the definition of Bauer (J. Algebraic Geom. 18 (2009), the theorem of the introduction). -/
def IsZariskiDecomposition (I : IntersectionData X) (D P N : Divisor ℝ X) : Prop :=
  D = P + N ∧ IsNef I P ∧ 0 ≤ N ∧
    (∀ E : PrimeDivisor X, N E ≠ 0 → Surface.inter I P (Finsupp.single E 1 : Divisor ℝ X) = 0) ∧
    Surface.IsNegativeDefiniteOn I {E | N E ≠ 0}

end Helpers

variable (k : Type u) [Field k]

/-- T3-06, the Zariski decomposition. Let `D` be a pseudo-effective `ℝ`-divisor on a smooth projective surface `X`. Then there are unique `ℝ`-divisors `P` and `N` with `D = P + N`, such that `P` is nef, `N ≥ 0`, `P · E = 0` for each component `E` of `N`, and the intersection matrix of the components of `N` is negative definite (`IsZariskiDecomposition`).

Zariski (The theorem of Riemann-Roch for high multiples of an effective divisor on an algebraic surface, Ann. of Math. 76 (1962)) proves this for effective divisors, and Fujita (On Zariski problem, Proc. Japan Acad. 55 (1979)) for pseudo-effective `ℚ`-divisors. The statement is the theorem of the introduction of Bauer, A simple proof for the existence of Zariski decompositions on surfaces, J. Algebraic Geom. 18 (2009), for pseudo-effective `ℝ`-divisors on a smooth projective surface over an algebraically closed field.

What the Lean form changes: the negative definiteness of the intersection matrix of the components `E₁, ..., E_r` of `N` is written as `x² < 0` for each nonzero `ℝ`-divisor `x` supported on them, which is the same condition. -/
def ZariskiDecomposition [IsAlgClosed k] : Prop :=
  ∀ A : PairModel k, A.IsSmoothSurface → ∀ D : Divisor ℝ A.X, IsPseudoEffective D →
    ∃! PN : Divisor ℝ A.X × Divisor ℝ A.X, IsZariskiDecomposition A.I D PN.1 PN.2

/-- T3-07, Artin's contractibility criterion for rational singularities. Let `X` be a smooth projective surface and let `E₁, ..., E_r` be curves on `X` whose union `E` is connected. Assume that the intersection matrix `(Eᵢ · Eⱼ)` is negative definite and that `p_a(Z) ≤ 0` for each nonzero effective cycle `Z = Σ nᵢ Eᵢ`. Then there is a projective normal surface `Y` and a proper morphism `f : X → Y` over `k` that maps `E` to a closed point `p`, with `f⁻¹(p) = E`, that is an isomorphism over `Y \ {p}`, and with `R^i f_* 𝒪_X = 0` for each `i > 0`. So `p` is a rational singularity of `Y`.

This is Artin, Some numerical criteria for contractability of curves on algebraic surfaces, Amer. J. Math. 84 (1962), Theorem 2.3, with the criterion of Artin, On isolated rational singularities of surfaces, Amer. J. Math. 88 (1966), Theorem 3. In the form of Lipman, Rational singularities, Publ. Math. IHÉS 36 (1969), Theorem 27.1, with `A = k`: the hypothesis `p_a(Z) ≤ 0` gives `χ(𝒪_C) > 0` for the fundamental cycle `C`, and the theorem gives the rational contraction, with `Y` projective.

What the Lean form changes:
* By Riemann-Roch on `X`, `2 p_a(Z) - 2 = Z² + K · Z`, so `p_a(Z) ≤ 0` is written as `Z² + K · Z ≤ -2`.
* The vanishing of `R^1 f_* 𝒪_X` is written for each `i > 0` (`HigherDirectImagesVanish`). The fibres of `f` have dimension at most one, so `R^i f_* 𝒪_X = 0` for `i ≥ 2` in any case (Hartshorne III.11.2).
* The row T3-07 also names the elliptic singularities. Their contraction exists as an algebraic space and need not be projective (Artin 1962, Section 3), so they are not part of this statement. -/
def ArtinContraction [IsAlgClosed k] : Prop :=
  ∀ A : PairModel k, A.IsSmoothSurface → ∀ S : Finset (PrimeDivisor A.X), S.Nonempty →
    _root_.IsConnected (⋃ E ∈ S, closure ({E.1} : Set A.X.toScheme)) →
    Surface.IsNegativeDefiniteOn A.I (S : Set (PrimeDivisor A.X)) →
    (∀ Z : Divisor ℤ A.X, 0 ≤ Z → Z ≠ 0 → (∀ E, E ∉ S → Z E = 0) →
      Surface.inter A.I Z.toReal Z.toReal + Surface.inter A.I A.P.KΔ Z.toReal ≤ -2) →
    ∃ (Y : NormalVariety k) (f : A.X.toScheme ⟶ Y.toScheme), Y.dim = 2 ∧ IsProjective Y ∧
      f ≫ Y.str = A.X.str ∧ IsProper f ∧
      ∃ (p : Y.toScheme) (hp : IsClosed ({p} : Set Y.toScheme)),
        f.base ⁻¹' {p} = ⋃ E ∈ S, closure ({E.1} : Set A.X.toScheme) ∧
        IsIso (f ∣_ ⟨{p}ᶜ, hp.isOpen_compl⟩) ∧ HigherDirectImagesVanish (0 : Divisor ℤ A.X) f

/-- T3-10, the minimal model program for lc surfaces over any field. Let `k` be a field and let `(X, Δ)` be a projective lc pair of dimension 2 over `k`, with a boundary `Δ` with real coefficients. Then some `(K + Δ)`-program from `(X, Δ)` ends: there is a finite sequence of divisorial contractions that ends with a minimal model or a Mori fibre space.

This is Tanaka, Minimal model program for excellent surfaces, Ann. Inst. Fourier 68 (2018), arXiv:1608.07676, Theorem 1.1 in the case (LC), with `B = S = Spec k`. Each step of the source contracts a `(K + Δ)`-negative extremal ray (its Theorem 4.5), as the steps of `Program` do. Over an algebraically closed field of positive characteristic it is Tanaka, Minimal models and abundance for positive characteristic log surfaces, Nagoya Math. J. 216 (2014), arXiv:1201.5699, Theorem 1.1 (LC). In characteristic zero it is S13 (`LcSurfaceMMP`).

What the Lean form changes: the source proves that some program ends, so the statement asks for one complete program, as S58 (`CharP3foldLcMMP`) does, and not for the termination of every program, as S13 does. A smooth projective surface with `Δ = 0` is lc, so the case `Δ = 0` gives S12 in each characteristic, with the steps of `Program` in place of the birational morphisms of S12. -/
def LcSurfaceProgram : Prop :=
  ∀ A : PairModel k, A.X.dim = 2 → IsLc A.P → ∃ q : Program A, q.IsComplete

/-- T3-10, abundance for lc surfaces in each characteristic. Let `(X, Δ)` be a projective lc pair of dimension 2 over an algebraically closed field `k`. If `K + Δ` is nef, then it is semiample.

For `k` of positive characteristic this is Tanaka, Minimal models and abundance for positive characteristic log surfaces, Nagoya Math. J. 216 (2014), arXiv:1201.5699, Theorem 1.2 in the case (LC). For `k` of characteristic zero it is Fujino, Minimal model theory for log surfaces, Publ. RIMS 48 (2012), Theorem 8.1, and the statement is S14 (`SurfaceAbundance`). The statement is S14 without the hypothesis that `k` has characteristic zero. -/
def AllCharSurfaceAbundance [IsAlgClosed k] : Prop :=
  ∀ A : PairModel k, A.X.dim = 2 → IsLc A.P → IsNef A.I A.P.KΔ → IsSemiample A.P.KΔ

/-- T3-11, abundance for log surfaces. Let `X` be a normal projective surface over an algebraically closed field `k`, and let `Δ` be an `ℝ`-divisor with coefficients in `[0, 1]` such that `K + Δ` is `ℝ`-Cartier. If `K + Δ` is nef, then it is semiample. The pair need not be lc and `X` need not be `ℚ`-factorial.

This is Enokizono and Moriyama, Abundance theorem for log surfaces, arXiv:2609.12478, Theorem 1.1, with `S = Spec k`. The source is a preprint. A `Pair` has `Δ ≥ 0` and `K + Δ` `ℝ`-Cartier, so the hypothesis `Δ ≤ 1` makes `(X, Δ)` a log surface of the source.

What the Lean form changes: the source allows a proper morphism `π : X → S` and a proper surface `X`. The statement is the case where `S` is a point and `X` is projective. -/
def LogSurfaceAbundance [IsAlgClosed k] : Prop :=
  ∀ A : PairModel k, A.X.dim = 2 → (∀ Q, A.P.Δ Q ≤ 1) → IsNef A.I A.P.KΔ → IsSemiample A.P.KΔ

/-- The set `K²(C)` of the volumes of lc surfaces with coefficients in `C`: the numbers `(K + Δ)²` for the projective lc pairs `(X, Δ)` of dimension 2 such that each nonzero coefficient of `Δ` is in `C` and `K + Δ` is ample. This is the set `K²(C)` of Alexeev and Liu, On accumulation points of volumes of log surfaces, arXiv:1803.09582, Section 1, in its form with `K + Δ` ample. -/
def surfaceVolumes [IsAlgClosed k] (C : Set ℝ) : Set ℝ :=
  {v | ∃ A : PairModel k, A.X.dim = 2 ∧ IsLc A.P ∧ (∀ Q, A.P.Δ Q ≠ 0 → A.P.Δ Q ∈ C) ∧
    IsAmple A.P.KΔ ∧ Surface.inter A.I A.P.KΔ A.P.KΔ = v}

/-- T3-12, the surfaces of small volume of Alexeev and Liu. Over an algebraically closed field `k`:
1. there is a projective surface `X` with log terminal singularities and `K` ample such that `K² = 1/48983`;
2. there is a projective lc pair `(X, B)` of dimension 2 with `B` reduced and nonzero and `K + B` ample such that `(K + B)² = 1/462`.

This is Alexeev and Liu, Open surfaces of small volume, Algebraic Geometry 6 (2019), arXiv:1612.09116, Theorem 1.4, in the form of the examples of its Sections 5 and 6, which give the bounds `K²(S₀) ≤ 1/48983` and `K₁²(S₁) ≤ 1/462` of the theorem. The source says that its constructions work over an algebraically closed field of any characteristic.

What the Lean form changes: a log terminal surface is a klt pair with `Δ = 0`. Theorem 1.4 also says that `K²(S₁) = K²(S₀)`. That equality is not part of this statement. -/
def AlexeevLiuSmallVolumes [IsAlgClosed k] : Prop :=
  (∃ A : PairModel k, A.X.dim = 2 ∧ A.P.Δ = 0 ∧ IsKlt A.P ∧ IsAmple A.P.KΔ ∧
      Surface.inter A.I A.P.KΔ A.P.KΔ = 1 / 48983) ∧
    ∃ A : PairModel k, A.X.dim = 2 ∧ IsLc A.P ∧ A.P.Δ ≠ 0 ∧ (∀ Q, A.P.Δ Q = 0 ∨ A.P.Δ Q = 1) ∧
      IsAmple A.P.KΔ ∧ Surface.inter A.I A.P.KΔ A.P.KΔ = 1 / 462

/-- T3-12, the accumulation points of the volumes of lc surfaces. Let `C ⊆ (0, 1]` satisfy the descending chain condition. Then each accumulation point of `K²(C)` is in `K²(C ∪ {1})`.

This is Alexeev and Liu, On accumulation points of volumes of log surfaces, Izv. Math. 83 (2019), arXiv:1803.09582, Corollary 1.3, over an algebraically closed field of any characteristic, as in the source. The set `K²(C)` is `surfaceVolumes k C`. A set of real numbers satisfies the descending chain condition when it is well-founded for `<` (`Set.IsWF`). -/
def AlexeevLiuAccumulation [IsAlgClosed k] : Prop :=
  ∀ C : Set ℝ, C ⊆ Set.Ioc 0 1 → C.IsWF → ∀ v : ℝ,
    AccPt v (Filter.principal (surfaceVolumes k C)) → v ∈ surfaceVolumes k (C ∪ {1})

end MinimalModel
