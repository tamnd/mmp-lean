/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.BasicRelative
import MinimalModel.Statements.LinearSystems
import MinimalModel.Statements.Cones
import MinimalModel.Statements.Sarkisov
import MinimalModel.Statements.SarkisovDegree

/-!
# Family D: BCHM, models and the Sarkisov program

The statements of family D of spec 06.2.2 that are planned at S0, S1, S2 and S3. The statements S31 and S34 use the relative notions of `BasicRelative.lean`, S34 uses the linear systems of `LinearSystems.lean`, and S37 uses the Mori dream spaces of `Cones.lean`. S36 uses the Mori fibre spaces and the Sarkisov links of `Sarkisov.lean`. The statement S38 of milestone S4 uses the Sarkisov degree and the untwisting links of `SarkisovDegree.lean`.
-/

universe u

namespace MinimalModel

open AlgebraicGeometry CategoryTheory Order

variable (k : Type u) [Field k]

/-- S30, the existence of klt flips (BCHM Corollary 1.4.1). Let `(X, Δ)` be a projective klt pair, and let `f : X → Z` be a flipping contraction to a projective variety `Z`: a small contraction of relative Picard number one with `-(K + Δ)` ample over `Z`. The base `Z` is projective, as the contraction of an extremal ray of a projective variety is (BCHM 1.4.1). The flip `X⁺` is projective over `Z`, so this makes `X⁺` projective, as the model `B` must be. Then the flip `g : X⁺ → Z` exists. -/
def KltFlips [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ A : PairModel k, IsKlt A.P → ∀ (Z : NormalVariety k) (f : A.X.toScheme ⟶ Z.toScheme),
    f ≫ Z.str = A.X.str → IsProjective Z → IsContraction f → IsSmallHom f →
    IsExtremalContraction A.I f → IsRAmpleOver (-A.P.KΔ) f →
    ∃ (B : PairModel k) (g : B.X.toScheme ⟶ Z.toScheme), g ≫ Z.str = B.X.str ∧
      IsContraction g ∧ IsSmallHom g ∧ IsRAmpleOver B.P.KΔ g ∧ IsStrictTransform A B f g

/-- The canonical ring `R(X, K) = ⊕ₘ H⁰(X, m K)`, as the `k`-subalgebra of `k(X)[t]` that the elements `φ tᵐ` with `φ ∈ H⁰(X, m K)` generate. -/
noncomputable def canonicalRing {k : Type u} [Field k] {X : NormalVariety k} (K : CanonicalDivisor X) :
    Subalgebra k (Polynomial (FF X)) :=
  Algebra.adjoin k {p | ∃ (m : ℕ) (φ : FF X), φ ∈ sections ((m : ℤ) • K.K) ∧ p = Polynomial.monomial m φ}

/-- S32, the finite generation of the canonical ring (BCHM Corollary 1.1.2). For each smooth projective variety `X`, the canonical ring is a finitely generated `k`-algebra. -/
def FiniteGenerationCanonical [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ X : NormalVariety k, X.IsSmooth → IsProjective X → ∀ K : CanonicalDivisor X, (canonicalRing K).FG

/-- S33, the existence of minimal models (spec 03). Each projective lc pair of dimension `n` with `K + Δ` pseudo-effective has a minimal model in the sense of KM98 Definition 3.50. This is known for `n ≤ 4` and open for `n ≥ 5` (spec 01.1). -/
def MinimalModelConj [IsAlgClosed k] [CharZero k] (n : ℕ) : Prop :=
  ∀ A : PairModel k, A.X.dim = n → IsLc A.P → IsPseudoEffective A.P.KΔ → ∃ B, IsMinimalModel A B

/-- S35, the Mori fibre space output (BCHM Corollary 1.3.2, the absolute case). Let `(X, Δ)` be a projective `ℚ`-factorial klt pair such that `K + Δ` is not pseudo-effective. Then some program from `(X, Δ)` is finite and ends with a Mori fibre space. BCHM run the program with scaling of an ample divisor. The statement is about some program, as the source is. The row of spec 06.2.2 also asks that `Δ` is big; the source does not, and this statement does not. -/
def MoriFibreSpaceOutput [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ A : PairModel k, IsQFactorial A.X → IsKlt A.P → ¬ IsPseudoEffective A.P.KΔ →
    ∃ p : Program A, ∃ n : ℕ, p.len = n ∧ IsMoriFibreSpace (p.model n)

/-- S31, the main theorem of BCHM (Birkar, Cascini, Hacon and McKernan, Existence of minimal models for varieties of log general type, J. Amer. Math. Soc. 23 (2010), Theorem 1.2; Theorem 3.10 of spec 03). Let `π : X → U` be a projective morphism to a quasi-projective variety, and let `(X, Δ)` be a klt pair (the pair asks that `K + Δ` is `ℝ`-Cartier). Assume that `Δ` is big over `U` and `K + Δ` is pseudo-effective over `U`, or that `K + Δ` is big over `U`. Then:
1. `(X, Δ)` has a log terminal model over `U`;
2. if `K + Δ` is big over `U`, then `(X, Δ)` has a log canonical model over `U`;
3. if `K + Δ` is `ℚ`-Cartier, then `R(π, K + Δ) = ⊕ₘ π_* 𝒪_X(⌊m (K + Δ)⌋)` is a finitely generated `𝒪_U`-algebra.

The models are those of BCHM Definition 3.6.6 (`HasLogTerminalModelOver`, `HasLcModelOver`). The base `U` is a normal variety here. This is no loss: `X` is normal, so `π` factors through the normalization of its image, which is finite over `U`, and each notion of the statement is the same over the normalization.

The row of spec 06.2.2 also names the six statements `A_n` to `F_n` of the induction of BCHM (Theorems A to F of the source). They are the steps of the proof, not part of Theorem 1.2, and they are not stated here. -/
def BCHM [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ (X U : NormalVariety k) (π : X.toScheme ⟶ U.toScheme), π ≫ U.str = X.str →
    IsProjectiveHom π → IsQuasiProjective U → ∀ P : Pair X, IsKlt P →
    ((IsBigRel P.Δ π ∧ IsPseudoEffectiveOver P.KΔ π) ∨ IsBigRel P.KΔ π) →
      HasLogTerminalModelOver P π ∧ (IsBigRel P.KΔ π → HasLcModelOver P π) ∧
        (IsQCartierReal P.KΔ → IsRelFG P.KΔ π)


/-- S34, the finiteness of models (BCHM, arXiv:math/0610203v2, Theorem E, that is `E_n`; the general ample divisors are those of the paragraph after Definition 1.1.4). Let `π : X → U` be a projective morphism to a quasi-projective variety, with `X` of dimension `n`. Assume that `X` has a klt pair `(X, Δ₀)`. Let `V` be a finite dimensional affine subspace of the real Weil divisors, defined over the rationals. Let `A ≥ 0` be a general ample `ℚ`-divisor over `U`. Then there are finitely many birational maps `ψⱼ : X ⇢ Zⱼ` over `U` such that each weak log canonical model `ψ : X ⇢ Z` over `U` of `K + Δ`, for some `Δ ∈ L_A(V)`, is `ξ ∘ ψⱼ` for some `j` and some isomorphism `ξ : Zⱼ → Z`.

A general ample divisor is written out as in BCHM. Let `D` be a divisor that is very ample over `U` (BCHM's `k A`), and let `m > 0` (BCHM's `k`). For a very general nonzero `φ` in `H⁰(X, 𝒪_X(D))`, set `A' = D + div φ` and `A = A' / m`. The conclusion holds for this `A`. The set of good `φ` may depend on `X`, `U`, `π`, `V` and `D`, which come first. BCHM fix `A` before `V` in Theorem E, but the proof (Lemma 7.2, through 3.7.3 and 3.7.4) and Corollary 1.1.5 take `A` general with respect to `V`.

What the Lean form changes:
* The base `U` is a normal variety, as in S31. The reason is the same: `π` factors through the normalization of its image.
* `k` is uncountable. Over a countable field, countably many hypersurfaces cover `H⁰(X, 𝒪_X(D))`, and the statement says nothing. BCHM work over `ℂ`.
* BCHM take `A' ∼_U k A`, a linear equivalence over `U`. Here `A' ∼ D` on `X`, but `D` ranges over all divisors that are very ample over `U`, and `D + π^* L` is very ample over `U` when `D` is. So each member of the linear system over `U` is covered.
* "Very ample over `U`" is checked on each affine open set of `U` (`IsVeryAmpleOver`).
* The maps `ψⱼ` and `ψ` are identifications of function fields, as in S31, and `ψ = ξ ∘ ψⱼ` is `IsCompOfIso`.

The theorem of BCHM is `∀ n, FinitenessOfModels k n`. The row of spec 06.2.2 speaks of log terminal models over a rational polytope. Theorem E speaks of weak log canonical models over all of `L_A(V)`, which is a rational polytope (BCHM Lemma 3.7.2). Each log terminal model is a weak log canonical model, so this form implies the form of the row. -/
def FinitenessOfModels [IsAlgClosed k] [CharZero k] [Uncountable k] (n : ℕ) : Prop :=
  ∀ (X U : NormalVariety k) (π : X.toScheme ⟶ U.toScheme), π ≫ U.str = X.str →
    IsProjectiveHom π → IsQuasiProjective U → X.dim = n → (∃ P₀ : Pair X, IsKlt P₀) →
    ∀ V : AffineSubspace ℝ (Divisor ℝ X), IsRationalAffineSubspace V →
    ∀ D : Divisor ℤ X, IsVeryAmpleOver D π → ∀ m : ℕ, 0 < m →
    IsVeryGeneral k {φ : RRSpace D | ∀ A' : Divisor ℤ X, IsDivOn (A' - D) (φ : FF X) Set.univ →
      ∃ (l : ℕ) (Z : Fin l → NormalVariety k) (g : ∀ j, (Z j).toScheme ⟶ U.toScheme)
        (σ : ∀ j, FF (Z j) ≃ₐ[k] FF X),
        (∀ j, g j ≫ U.str = (Z j).str ∧ IsBirMapOver π (g j) (σ j)) ∧
        ∀ P : Pair X, P.InLA ((m : ℝ)⁻¹ • A'.toReal) V →
          ∀ (Y : NormalVariety k) (Q : Pair Y) (h : Y.toScheme ⟶ U.toScheme)
            (τ : FF Y ≃ₐ[k] FF X), IsWeakLcModelOver P Q π h τ →
            ∃ j, ∃ ξ : (Z j).toScheme ≅ Y.toScheme, IsCompOfIso (σ j) τ ξ}

/-- S37, Fano type varieties are Mori dream spaces (BCHM, arXiv:math/0610203v2, Corollary 1.3.1, the absolute case). Let `X` be a projective `ℚ`-factorial variety with a dlt pair `(X, Δ)` such that `-(K + Δ)` is ample. Then `X` is a Mori dream space in the sense of Hu and Keel, Definition 1.10 (`IsMoriDreamSpace`).

What the Lean form changes:
* BCHM state the corollary for a projective morphism `π : X → U` to an affine variety `U`. This statement takes `U = Spec k`, as S35 does. Hu and Keel define a Mori dream space for a projective variety, so the absolute case is the one their definition covers.
* The pair `(X, Δ)` of the tree asks that `K + Δ` is `ℝ`-Cartier, as BCHM do. Since `X` is `ℚ`-factorial, this is no condition.
* The intersection numbers `A.I` are part of the model; by `dot_cartier` they are the intersection numbers of `X`. -/
def FanoTypeMDS [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ A : PairModel k, IsQFactorial A.X → IsDlt A.P → IsAmple (-A.P.KΔ) → IsMoriDreamSpace A.X A.I


/-- S36, the Sarkisov program (Hacon and McKernan, The Sarkisov program, J. Algebraic Geom. 22 (2013), arXiv:0905.0946, Theorem 1.3). Let `(Z, Φ)` be a projective `ℚ`-factorial klt pair. Let `φ : X → S` and `ψ : Y → T` be two Mori fibre spaces that are Sarkisov related: each is the outcome of a run of the `(K_Z + Φ)`-minimal model program, with the birational maps `Z ⇢ X` and `Z ⇢ Y`. Then the induced birational map `X ⇢ Y` is a composition of Sarkisov links.

What the Lean form changes:
* The pair of an outcome is the strict transform of `Φ`, as the steps of a program keep it (`MMPStepData`). So the Mori fibre space `φ` is for the pair `(X, Δ)` with `Δ` the strict transform of `Φ`, as in Hacon-McKernan, Conjecture 1.2(2).
* The sequence of links ends with an isomorphism of Mori fibre spaces (`SarkisovChain`).
* `k` is algebraically closed of characteristic zero, where Hacon and McKernan work over `ℂ`.

Theorem 1.1 of the source follows: two Mori fibre spaces with `ℚ`-factorial terminal singularities are birational if and only if they are related by a sequence of Sarkisov links. Hacon and McKernan deduce it from Theorem 1.3, because such Mori fibre spaces are Sarkisov related. -/
def Sarkisov [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ (Z : PairModel k) (M N : MoriFibreSpace k) (σ₁ : FF M.A.X ≃ₐ[k] FF Z.X)
    (σ₂ : FF N.A.X ≃ₐ[k] FF Z.X), IsQFactorial Z.X → IsKlt Z.P →
    IsMMPRun Z M.A σ₁ → IsMMPRun Z N.A σ₂ → SarkisovChain M N (σ₂.trans σ₁.symm)

/-- S38, the strong Sarkisov program in dimension `n` (Y. He, On the strong Sarkisov program, J. Pure Appl. Algebra 230 (2026), arXiv:2311.08750, Conjecture 3.2). Let `f' : X' → S'` be a Mori fibre space with `ℚ`-factorial terminal singularities, of dimension `n`, and let `ℋ' = |m(-K_{X'} + f'^* A')|` be a very ample complete linear system, with `A'` very ample on `S'`. For each Mori fibre space `X → S` with `ℚ`-factorial terminal singularities and each birational map `Φ : X ⇢ X'`:
* when `Φ` is not a square isomorphism, there is an untwisting of `Φ` with respect to `ℋ'`: the Sarkisov link `X ⇢ X₁` of He, Construction 3.1, that the numbers `μ` and `c` of the Sarkisov degree `(μ, c, e)` of `Φ` choose (`IsUntwisting`);
* there is no infinite sequence of untwistings `X = X₀ ⇢ X₁ ⇢ X₂ ⇢ ...`, where each link `Xᵢ ⇢ Xᵢ₊₁` is an untwisting of the induced map `Xᵢ ⇢ X'`.

So each sequence of untwistings ends at a square isomorphism, and `Φ` is the composition of the links of the sequence and the square isomorphism. He proves the conjecture in dimension `d` from the termination of certain flips (Theorem 1.8, also Theorem 3.3), and so in dimension at most four (Corollary 1.9, also Corollary 3.4). Han, Liu and Zhuang, arXiv:2509.01501 v1, Corollary 3.12, claim it in dimension five, from the termination of 4-fold flips with big boundary (their Corollary 3.2) and He's Corollary 3.5, and Hashizume, arXiv:2609.33679 v2, Corollary 1.7, claims it in all dimensions, from He's Theorem 1.8. The numbers of He are those of arXiv:2311.08750 v2. The claims of Han, Liu and Zhuang and of Hashizume are not refereed, so the statement is open.

What the Lean form changes:
* An informal form of the program asks for a chain of links along which the Sarkisov degree strictly decreases. He shows that the degree may stay the same along an untwisting, in the cases 2-(IIIb) and 2-(IVb) of the proof of Theorem 3.3. His augmented degree (Definition 4.2) decreases along each untwisting, strictly except in the case 2-(IVb) (Proposition 4.3 and 4.4). So this statement is He's conjecture: the existence of the untwistings, and the termination of each sequence of them. The degree enters through the choice of the untwisting.
* He takes `m` sufficiently divisible. This statement takes each positive `m` for which `m(-K_{X'} + f'^* A')` is very ample (`IsSarkisovPolarization`).
* The links are those of Hacon and McKernan (`Sarkisov.lean`), with a klt pair `Ξ` such that the 2-ray game is a sequence of `(K + Ξ)`-flops. He's links (Definition 2.15) are the 2-ray games of Construction 3.1. Each of these is of this form, as the top variety of the link is of Fano type over the bottom.
* A birational map from `X` to `X'` is `τ : k(X') ≅ k(X)` over `k`, and the sequence of untwistings is a sequence of Mori fibre spaces `Ms i`, with the maps `τs i : k(X') ≅ k(Xᵢ)` and the links `σs i : k(Xᵢ₊₁) ≅ k(Xᵢ)`, with `τs i = σs i ∘ τs (i + 1)`.
* `k` is algebraically closed of characteristic zero, where He works over `ℂ`. -/
def StrongSarkisov [IsAlgClosed k] [CharZero k] (n : ℕ) : Prop :=
  ∀ (N : MoriFibreSpace k) (D' : Divisor ℤ N.A.X), N.A.X.dim = n → IsTerminalMFS N →
    IsSarkisovPolarization N D' →
    (∀ (M : MoriFibreSpace k) (τ : FF N.A.X ≃ₐ[k] FF M.A.X), IsTerminalMFS M → ¬ IsSquareIso M N τ →
      ∃ (M' : MoriFibreSpace k) (σ : FF M'.A.X ≃ₐ[k] FF M.A.X) (τ' : FF N.A.X ≃ₐ[k] FF M'.A.X),
        τ = τ'.trans σ ∧ IsUntwisting N D' M M' τ σ) ∧
    ¬ ∃ (Ms : ℕ → MoriFibreSpace k) (τs : ∀ i, FF N.A.X ≃ₐ[k] FF (Ms i).A.X)
        (σs : ∀ i, FF (Ms (i + 1)).A.X ≃ₐ[k] FF (Ms i).A.X),
        IsTerminalMFS (Ms 0) ∧
          ∀ i, τs i = (τs (i + 1)).trans (σs i) ∧ IsUntwisting N D' (Ms i) (Ms (i + 1)) (τs i) (σs i)

end MinimalModel
