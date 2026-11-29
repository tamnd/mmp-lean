/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.GeneralizedPairs

/-!
# lc-trivial fibrations and the moduli b-divisor

The vocabulary of the statement S47 (`BSemiampleness`, in `Abundance.lean`). It follows Bakker, Filipazzi, Mauri and Tsimerman, arXiv:2508.19215 v2 (BFMT): the b-divisors of Section 6.1, and the lc-trivial fibrations (Definition 6.18), the boundary divisor (Definition 6.20) and Shokurov's moduli divisor (Definition 6.21) of Section 6.4.

## The choices

* The pullback of the functions along a dominant morphism `f : Y → X` is a `k`-algebra map `σ : k(X) → k(Y)` that agrees with the pullback of the sections on the open sets of `X` (`IsFunctionPullback`). The pullback of Cartier and `ℝ`-Cartier divisors along `f` uses `σ`, as `IsRPullback` of `GeneralizedPairs.lean` does for birational models (`IsRPullbackAlong`).
* A sub-pair is a canonical divisor `K` and a `ℚ`-divisor `Δ` with no condition of sign (`SubPair`). Its log discrepancies are the ones of `LogDiscrepancyOfIs`.
* A valuation of `k(Y)` is over the generic point of `X` when its centre on `Y` maps to the generic point of `X` (`IsOverGenericPoint`). These are the divisors over the generic fibre of `f`.
* The sheaf `f_* 𝒪_Y(⌈A^*(Y, Δ)⌉)` has rank one when its stalk at the generic point of `X` is a line over `k(X)` (`IsRankOne`). The stalk is the set of the rational functions `φ` on `Y` with `ord_v φ + ⌈a^*(v)⌉ ≥ 0` for each divisorial valuation `v` over the generic point of `X` (`SubPair.genericSections`). Here `a^*(v)` is the discrepancy `A - 1` of `v` when the log discrepancy `A` is not zero, and `0` when `A = 0` (the b-divisor `A^*` of Ambro).
* An lc-trivial fibration is BFMT Definition 6.18, with `Y` and `X` normal varieties and `f` a contraction (`LcTrivialFibration`).
* The lc-trivial fibrations over a birational model `X'` of `X` that come from `f` are the lc-trivial fibrations `f' : (Y', Δ') → X'` with a birational map `Y' ⇢ Y` over `X' → X` that is crepant: each divisorial valuation has the same log discrepancy on both sides (`LcTrivialFibration.IsModelOf`). The base change of BFMT Remark 6.22 (the normalization of the main component of `Y ×_X X'`, with the log pullback of `Δ`) is one of them. The boundary divisor and the moduli divisor depend only on the valuations, so each of them gives the same divisors.
* The coefficient of the boundary divisor along a prime divisor `D` of `X` is the least upper bound of the numbers `1 - A_E / mult_E(f^* D)` over the divisors `E` over `Y` that dominate `D` (`LcTrivialFibration.IsBoundaryPart`). Here `mult_E(f^* D)` is the positive integer `m` with `v_E ∘ σ = m · ord_D`.
* Shokurov's moduli divisor `N` is a divisor with `d (K_Y + Δ) + div φ = d f^*(K_X + B + N)` for a positive integer `d` and a rational function `φ` (`LcTrivialFibration.IsModuliPart`). BFMT take the least such `d`. Each `d` gives the same `N` up to `ℚ`-linear equivalence, and the statement only uses `N` up to `ℚ`-linear equivalence.
* A `ℚ`-divisor is semiample when a positive multiple is a free Cartier divisor (`IsQSemiample`).
* The moduli b-divisor is b-semiample when it descends to a birational model `X'` of `X` and its trace on `X'` is semiample (BFMT Section 6.1). The trace is only fixed up to `ℚ`-linear equivalence, so the descent is written up to `ℚ`-linear equivalence: on each higher model, the moduli divisor is `ℚ`-linearly equivalent to the pullback of the moduli divisor of `X'` (`LcTrivialFibration.IsBSemiample`). For compatible choices of `K` and `φ`, the difference is exceptional over `X'` and `ℚ`-linearly trivial, so it is zero by the negativity lemma, and this is the descent of BFMT.

Each definition has a body, and the file uses none of the escape hatches of spec 09.2.
-/

universe u

open AlgebraicGeometry CategoryTheory

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

/-! ## Pullbacks along dominant morphisms -/

/-- `σ : k(X) → k(Y)` is the pullback of the functions along `f : Y → X`: `f` maps the generic point of `Y` to the generic point of `X`, and `σ` sends the germ of each section `s` on an open set `V` of `X` to the germ of `f^* s`. -/
def IsFunctionPullback {Y : NormalVariety k} (f : Y.toScheme ⟶ X.toScheme) (σ : FF X →ₐ[k] FF Y) :
    Prop :=
  f.base (genericPoint Y.toScheme) = genericPoint X.toScheme ∧
    ∀ (V : X.toScheme.Opens) (hX : genericPoint X.toScheme ∈ V)
      (hY : genericPoint Y.toScheme ∈ f ⁻¹ᵁ V) (s : Γ(X.toScheme, V)),
      σ ((X.toScheme.presheaf.germ V _ hX).hom s) =
        (f.app V ≫ Y.toScheme.presheaf.germ (f ⁻¹ᵁ V) _ hY).hom s

/-- `D'` on `Y` is the pullback `f^* D` of the Cartier divisor `D` on `X`, where `σ` is the pullback of the functions: on each open set `U` where `D` is the divisor of `φ`, `D'` is the divisor of `σ φ` on `f⁻¹ U`. -/
def IsCartierPullbackAlong {Y : NormalVariety k} (f : Y.toScheme ⟶ X.toScheme)
    (σ : FF X →ₐ[k] FF Y) (D : Divisor ℤ X) (D' : Divisor ℤ Y) : Prop :=
  IsCartier D ∧ ∀ (U : X.toScheme.Opens) (φ : FF X), IsDivOn D φ U →
    IsDivOn D' (σ φ) ((f ⁻¹ᵁ U : Y.toScheme.Opens) : Set Y.toScheme)

/-- `D'` on `Y` is the pullback `f^* D` of the `ℝ`-Cartier divisor `D`: `D = Σ rᵢ Eᵢ` with `Eᵢ` Cartier, and `D' = Σ rᵢ f^* Eᵢ`. -/
def IsRPullbackAlong {Y : NormalVariety k} (f : Y.toScheme ⟶ X.toScheme) (σ : FF X →ₐ[k] FF Y)
    (D : Divisor ℝ X) (D' : Divisor ℝ Y) : Prop :=
  ∃ (N : ℕ) (r : Fin N → ℝ) (E : Fin N → Divisor ℤ X) (E' : Fin N → Divisor ℤ Y),
    (∀ i, IsCartierPullbackAlong f σ (E i) (E' i)) ∧ D = ∑ i, r i • (E i).toReal ∧
      D' = ∑ i, r i • (E' i).toReal

/-- `D ∼_ℚ D'` for `ℝ`-divisors: the difference is a `ℚ`-linear combination of principal divisors. -/
def QLinEquivR (D D' : Divisor ℝ X) : Prop :=
  ∃ (N : ℕ) (r : Fin N → ℚ) (E : Fin N → Divisor ℤ X), (∀ i, IsPrincipal (E i)) ∧
    D - D' = ∑ i, (r i : ℝ) • (E i).toReal

/-- A semiample `ℚ`-divisor: a positive multiple is a free Cartier divisor. -/
def IsQSemiample (D : Divisor ℝ X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ E : Divisor ℤ X, IsFree E ∧ (m : ℝ) • D = E.toReal

/-! ## Sub-pairs -/

/-- A sub-pair `(Y, Δ)` with rational coefficients: a canonical divisor `K` and a `ℚ`-divisor `Δ`, which may not be effective. -/
structure SubPair (Y : NormalVariety k) where
  /-- The canonical divisor. -/
  K : CanonicalDivisor Y
  /-- The boundary, with rational coefficients. -/
  Δ : Divisor ℝ Y
  rational : Δ.CoeffsIn (Set.range ((↑) : ℚ → ℝ))

/-- The divisor `K + Δ` of a sub-pair. -/
noncomputable def SubPair.KΔ {Y : NormalVariety k} (S : SubPair Y) : Divisor ℝ Y := S.K.K.toReal + S.Δ

/-- The valuation `v` of `k(Y)` is over the generic point of `X`: its centre on `Y` maps to the generic point of `X`. -/
def IsOverGenericPoint {Y : NormalVariety k} (f : Y.toScheme ⟶ X.toScheme) (v : Valuation (FF Y) VZ) :
    Prop :=
  ∃ y, IsCentre v y ∧ f.base y = genericPoint X.toScheme

/-- `(Y, Δ)` is a sub-lc pair over the generic point of `X`: the prime divisors of `Y` that dominate `X` have coefficients at most one, and each divisorial valuation over the generic point of `X` has a nonnegative log discrepancy. -/
def SubPair.IsLcOverGeneric {Y : NormalVariety k} (S : SubPair Y) (f : Y.toScheme ⟶ X.toScheme) :
    Prop :=
  (∀ Q : PrimeDivisor Y, f.base Q.1 = genericPoint X.toScheme → S.Δ Q ≤ 1) ∧
    ∀ v, IsDivisorial v → IsOverGenericPoint f v → ∀ A, LogDiscrepancyOfIs S.K S.Δ v A → 0 ≤ A

/-- The stalk of `f_* 𝒪_Y(⌈A^*(Y, Δ)⌉)` at the generic point of `X`: the rational functions `φ` on `Y` with `ord_v φ + ⌈a^*(v)⌉ ≥ 0` for each divisorial valuation `v` over the generic point of `X`. The coefficient `a^*(v)` of the b-divisor `A^*(Y, Δ)` is `A - 1` when the log discrepancy `A` of `v` is not zero, and `0` when `A = 0`. -/
def SubPair.genericSections {Y : NormalVariety k} (S : SubPair Y) (f : Y.toScheme ⟶ X.toScheme) :
    Set (FF Y) :=
  {φ | ∀ v, IsDivisorial v → IsOverGenericPoint f v → ∀ A, LogDiscrepancyOfIs S.K S.Δ v A →
    v φ ≤ WithZero.exp ⌈if A = 0 then (0 : ℝ) else A - 1⌉}

/-- The set `W` of rational functions on `Y` is a line over `k(X)`, where `σ` is the pullback of the functions: it has a nonzero element `φ₀`, and each element is `σ g * φ₀` for a function `g` on `X`. -/
def IsRankOne {Y : NormalVariety k} (σ : FF X →ₐ[k] FF Y) (W : Set (FF Y)) : Prop :=
  ∃ φ₀ ∈ W, φ₀ ≠ 0 ∧ ∀ φ ∈ W, ∃ g : FF X, φ = σ g * φ₀

/-! ## lc-trivial fibrations -/

/-- An lc-trivial fibration `f : (Y, Δ) → X` (BFMT Definition 6.18): a contraction `f` of normal varieties and a sub-pair `(Y, Δ)` with rational coefficients, such that
1. `(Y, Δ)` is sub-lc over the generic point of `X`;
2. `f_* 𝒪_Y(⌈A^*(Y, Δ)⌉)` has rank one;
3. `K_Y + Δ ∼_ℚ f^* L` for a `ℚ`-Cartier `ℚ`-divisor `L` on `X`. -/
structure LcTrivialFibration (X : NormalVariety k) where
  /-- The total space. -/
  Y : NormalVariety k
  /-- The fibration. -/
  f : Y.toScheme ⟶ X.toScheme
  isOver : f ≫ X.str = Y.str
  contraction : IsContraction f
  /-- The pullback of the functions. -/
  σ : FF X →ₐ[k] FF Y
  pullback : IsFunctionPullback f σ
  /-- The sub-pair on `Y`. -/
  S : SubPair Y
  lc : S.IsLcOverGeneric f
  rank : IsRankOne σ (S.genericSections f)
  /-- The divisor `L` on `X`. -/
  L : Divisor ℝ X
  qCartier : IsQCartierReal L
  /-- The pullback of `L` to `Y`. -/
  fL : Divisor ℝ Y
  isPullback : IsRPullbackAlong f σ L fL
  trivial : QLinEquivR S.KΔ fL

namespace LcTrivialFibration

/-- `Δ` is effective over the generic point of `X`: the prime divisors of `Y` that dominate `X` have nonnegative coefficients. -/
def IsEffectiveOverGeneric (F : LcTrivialFibration X) : Prop :=
  ∀ Q : PrimeDivisor F.Y, F.f.base Q.1 = genericPoint X.toScheme → 0 ≤ F.S.Δ Q

/-- The lc-trivial fibration `F'` over `X'` is a model of `F` over `X`, where `ρ : k(X) ≅ k(X')` is the identification of the function fields of `X` and `X'`. There is a birational map `Y' ⇢ Y`, given by `τ : k(Y) ≅ k(Y')`, that commutes with the fibrations and is crepant: each divisorial valuation of `k(Y)` has the same log discrepancy for `(Y, Δ)` and for `(Y', Δ')`. -/
def IsModelOf {X' : NormalVariety k} (F' : LcTrivialFibration X') (F : LcTrivialFibration X)
    (ρ : FF X ≃ₐ[k] FF X') : Prop :=
  ∃ τ : FF F.Y ≃ₐ[k] FF F'.Y, (∀ g : FF X, τ (F.σ g) = F'.σ (ρ g)) ∧
    ∀ v : Valuation (FF F.Y) VZ, IsDivisorial v → ∀ A : ℝ,
      (LogDiscrepancyOfIs F.S.K F.S.Δ v A ↔
        LogDiscrepancyOfIs F'.S.K F'.S.Δ (v.comap τ.symm.toRingHom) A)

/-- `B` is the boundary divisor of `F` (BFMT Definition 6.20). Its coefficient along the prime divisor `D` of `X` is the least upper bound of the numbers `1 - A / m`, over the divisorial valuations `v` of `k(Y)` whose centre on `Y` maps to the generic point of `D`. Here `A` is the log discrepancy of `v` and `m = mult_v(f^* D)`: the restriction of `v` to `k(X)` is `m · ord_D`. -/
def IsBoundaryPart (F : LcTrivialFibration X) (B : Divisor ℝ X) : Prop :=
  ∀ D : PrimeDivisor X, IsLUB {b : ℝ | ∃ v : Valuation (FF F.Y) VZ, IsDivisorial v ∧
    (∃ y, IsCentre v y ∧ F.f.base y = D.1) ∧ ∃ (A : ℝ) (m : ℤ), 0 < m ∧
      LogDiscrepancyOfIs F.S.K F.S.Δ v A ∧
      (∀ φ : FF X, φ ≠ 0 → v (F.σ φ) = WithZero.exp (-(m * ordAt φ D))) ∧ b = 1 - A / m} (B D)

/-- `N` is a moduli divisor of `F` for the boundary divisor `B` (Shokurov's moduli divisor, BFMT Definition 6.21): for a positive integer `d`, a canonical divisor `K_X` and a rational function `φ` on `Y`, `d (K_Y + Δ) + div φ = d f^*(K_X + B + N)`. -/
def IsModuliPart (F : LcTrivialFibration X) (B N : Divisor ℝ X) : Prop :=
  ∃ (d : ℕ) (KX : CanonicalDivisor X) (φ : FF F.Y) (G : Divisor ℤ F.Y) (D' : Divisor ℝ F.Y),
    0 < d ∧ IsDivOn G φ Set.univ ∧ IsRPullbackAlong F.f F.σ (KX.K.toReal + B + N) D' ∧
      (d : ℝ) • F.S.KΔ + G.toReal = (d : ℝ) • D'

/-- The moduli b-divisor of `F` is b-semiample (BFMT Section 6.1). There is a birational model `π : X' → X` and a model `F'` of `F` over `X'` whose moduli divisor `N'` is semiample, and the b-divisor descends to `X'`: for each birational model `π' : X'' → X'` and each model `F''` of `F'` over `X''`, the moduli divisor of `F''` is `ℚ`-linearly equivalent to `π'^* N'`. -/
def IsBSemiample (F : LcTrivialFibration X) : Prop :=
  ∃ (X' : NormalVariety k) (π : X'.toScheme ⟶ X.toScheme) (ρ : FF X ≃ₐ[k] FF X')
    (F' : LcTrivialFibration X') (B' N' : Divisor ℝ X'),
    IsBirModel π ρ ∧ F'.IsModelOf F ρ ∧ F'.IsBoundaryPart B' ∧ F'.IsModuliPart B' N' ∧
    IsQSemiample N' ∧
    ∀ (X'' : NormalVariety k) (π' : X''.toScheme ⟶ X'.toScheme) (ρ' : FF X' ≃ₐ[k] FF X'')
      (F'' : LcTrivialFibration X'') (B'' N'' P : Divisor ℝ X''),
      IsBirModel π' ρ' → F''.IsModelOf F' ρ' → F''.IsBoundaryPart B'' →
      F''.IsModuliPart B'' N'' → IsRPullback π' ρ' N' P → QLinEquivR N'' P

end LcTrivialFibration

end MinimalModel
