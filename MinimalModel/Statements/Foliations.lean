/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.BasicRelative

/-!
# Algebraically integrable foliations

This file adds the vocabulary of statement S60 (spec 06.2.2, family H): algebraically integrable foliations, their canonical divisors, foliated triples and their singularities, and the steps of the minimal model program for foliated triples. The definitions follow Liu, Meng and Xie, Minimal model program for algebraically integrable foliations on klt varieties, Compositio Math. 161 (2025), arXiv:2404.01559 (LMX25), Section 2. The numbers below are the numbers of arXiv:2404.01559.

## The choices

* A foliation (LMX25 Definition 2.6) is a saturated subsheaf `ℱ ⊆ T_X` that is closed under the Lie bracket. It is algebraically integrable when `ℱ = f⁻¹ ℱ_Z` for a dominant rational map `f : X ⇢ Z`, where `ℱ_Z` is the foliation by points of `Z`. Here such a foliation is given by the field `L = f^* k(Z)` of its rational first integrals, a subfield of `k(X)` that contains `k` (`AlgIntFoliation`).
* The foliation `ℱ` is the saturation in `T_X` of the derivations of `k(X)` that vanish on `L`. A saturated subsheaf of `T_X` is fixed by its generic fibre, so `L` fixes `ℱ`. In characteristic zero, these derivations vanish exactly on the algebraic closure of `L` in `k(X)`. So `L` must be algebraically closed in `k(X)`, and then `L` and `ℱ` fix each other. Each field between `k` and `k(X)` is finitely generated over `k`, so it is `k(Z)` for a variety `Z`, and the inclusion gives a dominant rational map `X ⇢ Z`.
* The rank of `ℱ` is the dimension of `Ω_{k(X)/L}` over `k(X)` (`AlgIntFoliation.rank`). In characteristic zero, this is the transcendence degree of `k(X)` over `L`, that is `dim X - dim Z`.
* The canonical divisor `K_ℱ` has `𝒪_X(-K_ℱ) ≅ det ℱ` (LMX25 Definition 2.6). So it is the divisor of a nonzero rational section `ω` of `(det ℱ)^∨`, that is of an element of `⋀^r Ω_{k(X)/L}`, where `r` is the rank. This is the construction of `CanonicalDivisor` of `Basic.lean`, with `Ω_{k(X)/L}` in place of `Ω_{k(X)/k}`.
* At a prime divisor `P`, the stalk of `(det ℱ)^∨` is the set of the sums of the forms `g • da₁ ∧ ... ∧ daᵣ`, with `g` and the `aᵢ` regular at `P` (`AlgIntFoliation.formLattice`). The reason is as follows. The local ring at `P` is a discrete valuation ring. The quotient `T_X / ℱ` has no torsion, so `ℱ` is a direct summand of `T_X` at `P`, and the map `Ω_X → ℱ^∨` is onto at `P`. In characteristic zero, `Ω_{k(X)/L}` is the dual of the derivations of `k(X)` over `L`, so `ℱ^∨` at `P` is the image of `Ω_X` at `P` in `Ω_{k(X)/L}`.
* The discrepancy `a(E, ℱ, B) = -mult_E B_Y` of LMX25 Definition 2.9 uses a model `f : Y → X` on which `E` is a divisor, and the pullback foliation `ℱ_Y = f⁻¹ ℱ`. The pullback has the same field `L`, and `K_{ℱ_Y}` is the divisor of the same form `ω` on `Y`. So `a(E, ℱ, B) = ord_E(ω) - mult_E f^*(K_ℱ + B)`. `FoliatedLogDiscrepancyIs` gives `1 + a(E, ℱ, B)` with the formula of `LogDiscrepancyIs`. The order of `ω` along `E` uses the lattice above for the valuation ring of `E`, which is the local ring of `Y` at `E`.
* LMX25 Definition 2.9 calls `(X, ℱ, B)` lc when `a(E, ℱ, B) ≥ -1` for each prime divisor `E` over `X`. McQuillan and ACSS21 ask `a(E, ℱ, B) ≥ -ε_ℱ(E)` instead, where `ε_ℱ(E)` is `0` for an invariant divisor and `1` for the other divisors. LMX25 Lemma 2.10 shows that the two conditions agree. So the invariant divisors are not needed here.
* A step of the program has the shape of `MMPStepData` of `Basic.lean`, with `K_ℱ + B` in place of `K + Δ` (LMX25 Theorem 1.2 and Definitions 2.18 and 2.19). The foliation on the next model is the induced foliation `φ_* ℱ` of LMX25 Definition 2.6. Its field is the image of `L` under the identification of the function fields that the step gives (`IsBirMapOver` of `BasicRelative.lean`).
* The notions over a base `U` are not here, because S60 is stated over `Spec k`.

Each definition has a body, and the file uses none of the escape hatches of spec 09.2.
-/

universe u

open AlgebraicGeometry CategoryTheory

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

/-! ## Foliations and their canonical divisors -/

/-- An algebraically integrable foliation on `X` (LMX25 Definition 2.6), given by the field `L` of its rational first integrals. For the foliation induced by a dominant rational map `f : X ⇢ Z`, the field `L` is `f^* k(Z)`, made algebraically closed in `k(X)`. The foliation is the saturation in `T_X` of the derivations of `k(X)` that vanish on `L`. The field `k(X)` gives the foliation by points, and the field `k` gives the foliation `T_X`. -/
structure AlgIntFoliation (X : NormalVariety k) where
  /-- The field of rational first integrals. -/
  L : IntermediateField k (FF X)
  isAlgClosed : ∀ x : FF X, IsAlgebraic L x → x ∈ L

namespace AlgIntFoliation

variable (F : AlgIntFoliation X)

/-- The rank of the foliation: the dimension of `Ω_{k(X)/L}` over `k(X)`. In characteristic zero this is the transcendence degree of `k(X)` over `L`. -/
noncomputable def rank : ℕ := Module.finrank (FF X) (KaehlerDifferential F.L (FF X))

/-- The rational sections of `(det ℱ)^∨`: the top exterior power `⋀^r Ω_{k(X)/L}`, where `r` is the rank. -/
abbrev Form : Type u := ↥(⋀[FF X]^F.rank (KaehlerDifferential F.L (FF X)))

/-- The lattice of the sections of `(det ℱ)^∨` that are regular on a subring `O` of `k(X)`: the additive group generated by the forms `g • da₁ ∧ ... ∧ daᵣ` with `g` and the `aᵢ` in `O`, where `d` is the derivation of `k(X)` over `L`. When `O` is the local ring of a prime divisor, this is the stalk of `(det ℱ)^∨`. -/
noncomputable def formLattice (O : Subring (FF X)) : AddSubgroup F.Form :=
  AddSubgroup.closure {ω | ∃ g ∈ O, ∃ a : Fin F.rank → FF X, (∀ i, a i ∈ O) ∧
    ω = g • exteriorPower.ιMulti (FF X) F.rank (fun i => KaehlerDifferential.D F.L (FF X) (a i))}

/-- `D` is the divisor of the nonzero form `ω`: for each prime divisor `P` and each nonzero `g`, the form `g • ω` is regular at `P` if and only if `ord_P g ≥ -D P`. -/
def IsDivOfForm (D : Divisor ℤ X) (ω : F.Form) : Prop :=
  ω ≠ 0 ∧ ∀ P : PrimeDivisor X, ∀ g : FF X, g ≠ 0 →
    (g • ω ∈ F.formLattice (stalkSubring P.1) ↔ -D P ≤ ordAt g P)

/-- The order of the form `ω` along the valuation `v` is `m`: for each nonzero `g`, the form `g • ω` is regular on the valuation ring if and only if `v g ≤ exp m`, that is `ord_v g ≥ -m`. -/
def FormOrd (v : Valuation (FF X) VZ) (ω : F.Form) (m : ℤ) : Prop :=
  ∀ g : FF X, g ≠ 0 → (g • ω ∈ F.formLattice v.integer ↔ v g ≤ WithZero.exp m)

end AlgIntFoliation

/-- A canonical divisor `K_ℱ` of the foliation `F` (LMX25 Definition 2.6): the divisor of a nonzero rational section of `(det ℱ)^∨`, so that `𝒪_X(-K_ℱ) ≅ det ℱ`. -/
structure FoliationCanonicalDivisor (F : AlgIntFoliation X) where
  /-- The divisor. -/
  K : Divisor ℤ X
  /-- The form. -/
  ω : F.Form
  isDiv : F.IsDivOfForm K ω

/-! ## Foliated triples and their singularities -/

/-- A foliated triple `(X, ℱ, B)` (LMX25 Definition 2.8): an algebraically integrable foliation `ℱ` with a canonical divisor `K_ℱ`, an effective `ℝ`-divisor `B`, and `K_ℱ + B` is `ℝ`-Cartier. -/
structure FoliatedPair (X : NormalVariety k) where
  /-- The foliation. -/
  F : AlgIntFoliation X
  /-- The canonical divisor of the foliation. -/
  K : FoliationCanonicalDivisor F
  /-- The boundary. -/
  B : Divisor ℝ X
  nonneg : 0 ≤ B
  rCartier : IsRCartier (K.K.toReal + B)

/-- The divisor `K_ℱ + B`. -/
noncomputable def FoliatedPair.KFB (P : FoliatedPair X) : Divisor ℝ X := P.K.K.toReal + P.B

/-- `A` is `1 + a(E, ℱ, B)`, where `a(E, ℱ, B)` is the discrepancy of LMX25 Definition 2.9 of the divisor `E` of the valuation `v`. Near the centre `x` of `v`, write `K_ℱ + B = Σ rᵢ div(hᵢ)`. Then `A = 1 + ord_v(ω) - Σ rᵢ ord_v(hᵢ)`, where `ω` is the form of `K_ℱ`. On a model `f : Y → X` where `E` is a divisor, `ord_v(ω)` is the coefficient of `E` in `K_{ℱ_Y}`, and `Σ rᵢ ord_v(hᵢ)` is the coefficient of `E` in `f^*(K_ℱ + B)`. So `A = 1 - mult_E B_Y`. For a prime divisor `P` of `X` it is `1 - B P`. -/
def FoliatedLogDiscrepancyIs (P : FoliatedPair X) (v : Valuation (FF X) VZ) (A : ℝ) : Prop :=
  ∃ x, IsCentre v x ∧ ∃ U : X.toScheme.Opens, x ∈ U ∧
  ∃ (N : ℕ) (r : Fin N → ℝ) (h : Fin N → FF X) (e : Fin N → ℤ) (m : ℤ),
    (∀ i, v (h i) = WithZero.exp (-(e i))) ∧ P.F.FormOrd v P.K.ω m ∧
    (∀ Q : PrimeDivisor X, Q.1 ∈ U → P.KFB Q = ∑ i, r i * (ordAt (h i) Q : ℝ)) ∧
    A = 1 + m - ∑ i, r i * (e i : ℝ)

/-- The foliated triple is lc (LMX25 Definition 2.9): the coefficients of `B` are at most one, and `a(E, ℱ, B) ≥ -1` for each prime divisor `E` over `X`. The condition on the coefficients is the case of the prime divisors of `X`. -/
def IsFoliatedLc (P : FoliatedPair X) : Prop :=
  (∀ Q, P.B Q ≤ 1) ∧ ∀ v, IsDivisorial v → ∀ A, FoliatedLogDiscrepancyIs P v A → 0 ≤ A

/-! ## Models and the steps of the program -/

/-- A foliated triple on a projective normal variety, with the intersection numbers of the variety. These are the models that a program for foliated triples runs through. -/
structure FoliatedModel (k : Type u) [Field k] where
  /-- The variety. -/
  X : NormalVariety k
  /-- The foliated triple. -/
  P : FoliatedPair X
  /-- The intersection numbers. -/
  I : IntersectionData X
  projective : IsProjective X

/-- The step data of a `(K_ℱ + B)`-program from `A` to `B` over a variety `Z` (LMX25 Theorem 1.2 and Definition 2.18): `f` is the birational contraction of a `(K_ℱ + B)`-negative extremal ray, `g` is small, `K_{ℱ_B} + B_B` is ample over `Z`, and `B_B` is the strict transform of `B_A`. The identification `σ` of the function fields is the birational map `A ⇢ B` over `Z`, and the foliation of `B` is the induced foliation: its field is the image of the field of `A`. When `K_{ℱ_Z} + B_Z` is `ℝ`-Cartier, `B = Z` and `g` is the identity: a divisorial contraction. Otherwise `B` is the flip. -/
structure FoliatedStepData (A B : FoliatedModel k) where
  /-- The base of the step. -/
  Z : NormalVariety k
  /-- The contraction of the ray. -/
  f : A.X.toScheme ⟶ Z.toScheme
  /-- The small map from the next model. -/
  g : B.X.toScheme ⟶ Z.toScheme
  over_f : f ≫ Z.str = A.X.str
  over_g : g ≫ Z.str = B.X.str
  contraction_f : IsContraction f
  birational_f : IsBirationalHom f
  extremal : IsExtremalContraction A.I f
  negative : IsRAmpleOver (-A.P.KFB) f
  contraction_g : IsContraction g
  small_g : IsSmallHom g
  positive : IsRAmpleOver B.P.KFB g
  strict : ∀ Q : PrimeDivisor B.X, ∃ P : PrimeDivisor A.X, f.base P.1 = g.base Q.1 ∧ B.P.B Q = A.P.B P
  /-- The birational map `A ⇢ B` on the function fields. -/
  σ : FF B.X ≃ₐ[k] FF A.X
  birMap : IsBirMapOver f g σ
  induced : B.P.F.L = A.P.F.L.map (σ.symm : FF A.X →ₐ[k] FF B.X)

/-- The step data `s` sends the divisor `D` of `A` to the divisor `D'` of `B`: each prime divisor of `B` has the coefficient in `D'` of the prime divisor of `A` with the same image in the base. So `D'` is the strict transform of `D`. -/
def FoliatedStepData.IsStrictTransformOf {A B : FoliatedModel k} (s : FoliatedStepData A B)
    (D : Divisor ℝ A.X) (D' : Divisor ℝ B.X) : Prop :=
  ∀ Q : PrimeDivisor B.X, ∃ P : PrimeDivisor A.X, s.f.base P.1 = s.g.base Q.1 ∧ D' Q = D P

/-- `B` is the result of one step of the `(K_ℱ + B)`-program with scaling of `C` on `A`, and `C'` is the strict transform of `C` on `B`. Let `λ` be the scaling threshold of `C`, the least `t ≥ 0` such that `K_ℱ + B + t C` is nef (LMX25 Lemma 8.1). Then `K_ℱ + B + λ C` is nef, and it is zero on each curve that the contraction contracts. -/
def IsFoliatedScalingStep (A B : FoliatedModel k) (C : Divisor ℝ A.X) (C' : Divisor ℝ B.X) : Prop :=
  ∃ s : FoliatedStepData A B, s.IsStrictTransformOf C C' ∧
    IsNef A.I (A.P.KFB + scalingThreshold A.I A.P.KFB C • C) ∧
    ∀ C₀, IsContracted s.f C₀ → A.I.dot (A.P.KFB + scalingThreshold A.I A.P.KFB C • C) C₀ = 0

/-- A Mori fibre space of the foliated triple (LMX25 Definitions 2.19 and 2.20): a contraction of a `(K_ℱ + B)`-negative extremal ray to a variety of smaller dimension. -/
def IsFoliatedMoriFibreSpace (A : FoliatedModel k) : Prop :=
  ∃ (Z : NormalVariety k) (f : A.X.toScheme ⟶ Z.toScheme), f ≫ Z.str = A.X.str ∧
    IsContraction f ∧ Z.dim < A.X.dim ∧ IsExtremalContraction A.I f ∧ IsRAmpleOver (-A.P.KFB) f

end MinimalModel
