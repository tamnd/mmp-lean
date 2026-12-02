/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.Sarkisov
import MinimalModel.Statements.LinearSystems
import MinimalModel.Statements.LcTrivial

/-!
# The Sarkisov degree and the untwisting links

The vocabulary of the statement S38 (`StrongSarkisov`, in `Models.lean`). It follows Y. He, On the strong Sarkisov program, J. Pure Appl. Algebra 230 (2026), arXiv:2311.08750 v2 (He): the Sarkisov degree (Definition 2.9), pairs with linear systems (Definition 2.4), maximal extractions (Definition 2.13) and the untwisting of Construction 3.1. Hashizume, arXiv:2609.33679 v2, Corollary 1.7, uses the strong Sarkisov program in the sense of He.

## The choices

* The Mori fibre spaces of the program are `ℚ`-factorial and terminal, with boundary zero (He, Convention 2.8; `IsTerminalMFS`).
* The program is for a birational map `Φ : X ⇢ X'` from a Mori fibre space `X → S` to a Mori fibre space `f' : X' → S'`, given by `τ : k(X') ≅ k(X)`. It fixes the very ample complete linear system `ℋ' = |D'|` with `D' = m (-K_{X'} + f'^* A')`, for a positive integer `m` and a very ample divisor `A'` on `S'` (`IsSarkisovPolarization`). He takes `m` sufficiently divisible; this file allows each `m` for which `D'` is a very ample Cartier divisor.
* A linear system on `X` is a set of effective Weil divisors. The total transform `ℋ` of `ℋ'` on `X` is the set of the total transforms `p_* q^* E'` of the members `E'` of `|D'|`, on a common resolution `p : W → X`, `q : W → X'` (`transformLinSys`). The coefficient of `p_* q^* E'` at a prime divisor `P` of `X` is the order along `P` of a local equation of `E'` at the centre of `P` on `X'`, so no resolution is needed (`IsTotalTransform`).
* The log discrepancy of `(X, t ℋ)` at a divisor `E` over `X` is the supremum of `a(E, X, t B)` over the members `B` of `ℋ` (He, Definition 2.4). The supremum is reached at a general member. So `(X, t ℋ)` is canonical when each exceptional divisor has a member `B` with `a(E, X, t B) ≥ 1` (`IsCanonicalLinSys`), and `E` is crepant for `(X, t ℋ)` when the supremum is `1` (`IsCrepantLinSys`).
* The Sarkisov degree is the triple `(μ, c, e)` of He, Definition 2.9 (`sarkisovDegree`): `μ` is the number with `ℋ + μ K ≡ 0` over `S`, `c` is the canonical threshold of `(X, ℋ)`, and `e` is the number of exceptional divisors that are crepant for `(X, c ℋ)`. The relation `ℋ + μ K ∼_ℝ 0` over `S` of He is written as numerical triviality on the curves that `X → S` contracts. For a Mori fibre space with klt singularities the two agree, by the cone theorem (KM98 Theorem 3.7(4)). The threshold `c` is in `EReal`, because it is `+∞` when `ℋ` has no base point; then `e = 0`.
* An untwisting (`IsUntwisting`) is the Sarkisov link of Construction 3.1, when `Φ` is not a square isomorphism (He, Definition 2.10; `IsSquareIso`):
  * Case 1, `c < 1/μ`: a link of type I or II whose divisorial contraction `p : X̃ → X` is a maximal extraction: `X̃` is `ℚ`-factorial and terminal, and the exceptional divisor `E` of `p` is crepant for `(X, c ℋ)` (`IsMaximalExtraction`). The rest of the link is the 2-ray game over `S`, which `p` fixes, as `ρ(X̃/S) = 2`.
  * Case 2, `c ≥ 1/μ`: a link of type III or IV whose contraction `X → T` to the bottom of the diagram contracts the face that He chooses: for a divisor `L` that is zero on the curves that `X → S` contracts and positive on the other curves, `a` is the largest value of `-(K + μ⁻¹ ℋ) · C / (L · C)`, and `X → T` contracts the curves on which `K + μ⁻¹ ℋ + a L` is zero (`IsUntwistingFace`). The rest of the link is the 2-ray game over `T`.
* The links are those of `Sarkisov.lean`. The predicates `IsLinkIFrom` to `IsLinkIVsFrom` are `IsLinkI` to `IsLinkIVs` with a condition on the divisorial contraction or on the contraction to the bottom of the diagram. With the condition `True` they are the links of S36 (`Fidelity/SarkisovDegree.lean`).

Each definition has a body, and the file uses none of the escape hatches of spec 09.2.
-/

universe u

open AlgebraicGeometry CategoryTheory

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

/-! ## Terminal Mori fibre spaces and the polarization -/

/-- A variety with terminal singularities: for a canonical divisor `K`, each exceptional log discrepancy of `(X, 0)` is more than one. -/
def IsTerminalVariety (X : NormalVariety k) : Prop :=
  ∃ K : CanonicalDivisor X, ∀ v, IsDivisorial v → IsExceptional v → ∀ A,
    LogDiscrepancyOfIs K 0 v A → 1 < A

/-- A Mori fibre space of the Sarkisov program (He, Convention 2.8): the boundary is zero and `X` has terminal singularities. It is `ℚ`-factorial, as each `MoriFibreSpace` is. -/
def IsTerminalMFS (M : MoriFibreSpace k) : Prop :=
  M.A.P.Δ = 0 ∧ IsTerminal M.A.P

/-- `D'` gives the linear system `ℋ' = |D'|` of the Sarkisov program on the Mori fibre space `f' : X' → S'` (He, Definition 2.9): `D' = m (-K_{X'} + f'^* A')` for a positive integer `m` and a very ample Cartier divisor `A'` on `S'`, and `D'` is very ample. Here `ρ` is the pullback of the functions along `f'`. -/
def IsSarkisovPolarization (N : MoriFibreSpace k) (D' : Divisor ℤ N.A.X) : Prop :=
  ∃ (m : ℕ) (A' : Divisor ℤ N.S) (ρ : FF N.S →ₐ[k] FF N.A.X) (G : Divisor ℤ N.A.X), 0 < m ∧
    IsVeryAmpleOver A' N.S.str ∧ IsFunctionPullback N.φ ρ ∧ IsCartierPullbackAlong N.φ ρ A' G ∧
    D' = (m : ℤ) • (G - N.A.P.K.K) ∧ IsVeryAmpleOver D' N.A.X.str

/-! ## The total transform of a linear system -/

/-- `B` on `X` is the total transform `p_* q^* E'` of the Cartier divisor `E'` on `X'`, along the birational map `X ⇢ X'` given by `σ : k(X') ≅ k(X)`, where `p : W → X` and `q : W → X'` is a common resolution (He, Definition 2.9). For each prime divisor `P` of `X`, with valuation `v`, the coefficient `B P` is the order `v(h)` of a local equation `h` of `E'` near the centre of `v` on `X'`. -/
def IsTotalTransform {X' : NormalVariety k} (σ : FF X' ≃ₐ[k] FF X) (E' : Divisor ℤ X')
    (B : Divisor ℤ X) : Prop :=
  IsCartier E' ∧ ∀ (P : PrimeDivisor X) (v : Valuation (FF X) VZ), IsDivisorial v → IsCentre v P.1 →
    ∃ x' : X'.toScheme, IsCentre (X := X') (v.comap σ.toRingHom) x' ∧
      ∃ (U : X'.toScheme.Opens) (h : FF X'), x' ∈ U ∧ IsDivOn E' h U ∧
        v (σ h) = WithZero.exp (-(B P))

/-- The total transform `ℋ` on `X` of the complete linear system `|D'|` on `X'` (He, Definition 2.9): the total transforms of the members of `|D'|`. It may not be a complete linear system. -/
def transformLinSys {X' : NormalVariety k} (σ : FF X' ≃ₐ[k] FF X) (D' : Divisor ℤ X') :
    Set (Divisor ℤ X) :=
  {B | ∃ (φ : FF X') (E' : Divisor ℤ X'), IsLinSysMember D' φ E' ∧ IsTotalTransform σ E' B}

/-! ## Pairs with linear systems -/

/-- The pair `(X, t ℋ)` is canonical (He, Definition 2.4). For each exceptional divisorial valuation `v`, the log discrepancy `a(v, X, t ℋ)` is the supremum of `a(v, X, t B)` over the members `B` of `ℋ`, and it is at least one. The supremum is reached at a general member, so this asks for one member `B` with `a(v, X, t B) ≥ 1`. -/
def IsCanonicalLinSys (K : CanonicalDivisor X) (H : Set (Divisor ℤ X)) (t : ℝ) : Prop :=
  ∀ v, IsDivisorial v → IsExceptional v →
    ∃ B ∈ H, ∃ A, LogDiscrepancyOfIs K (t • B.toReal) v A ∧ 1 ≤ A

/-- The canonical threshold of `(X, ℋ)` (He, Definition 2.9(2)): the supremum of the `t ≥ 0` such that `(X, t ℋ)` is canonical. It is `⊤` when `ℋ` has no base point. -/
noncomputable def canonicalThreshold (K : CanonicalDivisor X) (H : Set (Divisor ℤ X)) : EReal :=
  sSup {t : EReal | ∃ s : ℝ, t = s ∧ 0 ≤ s ∧ IsCanonicalLinSys K H s}

/-- The divisorial valuation `v` is crepant for `(X, t ℋ)`: the log discrepancy `a(v, X, t ℋ)`, the supremum of `a(v, X, t B)` over the members `B` of `ℋ`, is one. -/
def IsCrepantLinSys (K : CanonicalDivisor X) (H : Set (Divisor ℤ X)) (t : ℝ)
    (v : Valuation (FF X) VZ) : Prop :=
  (∃ B ∈ H, LogDiscrepancyOfIs K (t • B.toReal) v 1) ∧
    ∀ B ∈ H, ∀ A, LogDiscrepancyOfIs K (t • B.toReal) v A → A ≤ 1

/-- The number of exceptional divisors over `X` that are crepant for `(X, t ℋ)` (He, Definition 2.9(3)). A divisorial valuation is normalized, so each divisor over `X` is one valuation. -/
noncomputable def crepantCount (K : CanonicalDivisor X) (H : Set (Divisor ℤ X)) (t : ℝ) : ℕ :=
  Set.ncard {v : Valuation (FF X) VZ | IsDivisorial v ∧ IsExceptional v ∧ IsCrepantLinSys K H t v}

/-! ## The Sarkisov degree -/

/-- The number `μ` of the Sarkisov degree (He, Definition 2.9(1)): the positive number with `ℋ + μ K ≡ 0` over `S`, where `ℋ` is a linear system on the Mori fibre space `X → S`. The members of `ℋ` are linearly equivalent, so one member gives `μ`. -/
noncomputable def sarkisovMu (M : MoriFibreSpace k) (H : Set (Divisor ℤ M.A.X)) : ℝ :=
  sInf {μ : ℝ | 0 < μ ∧ ∃ B ∈ H, ∀ C, IsContracted M.φ C →
    M.A.I.dot (B.toReal + μ • M.A.P.K.K.toReal) C = 0}

/-- A Sarkisov degree `(μ, c, e)` (He, Definition 2.9). -/
structure SarkisovDegree where
  /-- The number `μ` with `ℋ + μ K ≡ 0` over the base. -/
  μ : ℝ
  /-- The canonical threshold of `(X, ℋ)`. -/
  c : EReal
  /-- The number of crepant exceptional divisors of `(X, c ℋ)`. -/
  e : ℕ

/-- The order of the Sarkisov degrees (He, Definition 2.9): `d < d'` when `μ < μ'`, or `μ = μ'` and `c > c'`, or `μ = μ'`, `c = c'` and `e < e'`. -/
def SarkisovDegree.Lt (d d' : SarkisovDegree) : Prop :=
  d.μ < d'.μ ∨ (d.μ = d'.μ ∧ d'.c < d.c) ∨ (d.μ = d'.μ ∧ d.c = d'.c ∧ d.e < d'.e)

open Classical in
/-- The Sarkisov degree `deg(Φ, ℋ')` (He, Definition 2.9) of the birational map `Φ : X ⇢ X'` from the Mori fibre space `M` to the Mori fibre space `N`, given by `τ : k(X') ≅ k(X)`, with respect to `ℋ' = |D'|`. Here `ℋ` is the total transform of `|D'|` on `X`. When the canonical threshold is `⊤`, there is no crepant divisor to count and `e = 0`. -/
noncomputable def sarkisovDegree (M N : MoriFibreSpace k) (τ : FF N.A.X ≃ₐ[k] FF M.A.X)
    (D' : Divisor ℤ N.A.X) : SarkisovDegree :=
  ⟨sarkisovMu M (transformLinSys τ D'), canonicalThreshold M.A.P.K (transformLinSys τ D'),
    if canonicalThreshold M.A.P.K (transformLinSys τ D') = ⊤ then 0 else
      crepantCount M.A.P.K (transformLinSys τ D')
        (canonicalThreshold M.A.P.K (transformLinSys τ D')).toReal⟩

/-! ## Square isomorphisms -/

/-- The birational map `X ⇢ Y` given by `σ : k(Y) ≅ k(X)`, from the Mori fibre space `φ : X → S` to `ψ : Y → T`, is a square isomorphism (He, Definition 2.10): there are isomorphisms `ξ : X ≅ Y` and `η : S ≅ T` over `k` with `ψ ∘ ξ = η ∘ φ`, and `σ` is the pullback along `ξ`. -/
def IsSquareIso (M N : MoriFibreSpace k) (σ : FF N.A.X ≃ₐ[k] FF M.A.X) : Prop :=
  ∃ (ξ : M.A.X.toScheme ≅ N.A.X.toScheme) (η : M.S.toScheme ≅ N.S.toScheme),
    ξ.hom ≫ N.A.X.str = M.A.X.str ∧ η.hom ≫ N.S.str = M.S.str ∧ M.φ ≫ η.hom = ξ.hom ≫ N.φ ∧
      IsFieldPullback ξ.hom σ

/-! ## Links with a condition

The links of `Sarkisov.lean`, with a condition `E` on the divisorial contraction `p : X' → X` (types I and II) or on the contraction `X → T` to the bottom of the diagram (types III and IV). -/

/-- A link of type I (`IsLinkI`) whose divisorial contraction `p : X' → X`, with `τ : k(X) ≅ k(X')`, satisfies `E`. -/
def IsLinkIFrom (M N : MoriFibreSpace k) (σ : FF N.A.X ≃ₐ[k] FF M.A.X)
    (E : (X' : NormalVariety k) → (X'.toScheme ⟶ M.A.X.toScheme) → (FF M.A.X ≃ₐ[k] FF X') → Prop) :
    Prop :=
  ∃ (X' : NormalVariety k) (Ξ : Pair X') (p : X'.toScheme ⟶ M.A.X.toScheme) (τ : FF M.A.X ≃ₐ[k] FF X')
    (t : N.S.toScheme ⟶ M.S.toScheme) (σ' : FF N.A.X ≃ₐ[k] FF X'),
    (IsQFactorial X' ∧ IsQFactorial M.S ∧ IsQFactorial N.S ∧ IsDivisorialContr p ∧
    IsFieldPullback p τ ∧ IsExtremalContr t ∧ IsKlt Ξ ∧ IsNumTrivialOver Ξ (p ≫ M.φ) ∧
    FlopChain M.S X' Ξ (p ≫ M.φ) N.A.X (N.φ ≫ t) σ' ∧ σ = σ'.trans τ.symm) ∧ E X' p τ

/-- A link of type II (`IsLinkII`) whose divisorial contraction `p : X' → X`, with `τ : k(X) ≅ k(X')`, satisfies `E`. -/
def IsLinkIIFrom (M N : MoriFibreSpace k) (σ : FF N.A.X ≃ₐ[k] FF M.A.X)
    (E : (X' : NormalVariety k) → (X'.toScheme ⟶ M.A.X.toScheme) → (FF M.A.X ≃ₐ[k] FF X') → Prop) :
    Prop :=
  ∃ (X' : NormalVariety k) (Ξ : Pair X') (p : X'.toScheme ⟶ M.A.X.toScheme) (τ : FF M.A.X ≃ₐ[k] FF X')
    (Y' : NormalVariety k) (q : Y'.toScheme ⟶ N.A.X.toScheme) (τ' : FF N.A.X ≃ₐ[k] FF Y')
    (ι : M.S.toScheme ≅ N.S.toScheme) (σ' : FF Y' ≃ₐ[k] FF X'),
    (IsQFactorial X' ∧ IsQFactorial Y' ∧ IsQFactorial M.S ∧ ι.hom ≫ N.S.str = M.S.str ∧
    IsDivisorialContr p ∧ IsFieldPullback p τ ∧ IsDivisorialContr q ∧ IsFieldPullback q τ' ∧
    IsKlt Ξ ∧ IsNumTrivialOver Ξ (p ≫ M.φ) ∧
    FlopChain M.S X' Ξ (p ≫ M.φ) Y' (q ≫ N.φ ≫ ι.inv) σ' ∧ σ = τ'.trans (σ'.trans τ.symm)) ∧
    E X' p τ

/-- A link of type III (`IsLinkIII`) whose contraction `X → T` to the bottom of the diagram satisfies `E`. -/
def IsLinkIIIFrom (M N : MoriFibreSpace k) (σ : FF N.A.X ≃ₐ[k] FF M.A.X)
    (E : (T : NormalVariety k) → (M.A.X.toScheme ⟶ T.toScheme) → Prop) : Prop :=
  ∃ (Ξ : Pair M.A.X) (s : M.S.toScheme ⟶ N.S.toScheme) (Y' : NormalVariety k)
    (q : Y'.toScheme ⟶ N.A.X.toScheme) (τ' : FF N.A.X ≃ₐ[k] FF Y') (σ' : FF Y' ≃ₐ[k] FF M.A.X),
    (IsQFactorial Y' ∧ IsQFactorial M.S ∧ IsQFactorial N.S ∧ IsExtremalContr s ∧
    IsDivisorialContr q ∧ IsFieldPullback q τ' ∧ IsKlt Ξ ∧ IsNumTrivialOver Ξ (M.φ ≫ s) ∧
    FlopChain N.S M.A.X Ξ (M.φ ≫ s) Y' (q ≫ N.φ) σ' ∧ σ = τ'.trans σ') ∧ E N.S (M.φ ≫ s)

/-- A link of type IVm (`IsLinkIVm`) whose contraction `X → R` to the bottom of the diagram satisfies `E`. -/
def IsLinkIVmFrom (M N : MoriFibreSpace k) (σ : FF N.A.X ≃ₐ[k] FF M.A.X)
    (E : (T : NormalVariety k) → (M.A.X.toScheme ⟶ T.toScheme) → Prop) : Prop :=
  ∃ (R : NormalVariety k) (Ξ : Pair M.A.X) (s : M.S.toScheme ⟶ R.toScheme) (t : N.S.toScheme ⟶ R.toScheme),
    (IsQFactorial M.S ∧ IsQFactorial N.S ∧ IsQFactorial R ∧ IsExtremalContr s ∧ IsExtremalContr t ∧
    R.dim < M.S.dim ∧ R.dim < N.S.dim ∧ IsKlt Ξ ∧ IsNumTrivialOver Ξ (M.φ ≫ s) ∧
    FlopChain R M.A.X Ξ (M.φ ≫ s) N.A.X (N.φ ≫ t) σ) ∧ E R (M.φ ≫ s)

/-- A link of type IVs (`IsLinkIVs`) whose contraction `X → R` to the bottom of the diagram satisfies `E`. -/
def IsLinkIVsFrom (M N : MoriFibreSpace k) (σ : FF N.A.X ≃ₐ[k] FF M.A.X)
    (E : (T : NormalVariety k) → (M.A.X.toScheme ⟶ T.toScheme) → Prop) : Prop :=
  ∃ (R : NormalVariety k) (Ξ : Pair M.A.X) (s : M.S.toScheme ⟶ R.toScheme) (t : N.S.toScheme ⟶ R.toScheme),
    (IsQFactorial M.S ∧ IsQFactorial N.S ∧ ¬ IsQFactorial R ∧ IsExtremalContr s ∧ IsExtremalContr t ∧
    IsSmallHom s ∧ IsSmallHom t ∧ IsKlt Ξ ∧ IsNumTrivialOver Ξ (M.φ ≫ s) ∧
    FlopChain R M.A.X Ξ (M.φ ≫ s) N.A.X (N.φ ≫ t) σ) ∧ E R (M.φ ≫ s)

/-! ## Untwisting -/

/-- `p : X' → X`, with `τ : k(X) ≅ k(X')`, is a maximal extraction of `(X, c ℋ)` (He, Definition 2.13): `X'` is terminal, and the exceptional divisor of the divisorial contraction `p` is crepant for `(X, c ℋ)`. The link that contains `p` asks that `X'` is `ℚ`-factorial and that `p` is a divisorial contraction. -/
def IsMaximalExtraction (K : CanonicalDivisor X) (H : Set (Divisor ℤ X)) (c : ℝ) (X' : NormalVariety k)
    (p : X'.toScheme ⟶ X.toScheme) (τ : FF X ≃ₐ[k] FF X') : Prop :=
  IsTerminalVariety X' ∧ ∀ E : PrimeDivisor X', Order.coheight (p.base E.1) ≠ 1 →
    ∀ w : Valuation (FF X') VZ, IsDivisorial w → IsCentre w E.1 →
      IsCrepantLinSys K H c (w.comap τ.toRingHom)

/-- The contraction `g : X → T` contracts the face of Construction 3.1, Case 2 (He), for the linear system `ℋ` on the Mori fibre space `φ : X → S` with the number `μ`. There are a member `B` of `ℋ` and an `ℝ`-Cartier divisor `L` that is zero on the curves that `φ` contracts and positive on the other curves, a supporting hyperplane of the ray of `φ`. With `D = K + μ⁻¹ B`, the number `a` is the largest value of `-(D · C) / (L · C)` on the curves that `φ` does not contract, and `a > 0`, so `D` is not nef. Then `g` contracts exactly the curves on which `D + a L` is zero. -/
def IsUntwistingFace (M : MoriFibreSpace k) (H : Set (Divisor ℤ M.A.X)) (μ : ℝ) (T : NormalVariety k)
    (g : M.A.X.toScheme ⟶ T.toScheme) : Prop :=
  ∃ B ∈ H, ∃ L : Divisor ℝ M.A.X, IsRCartier L ∧ (∀ C, IsContracted M.φ C → M.A.I.dot L C = 0) ∧
    (∀ C, ¬ IsContracted M.φ C → 0 < M.A.I.dot L C) ∧
    0 < sSup {r : ℝ | ∃ C, ¬ IsContracted M.φ C ∧
      r = -M.A.I.dot (M.A.P.K.K.toReal + μ⁻¹ • B.toReal) C / M.A.I.dot L C} ∧
    ∀ C, IsContracted g C ↔ M.A.I.dot (M.A.P.K.K.toReal + μ⁻¹ • B.toReal +
      sSup {r : ℝ | ∃ C, ¬ IsContracted M.φ C ∧
        r = -M.A.I.dot (M.A.P.K.K.toReal + μ⁻¹ • B.toReal) C / M.A.I.dot L C} • L) C = 0

/-- The link `σ : k(M') ≅ k(M)` from `M` to the terminal Mori fibre space `M'` is an untwisting of the birational map `Φ : X ⇢ X'` from `M` to `N`, given by `τ : k(X') ≅ k(X)`, with respect to `ℋ' = |D'|` (He, Construction 3.1). The map `Φ` is not a square isomorphism. With `ℋ` the total transform of `ℋ'` on `X`, `μ` and `c` of the Sarkisov degree:
* Case 1, `c < 1/μ`: the link is of type I or II, and its divisorial contraction is a maximal extraction of `(X, c ℋ)`;
* Case 2, `c ≥ 1/μ`: the link is of type III, IVm or IVs, and its contraction to the bottom of the diagram contracts the face of `IsUntwistingFace`. -/
def IsUntwisting (N : MoriFibreSpace k) (D' : Divisor ℤ N.A.X) (M M' : MoriFibreSpace k)
    (τ : FF N.A.X ≃ₐ[k] FF M.A.X) (σ : FF M'.A.X ≃ₐ[k] FF M.A.X) : Prop :=
  IsTerminalMFS M' ∧ ¬ IsSquareIso M N τ ∧
    ((canonicalThreshold M.A.P.K (transformLinSys τ D') <
        (((sarkisovMu M (transformLinSys τ D'))⁻¹ : ℝ) : EReal) ∧
      (IsLinkIFrom M M' σ (IsMaximalExtraction M.A.P.K (transformLinSys τ D')
          (canonicalThreshold M.A.P.K (transformLinSys τ D')).toReal) ∨
        IsLinkIIFrom M M' σ (IsMaximalExtraction M.A.P.K (transformLinSys τ D')
          (canonicalThreshold M.A.P.K (transformLinSys τ D')).toReal))) ∨
    ((((sarkisovMu M (transformLinSys τ D'))⁻¹ : ℝ) : EReal) ≤
        canonicalThreshold M.A.P.K (transformLinSys τ D') ∧
      (IsLinkIIIFrom M M' σ (IsUntwistingFace M (transformLinSys τ D') (sarkisovMu M (transformLinSys τ D'))) ∨
        IsLinkIVmFrom M M' σ (IsUntwistingFace M (transformLinSys τ D') (sarkisovMu M (transformLinSys τ D'))) ∨
        IsLinkIVsFrom M M' σ (IsUntwistingFace M (transformLinSys τ D') (sarkisovMu M (transformLinSys τ D'))))))

end MinimalModel
