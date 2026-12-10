/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.Curves
import MinimalModel.Statements.Termination

/-!
# Tier T8: known results on termination, and the flips of generalized pairs

The statements of the rows T8-02, T8-04, T8-05, T8-08 and T8-12 of spec 07.9:

* `BirkarTermination` (T8-02): the ACC for lc thresholds and special termination give the termination of flips for lc pairs of nonnegative Kodaira dimension (Birkar, math/0502116, Theorem 1.2);
* `CanonicalFourfoldTermination` (T8-04): the termination of 4-fold canonical flips (Fujino, math/0301154, Theorem 2, after Kawamata, Matsuda and Matsuki for terminal 4-folds);
* `AHKTermination` (T8-05): the termination of 4-fold klt flips when `-(K + Δ)` is numerically effective in the sense of an effective divisor (Alexeev, Hacon and Kawamata, math/0605137, Theorem 3.2);
* `GeneralTypeMldFinite` and `GeneralTypeBoundedFibres` (T8-08): finitely many mlds and Cartier indices, and bounded fibres, in a program of general type (Han, Qi and Zhuang, arXiv:2506.20183, Theorems 1.1 and 1.2);
* `HaconLiuFlips` (T8-12): the flips of `ℚ`-factorial NQC generalized lc pairs (Hacon and Liu, arXiv:2105.13590, Theorem 1.2). The generalized pairs are those of `GeneralizedPairs.lean`.

The helper definitions `ACCLctFinite`, `Pair.nonKltLocus`, `LcSpecialTermination` and `NefPart.IsNQC` are the vocabulary of these statements. They are definitions, not claims.

Each definition has a body, and the file uses none of the escape hatches of spec 09.2.
-/

universe u

namespace MinimalModel

open AlgebraicGeometry CategoryTheory

variable (k : Type u) [Field k]

/-- The ACC for lc thresholds in dimension `d` in the form of Birkar (math/0502116, Conjecture 1.4). Fix a set `Γ ⊆ [0, 1]` that satisfies the DCC and a finite set `S ⊆ ℝ`. Take the thresholds `lct(M, X, B)`, where `(X, B)` is an lc pair of dimension `d` with coefficients in `Γ`, and `M` is an effective `ℝ`-Cartier divisor with coefficients in `S`. The set of these thresholds satisfies the ACC. The coefficient of a prime divisor outside the support is `0`. The statement is for each `Γ` and each `S`, so it covers the sets with `0` added. This is `ACCLct` in dimension `d`, with a finite set of coefficients for `M`. -/
def ACCLctFinite [IsAlgClosed k] [CharZero k] (d : ℕ) : Prop :=
  ∀ Γ S : Set ℝ, Γ ⊆ Set.Icc 0 1 → Γ.IsWF → S.Finite →
    ∀ a : ℕ → ℝ, (∀ i, ∃ (X : NormalVariety k) (P : Pair X) (M : Divisor ℝ X), X.dim = d ∧
      IsLc P ∧ P.Δ.CoeffsIn Γ ∧ 0 ≤ M ∧ IsRCartier M ∧ M.CoeffsIn S ∧ lct P M = a i) →
    ¬ StrictMono a

/-- The non-klt locus `LCS(X, Δ)` of a pair: the points in the closure of the centre of a divisorial valuation with log discrepancy at most `0`. These centres include the prime divisors of `X` with coefficient at least one in `Δ`. -/
def Pair.nonKltLocus {k : Type u} [Field k] {X : NormalVariety k} (P : Pair X) : Set X.toScheme :=
  {y | ∃ v : Valuation (FF X) VZ, IsDivisorial v ∧ ∃ (x : X.toScheme) (A : ℝ), IsCentre v x ∧
    LogDiscrepancyIs P v A ∧ A ≤ 0 ∧ x ⤳ y}

/-- Special termination for lc pairs of dimension `d` in the form of Birkar (math/0502116, Conjecture 1.5). Let `(X₁, B₁) ⇢ (X₂, B₂) ⇢ ...` be a sequence of flips from a projective lc pair of dimension `d`. Then, from some step on, the flipping locus does not meet the non-klt locus `LCS(Xᵢ, Bᵢ)`. Here this is said with the step data: from some step on, some step data of the flip is an isomorphism near `LCS(Xᵢ, Bᵢ)` (`MMPStepData.IsIsoNear`). For a flip the two forms agree: the flipping locus is the preimage of its image in the base, and the flip is an isomorphism over the complement of this image. -/
def LcSpecialTermination [IsAlgClosed k] [CharZero k] (d : ℕ) : Prop :=
  ∀ model : ℕ → PairModel k, (model 0).X.dim = d → IsLc (model 0).P →
    (∀ i, IsFlip (model i) (model (i + 1))) →
    ∃ N : ℕ, ∀ i, N ≤ i → ∃ s : MMPStepData (model i) (model (i + 1)),
      IsSmallHom s.f ∧ s.IsIsoNear (model i).P.nonKltLocus

/-- T8-02, the termination of flips for lc pairs of nonnegative Kodaira dimension from the ACC for lc thresholds and special termination (Birkar, ACC for log canonical thresholds and termination of log flips, math/0502116, Theorem 1.2). Assume the ACC for lc thresholds in dimension `d` (`ACCLctFinite`) and special termination in dimension `d` (`LcSpecialTermination`). Let `(X, Δ)` be a projective lc pair of dimension `d` with `κ(K + Δ) ≥ 0`, that is, `K + Δ` is `ℝ`-linearly equivalent to an effective divisor. Then each sequence of `(K + Δ)`-flips from `(X, Δ)` is finite.

What the Lean form changes:
* Birkar states the theorem for flips over a base `Z`. Here the pairs are projective, as `PairModel` asks, and the flips are over `Spec k`, in the hypothesis of special termination and in the conclusion. The proof applies special termination to the given sequence of flips and to sequences on the same varieties with other boundaries. The `reader` role checks that the projective form of special termination is enough before F5.
* `k` is algebraically closed of characteristic zero; the ACC of the source is stated in characteristic zero. -/
def BirkarTermination [IsAlgClosed k] [CharZero k] (d : ℕ) : Prop :=
  ACCLctFinite k d → LcSpecialTermination k d →
    ∀ A : PairModel k, A.X.dim = d → IsLc A.P → IsREffective A.P.KΔ → ¬ HasInfiniteFlips A

/-- T8-04, the termination of 4-fold canonical flips (Fujino, Termination of 4-fold canonical flips, Publ. RIMS 40 (2004), math/0301154, Theorem 2; Kawamata, Matsuda and Matsuki 1987, Theorem 5-1-15, for terminal 4-folds). Let `X` be a normal projective 4-fold and `Δ` an effective `ℚ`-divisor such that `(X, Δ)` is canonical. Then each sequence of `(K + Δ)`-flips from `(X, Δ)` is finite. The source asks for no `ℚ`-factoriality. -/
def CanonicalFourfoldTermination [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ A : PairModel k, A.X.dim = 4 → IsCanonical A.P → A.P.IsRationalBoundary → ¬ HasInfiniteFlips A

/-- T8-05, the termination of 4-fold klt flips with `-(K + Δ)` numerically effective in the sense of an effective divisor (Alexeev, Hacon and Kawamata, Termination of (many) 4-dimensional log flips, Invent. Math. 168 (2007), math/0605137, Theorem 3.2, with the base `Z` a point). Let `(X, Δ)` be a projective klt pair of dimension 4 such that `-(K + Δ) ≡ E` for an effective `ℝ`-Cartier divisor `E`. Then each sequence of `(K + Δ)`-flips from `(X, Δ)` is finite. The source states the theorem for flips over a base `Z`, with `-(K + Δ) ≡ E` over `Z`. This statement is the case where `Z` is a point. -/
def AHKTermination [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ A : PairModel k, A.X.dim = 4 → IsKlt A.P →
    (∃ E : Divisor ℝ A.X, 0 ≤ E ∧ NumEquiv A.I (-A.P.KΔ) E) → ¬ HasInfiniteFlips A

/-- T8-08, finitely many mlds and bounded Cartier indices in a program of general type (Han, Qi and Zhuang, arXiv:2506.20183, Theorem 1.1, also Theorem 3.1). Let `(X, Δ)` be a projective `ℚ`-factorial klt pair such that `K + Δ` or `Δ` is big. Then there are a positive integer `r` and a finite set `S` of real numbers such that for each model `(Y, Δ_Y)` of each program from `(X, Δ)`:
1. the Cartier index of each Weil divisor on `Y` is at most `r`: some multiple `m D` with `1 ≤ m ≤ r` is Cartier;
2. for each point `y` of `Y`, closed or not, `mld(y, Y, Δ_Y) ∈ S`.

The models of a program are the models `0` to `len`. The source asks that `S` consists of positive numbers. Here `S` is only finite: at the generic point of `Y` no divisorial valuation has its centre, and `mld` of this file is `0` there. At the other points the mld of a klt pair is positive. -/
def GeneralTypeMldFinite [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ A : PairModel k, IsQFactorial A.X → IsKlt A.P → IsBig A.P.KΔ ∨ IsBig A.P.Δ →
    ∃ (r : ℕ) (S : Set ℝ), 0 < r ∧ S.Finite ∧ ∀ (p : Program A) (i : ℕ), (i : ℕ∞) ≤ p.len →
      (∀ D : Divisor ℤ (p.model i).X, ∃ m : ℕ, 0 < m ∧ m ≤ r ∧ IsCartier ((m : ℤ) • D)) ∧
      ∀ y : (p.model i).X.toScheme, ∃ a ∈ S, mld (p.model i).P y = (a : WithBot ℝ)

/-- T8-08, bounded fibres in a program of general type (Han, Qi and Zhuang, arXiv:2506.20183, Theorem 1.2, also Theorem 4.1). Let `(X, Δ)` be a projective `ℚ`-factorial klt pair such that `K + Δ` or `Δ` is big. Then there is a family `W → B` over a base `B` of finite type over `k` such that, in each program from `(X, Δ)`, each fibre of the extremal contraction `f` and of the flip `g` of each step over a closed point is isomorphic over `k` to the fibre `W_b` over a closed point `b` of `B`.

What the Lean form changes:
* The source asks that `W → B` is projective. Mathlib has no projective morphisms of general schemes, so this statement asks that `W → B` is proper. This makes the statement weaker than the source.
* The fibres are taken over the closed points of the base of the step. The step data of a step of a program is any data of the step (`MMPStepData`). For a divisorial contraction `g` is an isomorphism, and its fibres are points.
* The isomorphism of fibres is over `k`: it commutes with the maps of the fibres to `Spec k`. -/
def GeneralTypeBoundedFibres [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ A : PairModel k, IsQFactorial A.X → IsKlt A.P → IsBig A.P.KΔ ∨ IsBig A.P.Δ →
    ∃ (B W : Scheme.{u}) (sB : B ⟶ Spec (CommRingCat.of k)) (π : W ⟶ B),
      LocallyOfFiniteType sB ∧ CompactSpace B ∧ IsProper π ∧
      ∀ (p : Program A) (i : ℕ), (i : ℕ∞) < p.len →
        ∀ (s : MMPStepData (p.model i) (p.model (i + 1))) (z : s.Z.toScheme),
          IsClosed ({z} : Set s.Z.toScheme) →
          (∃ (b : B) (e : s.f.fiber z ≅ π.fiber b), IsClosed ({b} : Set B) ∧
            e.hom ≫ π.fiberι b ≫ π ≫ sB = s.f.fiberι z ≫ (p.model i).X.str) ∧
          (∃ (b : B) (e : s.g.fiber z ≅ π.fiber b), IsClosed ({b} : Set B) ∧
            e.hom ≫ π.fiberι b ≫ π ≫ sB = s.g.fiberι z ≫ (p.model (i + 1)).X.str)

/-- The nef part `M` is NQC (Hacon and Liu, arXiv:2105.13590, Definition 2.9, with the base `U` a point): `M` is a combination with nonnegative real coefficients of nef b-Cartier b-divisors. The b-divisors of a finite combination descend to a common model `W` over the model `Y` of `M`. So here `M_Y` pulls back to `Σ rᵢ Eᵢ` on such a model `W`, with `rᵢ ≥ 0` and each `Eᵢ` a nef Cartier divisor. Nef is `IsNefRel` over `Spec k`, which needs no intersection data on `W`. -/
def NefPart.IsNQC {k : Type u} [Field k] {X : NormalVariety k} (N : NefPart X) : Prop :=
  ∃ (W : NormalVariety k) (p : W.toScheme ⟶ N.Y.toScheme) (τ : FF N.Y ≃ₐ[k] FF W)
    (n : ℕ) (r : Fin n → ℝ) (E : Fin n → Divisor ℤ W),
    IsBirModel (X := N.Y) (Y := W) p τ ∧ (∀ i, 0 ≤ r i) ∧ (∀ i, IsCartier (E i)) ∧
    (∀ i, IsNefRel (E i).toReal W.str) ∧
    IsRPullback (X := N.Y) (Y := W) p τ N.M (∑ i, r i • (E i).toReal)

/-- T8-12, the existence of flips for `ℚ`-factorial NQC generalized lc pairs (Hacon and Liu, Existence of flips for generalized lc pairs, arXiv:2105.13590, Theorem 1.2, with the base `U` a point). Let `(X, B, M)` be a projective `ℚ`-factorial generalized lc pair whose nef part is NQC, and let `f : X → Z` be a flipping contraction: a small contraction of relative Picard number one with `-(K + B + M_X)` ample over `Z`. Then the flip `g : X⁺ → Z` exists: a small contraction from a generalized pair `(X⁺, B⁺, M)` with `K + B⁺ + M_{X⁺}` ample over `Z`, where `X ⇢ X⁺` is a birational map over `Z`, `B⁺` is the strict transform of `B`, and the nef part is the same b-divisor `M`. This is the form of S27 `GeneralizedLcFlips`, with the hypotheses of `ℚ`-factoriality and NQC. The generalized pairs follow Birkar and Zhang, arXiv:1410.0938, in the form of `GeneralizedPairs.lean`. -/
def HaconLiuFlips [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ (X : NormalVariety k) (I : IntersectionData X) (G : GenPair X), IsProjective X →
    IsQFactorial X → G.N.IsNQC → IsGenLc G →
    ∀ (Z : NormalVariety k) (f : X.toScheme ⟶ Z.toScheme), f ≫ Z.str = X.str → IsContraction f →
    IsSmallHom f → IsExtremalContraction I f → IsRAmpleOver (-G.KBM) f →
    ∃ (X' : NormalVariety k) (G' : GenPair X') (g : X'.toScheme ⟶ Z.toScheme), g ≫ Z.str = X'.str ∧
      IsContraction g ∧ IsSmallHom g ∧ IsRAmpleOver G'.KBM g ∧
      ∃ σ : FF X' ≃ₐ[k] FF X, IsBirMapOver (X := X) (Y := X') f g σ ∧
        (∀ Q : PrimeDivisor X', ∃ P : PrimeDivisor X, SameDivisor σ P Q ∧ G'.B Q = G.B P) ∧
        SameBDivisor G.N G'.N σ

end MinimalModel
