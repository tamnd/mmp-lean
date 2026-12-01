/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.TrivialityAttacks
import MinimalModel.ForMathlib.TopologicalKrullDim
import MinimalModel.Statements.Abundance
import MinimalModel.Statements.LowDim

/-!
# Fidelity checks F2 and F3 for S15, S28, S30, S40 and S41

Check F2 of spec 06.3 asks for an instance of the hypotheses of a statement, with its conclusion. Check F3 asks that each wrong variant of a statement is false or trivial. This file gives these checks for statements of milestone S0 that the earlier files do not cover.

* F2 for S40: the model `(ℙ¹, [0] + [∞])` is a projective lc pair of dimension one, `K + Δ = [0] - [∞]` is nef, and it is semiample, since it is the divisor of `X₁ / X₀` (`projectiveLineLcModel_abundance`).
* F3 for S40: without the hypothesis that `K + Δ` is nef, the statement is false in dimension one, with `(ℙ¹, 0)` (`not_abundanceNoNef`).
* F2 for S41: for the same model, `K + Δ` is pseudo-effective and `ℝ`-effective (`projectiveLineLcModel_nonVanishing`).
* F3 for S41: without the hypothesis that `K + Δ` is pseudo-effective, the statement is false in dimension one, with `(ℙ¹, 0)` (`not_nonVanishingNoPsef`).
* F2 for S28 in dimension zero: a variety of dimension zero has no curves (`isEmpty_curve_of_dim_eq_zero`), so termination holds in dimension zero (`termination_zero`) and so does the conclusion of S28 (`shokurovReduction_zero`). The proof needs that the Krull dimension of a variety is finite (`NormalVariety.topologicalKrullDim_ne_top`), as `dim` sends the dimension `⊤` to zero.
* F3 for S28: with "some program is finite" in place of "each sequence of flips is finite", S28 holds in each dimension (`shokurovReductionSomeProgram`), with the program of length zero.
* F3 for S30 and S15: without the condition that `K_B + Δ_B` is ample over `Z`, the existence of a flip is trivial: the pair and its contraction are a solution (`kltFlipsNoAmple` and `threefoldFlipsNoAmple`). Spec 06.3 asks that the wrong variants are false or trivial.
-/

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The Krull dimension of a variety is finite -/

namespace NormalVariety

variable (X : NormalVariety k)

/-- An affine open set of a variety has finite Krull dimension: its ring of sections is a quotient of a polynomial ring over `k` in finitely many variables. -/
theorem exists_topologicalKrullDim_le {U : X.toScheme.Opens} (hU : IsAffineOpen U) :
    ∃ n : ℕ, topologicalKrullDim U ≤ n := by
  have hft := X.str.finiteType_appLE (isAffineOpen_top (Spec (CommRingCat.of k))) hU le_top
  let _ := (X.str.appLE ⊤ U le_top).hom.toAlgebra
  have : Algebra.FiniteType Γ(Spec (CommRingCat.of k), ⊤) Γ(X.toScheme, U) := hft
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp this
  let e : Γ(Spec (CommRingCat.of k), ⊤) ≃+* k :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv
  have : IsNoetherianRing Γ(Spec (CommRingCat.of k), ⊤) := isNoetherianRing_of_ringEquiv k e.symm
  refine ⟨n, ?_⟩
  rw [IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph]
  change topologicalKrullDim (PrimeSpectrum Γ(X.toScheme, U)) ≤ _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  refine (ringKrullDim_le_of_surjective f.toRingHom hf).trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_of_ringEquiv e,
    ringKrullDim_eq_zero_of_field, Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]

/-- The Krull dimension of a variety is finite: the variety is covered by finitely many affine open sets, and each has finite Krull dimension. -/
theorem topologicalKrullDim_ne_top : topologicalKrullDim X.toScheme ≠ ⊤ := by
  have h : ∀ x : X.toScheme, ∃ W : X.toScheme.Opens, IsAffineOpen W ∧ x ∈ W := fun x =>
    let ⟨W, hW, hxW, _⟩ := exists_isAffineOpen_mem_and_subset (X := X.toScheme)
      (TopologicalSpace.Opens.mem_top x)
    ⟨W, hW, hxW⟩
  choose W hW hxW using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (W x : Set X.toScheme))
    (fun x => (W x).2) fun x _ => Set.mem_iUnion.mpr ⟨x, hxW x⟩
  choose n hn using fun x => X.exists_topologicalKrullDim_le (hW x)
  have hle : topologicalKrullDim X.toScheme ≤ ((t.sup n : ℕ) : WithBot ℕ∞) := by
    refine topologicalKrullDim_le_of_isOpenEmbedding_cover
      (β := fun x : t => (W x.1 : Set X.toScheme)) (fun _ => Subtype.val)
      (fun x => (W x.1).2.isOpenEmbedding_subtypeVal) (fun y => ?_) fun x => (hn x.1).trans ?_
    · obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl⟩
    · exact_mod_cast Finset.le_sup x.2
  intro htop
  rw [htop] at hle
  have h' : ((t.sup n : ℕ) : WithBot ℕ∞) = (((t.sup n : ℕ) : ℕ∞) : WithBot ℕ∞) := rfl
  rw [top_le_iff, h', WithBot.coe_eq_top] at hle
  exact ENat.natCast_ne_top _ hle

/-- The height of a point is at most the dimension of the space. -/
theorem height_le_topologicalKrullDim (x : X.toScheme) :
    (Order.height x : WithBot ℕ∞) ≤ topologicalKrullDim X.toScheme := by
  have h := Order.height_le_krullDim ((irreducibleSetEquivPoints (α := X.toScheme)).symm x)
  rw [Order.height_orderIso] at h
  exact h

end NormalVariety

/-- A variety of dimension zero has no curves: the height of each point is at most the Krull dimension, which is finite, so it is zero. -/
theorem isEmpty_curve_of_dim_eq_zero {X : NormalVariety k} (hX : X.dim = 0) : IsEmpty (Curve X) := by
  refine ⟨fun c => ?_⟩
  have h := X.height_le_topologicalKrullDim c.1
  have hne := X.topologicalKrullDim_ne_top
  rw [c.2] at h
  unfold NormalVariety.dim at hX
  generalize topologicalKrullDim X.toScheme = d at h hX hne
  induction d using WithBot.recBotCoe with
  | bot => simp at h
  | coe n =>
    induction n using ENat.recTopCoe with
    | top => exact hne rfl
    | coe j =>
      simp only [WithBot.unbotD_coe, ENat.toNat_natCast] at hX
      subst hX
      norm_num at h

/-! ## S28 -/

section Termination

variable [IsAlgClosed k] [CharZero k]

variable (k)

/-- Termination holds in dimension zero, since a variety of dimension zero has no curves. -/
theorem termination_zero : Termination k 0 :=
  fun _ hA _ => not_hasInfiniteFlips_of_isEmpty (isEmpty_curve_of_dim_eq_zero hA)

/-- F2 for S28: in dimension zero, the conclusion of Shokurov's reduction holds. -/
theorem shokurovReduction_zero : ShokurovReduction k 0 :=
  fun _ _ => termination_zero k

/-- S28 with "some program from `A` is finite" in place of "each sequence of flips from `A` is finite" in its conclusion. -/
def ShokurovReductionSomeProgram (n : ℕ) : Prop :=
  ACCMld k n → LSCMld k n → TerminationSomeProgram k n

/-- F3 for S28: the variant with "some program" holds in each dimension, with the program of length zero. -/
theorem shokurovReductionSomeProgram (n : ℕ) : ShokurovReductionSomeProgram k n :=
  fun _ _ => terminationSomeProgram k n

end Termination

/-! ## S40 and S41 on the projective line -/

section ProjectiveLine

variable (k)

/-- For the pair `(ℙ¹, [0] + [∞])`, `K + Δ = [0] - [∞]` is `ℝ`-linearly equivalent to zero: it is the divisor of `X₁ / X₀`. -/
theorem projectiveLineLcPair_rLinEquiv_zero : RLinEquiv (projectiveLineLcPair k).KΔ 0 := by
  rw [RLinEquiv, sub_zero, projectiveLineLcPair_KΔ, ← toReal_divisor_P1coord]
  exact Submodule.subset_span ⟨_, ⟨P1coord k, isDivOn_P1coord⟩, rfl⟩

/-- F2 for S41: the model `(ℙ¹, [0] + [∞])` is a projective lc pair of dimension one, `K + Δ` is pseudo-effective, and `K + Δ` is `ℝ`-effective. -/
theorem projectiveLineLcModel_nonVanishing :
    (projectiveLineLcModel k).X.dim = 1 ∧ IsLc (projectiveLineLcModel k).P ∧
      IsPseudoEffective (projectiveLineLcModel k).P.KΔ ∧
        IsREffective (projectiveLineLcModel k).P.KΔ :=
  ⟨projectiveLine_dim k, projectiveLineLcPair_isLc, projectiveLineLcPair_isPseudoEffective,
    0, le_rfl, projectiveLineLcPair_rLinEquiv_zero k⟩

variable [IsAlgClosed k]

/-- F2 for S40: the model `(ℙ¹, [0] + [∞])` is a projective lc pair of dimension one, `K + Δ` is nef, and `K + Δ` is semiample. -/
theorem projectiveLineLcModel_abundance :
    (projectiveLineLcModel k).X.dim = 1 ∧ IsLc (projectiveLineLcModel k).P ∧
      IsNef (projectiveLineLcModel k).I (projectiveLineLcModel k).P.KΔ ∧
        IsSemiample (projectiveLineLcModel k).P.KΔ := by
  refine ⟨projectiveLine_dim k, projectiveLineLcPair_isLc, projectiveLineLcModel_isMinimal,
    0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
  rw [Fin.sum_univ_zero]
  exact projectiveLineLcPair_rLinEquiv_zero k

end ProjectiveLine

section Variants

variable (k)

/-- S40 without the hypothesis that `K + Δ` is nef. -/
def AbundanceNoNef (n : ℕ) : Prop :=
  ∀ A : PairModel k, A.X.dim = n → IsLc A.P → IsSemiample A.P.KΔ

/-- F3 for S40: without the hypothesis that `K + Δ` is nef, the statement is false in dimension one. For `(ℙ¹, 0)`, `K + Δ = K_{ℙ¹}` has degree `-2`, so it is not semiample. -/
theorem not_abundanceNoNef [IsAlgClosed k] : ¬ AbundanceNoNef k 1 := fun h =>
  projectiveLinePair_not_isSemiample k
    (h (projectiveLinePairModel k) (projectiveLine_dim k) projectiveLinePair_isKlt.isLc)

/-- S41 without the hypothesis that `K + Δ` is pseudo-effective. -/
def NonVanishingNoPsef (n : ℕ) : Prop :=
  ∀ A : PairModel k, A.X.dim = n → IsLc A.P → IsREffective A.P.KΔ

/-- F3 for S41: without the hypothesis that `K + Δ` is pseudo-effective, the statement is false in dimension one. For `(ℙ¹, 0)`, `K + Δ = K_{ℙ¹}` has degree `-2`, so it is not `ℝ`-effective. -/
theorem not_nonVanishingNoPsef [IsAlgClosed k] : ¬ NonVanishingNoPsef k 1 := fun h =>
  projectiveLinePair_not_isREffective k
    (h (projectiveLinePairModel k) (projectiveLine_dim k) projectiveLinePair_isKlt.isLc)

/-! ## S30 and S15 -/

/-- S30 without the condition that `K_B + Δ_B` is ample over `Z`. -/
def KltFlipsNoAmple : Prop :=
  ∀ A : PairModel k, IsKlt A.P → ∀ (Z : NormalVariety k) (f : A.X.toScheme ⟶ Z.toScheme),
    f ≫ Z.str = A.X.str → IsProjective Z → IsContraction f → IsSmallHom f →
    IsExtremalContraction A.I f → IsRAmpleOver (-A.P.KΔ) f →
    ∃ (B : PairModel k) (g : B.X.toScheme ⟶ Z.toScheme), g ≫ Z.str = B.X.str ∧
      IsContraction g ∧ IsSmallHom g ∧ IsStrictTransform A B f g

/-- F3 for S30: without the condition that `K_B + Δ_B` is ample over `Z`, the statement is trivial. The pair `A` and the contraction `f` are a solution. -/
theorem kltFlipsNoAmple : KltFlipsNoAmple k :=
  fun A _ _ f hf _ hc hs _ _ => ⟨A, f, hf, hc, hs, fun Q => ⟨Q, rfl, rfl⟩⟩

/-- S15 without the condition that `K_B + Δ_B` is ample over `Z`. -/
def ThreefoldFlipsNoAmple : Prop :=
  ∀ A : PairModel k, A.X.dim = 3 → IsQFactorial A.X → IsKlt A.P →
    ∀ (Z : NormalVariety k) (f : A.X.toScheme ⟶ Z.toScheme),
    f ≫ Z.str = A.X.str → IsProjective Z → IsContraction f → IsSmallHom f →
    IsExtremalContraction A.I f → IsRAmpleOver (-A.P.KΔ) f →
    ∃ (B : PairModel k) (g : B.X.toScheme ⟶ Z.toScheme), g ≫ Z.str = B.X.str ∧
      IsContraction g ∧ IsSmallHom g ∧ IsStrictTransform A B f g

/-- F3 for S15: without the condition that `K_B + Δ_B` is ample over `Z`, the statement is trivial. The pair `A` and the contraction `f` are a solution. -/
theorem threefoldFlipsNoAmple : ThreefoldFlipsNoAmple k :=
  fun A _ _ _ _ f hf _ hc hs _ _ => ⟨A, f, hf, hc, hs, fun Q => ⟨Q, rfl, rfl⟩⟩

end Variants

end MinimalModel

end
