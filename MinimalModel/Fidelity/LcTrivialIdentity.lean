/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.LcTrivial
import MinimalModel.Fidelity.BlowDownStep
import MinimalModel.Fidelity.TrivialityAttacks

/-!
# Fidelity: an lc-trivial fibration, check F2 of S47

Check F2 of spec 06.3 for the statement S47 (`BSemiampleness`): the structure `LcTrivialFibration` of its hypotheses has an instance, and the instance meets the hypothesis that the boundary is effective over the generic point of the base.

* The instance is the identity `f : X → X` with the sub-pair `(X, 0)`, for a variety `X` with a Cartier canonical divisor `K` whose identity is a contraction (`LcTrivialFibration.ofId`). The pullback of the functions is the identity of `k(X)` (`isFunctionPullback_id`), and `L = K` with `f^* L = K` (`isRPullbackAlong_id`), so `K + 0 ∼_ℚ f^* L`.
* A divisorial valuation takes the value `exp (-1)`, so its centre is not the generic point (`not_isCentre_genericPoint`). Over the identity, no divisorial valuation is over the generic point of `X` (`not_isOverGenericPoint_id`). So the condition on the log discrepancies is empty, and the sections `f_* 𝒪(⌈A^*⌉)` at the generic point are all of `k(X)`, a line over `k(X)` (`isRankOne_id`).
* The boundary `0` is effective over the generic point (`LcTrivialFibration.ofId_isEffectiveOverGeneric`).
* On `ℙ²` each divisor is Cartier and the identity is a contraction, so the identity of `ℙ²` with the canonical divisor `-3 L` is an lc-trivial fibration (`projectivePlaneLcTrivial`). It is an instance of the hypotheses of S47 over each field (`bSemiampleness_hypotheses`).

The instance has relative dimension zero. Its boundary divisor and moduli divisor are not computed here. An instance of positive relative dimension needs the log discrepancies of all the divisorial valuations of `k(Y)` over the generic point of the base, which is not cheap.

F4 for S47: a semiample `ℚ`-divisor is semiample, so `K_{ℙ¹}` is not a semiample `ℚ`-divisor (`projectiveLinePair_not_isQSemiample`). So `IsQSemiample`, the condition on the trace of the moduli b-divisor, does not hold for each divisor.
-/

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

/-! ## The identity and the generic point -/

/-- The identity of `X` maps each point to itself. -/
theorem id_base_apply (x : X.toScheme) : (𝟙 X.toScheme : X.toScheme ⟶ X.toScheme).base x = x := by
  first
  | rfl
  | simp

/-- No prime divisor is the generic point: a prime divisor has coheight one, and the generic point has coheight zero. -/
theorem PrimeDivisor.ne_genericPoint (Q : PrimeDivisor X) : Q.1 ≠ genericPoint X.toScheme := by
  intro h
  have h1 : Order.coheight (genericPoint X.toScheme) = 1 := by
    rw [← h]
    exact Q.2
  rw [coheight_genericPoint] at h1
  exact zero_ne_one h1

/-- A valuation that takes the value `exp (-1)` has no centre at the generic point. -/
theorem not_isCentre_genericPoint {v : Valuation (FF X) VZ} (hπ : ∃ π, v π = WithZero.exp (-1 : ℤ)) :
    ¬ IsCentre v (genericPoint X.toScheme) := fun h =>
  h.coheight_ne_zero hπ coheight_genericPoint

/-- Over the identity of `X`, no divisorial valuation is over the generic point of `X`. -/
theorem not_isOverGenericPoint_id {v : Valuation (FF X) VZ} (hv : IsDivisorial v) :
    ¬ IsOverGenericPoint (𝟙 X.toScheme) v := by
  rintro ⟨y, hy, h⟩
  rw [id_base_apply] at h
  subst h
  exact not_isCentre_genericPoint hv.2.1 hy

/-- The identity of `k(X)` is the pullback of the functions along the identity of `X`. -/
theorem isFunctionPullback_id (X : NormalVariety k) :
    IsFunctionPullback (𝟙 X.toScheme) (AlgHom.id k (FF X)) := by
  refine ⟨id_base_apply _, fun V hX hY s => ?_⟩
  first
  | rfl
  | simp

/-- A Cartier divisor is its own pullback along the identity. -/
theorem isCartierPullbackAlong_id {D : Divisor ℤ X} (hD : IsCartier D) :
    IsCartierPullbackAlong (𝟙 X.toScheme) (AlgHom.id k (FF X)) D D :=
  ⟨hD, fun U φ h => by
    first
    | exact h
    | simpa using h⟩

/-- A Cartier divisor, as an `ℝ`-divisor, is its own pullback along the identity. -/
theorem isRPullbackAlong_id {D : Divisor ℤ X} (hD : IsCartier D) :
    IsRPullbackAlong (𝟙 X.toScheme) (AlgHom.id k (FF X)) D.toReal D.toReal :=
  ⟨1, fun _ => 1, fun _ => D, fun _ => D, fun _ => isCartierPullbackAlong_id hD,
    by simp [Fin.sum_univ_one], by simp [Fin.sum_univ_one]⟩

/-! ## The sub-pair `(X, 0)` over the identity -/

/-- The sub-pair `(X, 0)` with the canonical divisor `K`. -/
def SubPair.ofCanonical (K : CanonicalDivisor X) : SubPair X :=
  ⟨K, 0, fun _ => ⟨0, by simp⟩⟩

/-- Over the identity, the sections `f_* 𝒪(⌈A^*⌉)` at the generic point are all the rational functions: no divisorial valuation is over the generic point. -/
theorem SubPair.genericSections_id (S : SubPair X) : S.genericSections (𝟙 X.toScheme) = Set.univ :=
  Set.eq_univ_of_forall fun _ v hv hO => (not_isOverGenericPoint_id hv hO).elim

/-- Over the identity, the sections at the generic point are a line over `k(X)`, spanned by `1`. -/
theorem SubPair.isRankOne_id (S : SubPair X) :
    IsRankOne (AlgHom.id k (FF X)) (S.genericSections (𝟙 X.toScheme)) := by
  rw [S.genericSections_id]
  exact ⟨1, Set.mem_univ _, one_ne_zero, fun φ _ => ⟨φ, by simp⟩⟩

/-- Over the identity, each sub-pair is sub-lc over the generic point: no prime divisor and no divisorial valuation is over the generic point. -/
theorem SubPair.isLcOverGeneric_id (S : SubPair X) : S.IsLcOverGeneric (𝟙 X.toScheme) :=
  ⟨fun Q h => (Q.ne_genericPoint ((id_base_apply Q.1).symm.trans h)).elim,
    fun _ hv hO => (not_isOverGenericPoint_id hv hO).elim⟩

/-! ## The identity as an lc-trivial fibration -/

/-- The identity `X → X` with the sub-pair `(X, 0)` is an lc-trivial fibration, when the canonical divisor `K` is Cartier and the identity is a contraction. The divisor `L` is `K`, and `K + 0 = f^* L`. -/
def LcTrivialFibration.ofId (K : CanonicalDivisor X) (hK : IsCartier K.K)
    (hc : IsContraction (𝟙 X.toScheme)) : LcTrivialFibration X where
  Y := X
  f := 𝟙 X.toScheme
  isOver := Category.id_comp _
  contraction := hc
  σ := AlgHom.id k (FF X)
  pullback := isFunctionPullback_id X
  S := SubPair.ofCanonical K
  lc := (SubPair.ofCanonical K).isLcOverGeneric_id
  rank := (SubPair.ofCanonical K).isRankOne_id
  L := K.K.toReal
  qCartier := ⟨1, one_pos, K.K, hK, by simp⟩
  fL := K.K.toReal
  isPullback := isRPullbackAlong_id hK
  trivial := by
    simpa [SubPair.KΔ, SubPair.ofCanonical] using QLinEquivR.refl K.K.toReal

/-- The boundary `0` of the identity is effective over the generic point. -/
theorem LcTrivialFibration.ofId_isEffectiveOverGeneric (K : CanonicalDivisor X) (hK : IsCartier K.K)
    (hc : IsContraction (𝟙 X.toScheme)) : (LcTrivialFibration.ofId K hK hc).IsEffectiveOverGeneric :=
  fun _ _ => by
    first
    | exact le_refl _
    | simp [LcTrivialFibration.ofId, SubPair.ofCanonical]

/-! ## The instance on `ℙ²` -/

variable (k) in
/-- The identity of `ℙ²`, with the canonical divisor `-3 L`, as an lc-trivial fibration. -/
def projectivePlaneLcTrivial : LcTrivialFibration (projectivePlane k) :=
  LcTrivialFibration.ofId (projectivePlaneCanonical k) (isCartier_projectivePlane (k := k) _)
    (isContraction_id_projectivePlane (k := k))

variable (k) in
/-- The boundary of the lc-trivial fibration of `ℙ²` is effective over the generic point. -/
theorem projectivePlaneLcTrivial_isEffectiveOverGeneric :
    (projectivePlaneLcTrivial k).IsEffectiveOverGeneric :=
  LcTrivialFibration.ofId_isEffectiveOverGeneric _ _ _

variable (k) in
/-- F2 for S47: the hypotheses of `BSemiampleness` have an instance over each field, the identity of `ℙ²`. -/
theorem bSemiampleness_hypotheses :
    ∃ (X : NormalVariety k) (F : LcTrivialFibration X), F.IsEffectiveOverGeneric :=
  ⟨projectivePlane k, projectivePlaneLcTrivial k, projectivePlaneLcTrivial_isEffectiveOverGeneric k⟩

/-! ## F4 for S47 -/

variable (k) in
/-- F4 for S47: `K_{ℙ¹}` is not a semiample `ℚ`-divisor, since it is not semiample. So `IsQSemiample` does not hold for each divisor. -/
theorem projectiveLinePair_not_isQSemiample [IsAlgClosed k] :
    ¬ IsQSemiample (projectiveLinePair k).KΔ := fun h =>
  projectiveLinePair_not_isSemiample k h.isSemiample

end MinimalModel
