/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.AbundanceLowDim
import MinimalModel.Fidelity.Basic
import MinimalModel.Fidelity.BlowUpPlaneCanonical
import MinimalModel.Fidelity.BlowUpPlaneLcPair
import MinimalModel.Fidelity.Foliations
import MinimalModel.Fidelity.LowDimInstances
import MinimalModel.Fidelity.OtherSettings
import MinimalModel.Fidelity.ProjectivePlaneCanonical
import MinimalModel.Fidelity.Surfaces
import MinimalModel.Statements.LogSurfaces
import MinimalModel.Surface.IntersectionForm

/-!
# Fidelity: the checks F2 and F3 of the statements of rows T3-06, T3-07, T3-10, T3-11 and T3-12

Checks F2 and F3 of spec 06.3 for the statements of `MinimalModel/Statements/LogSurfaces.lean`.

* T3-06. F2: on `ℙ²`, the divisor `0` is pseudo-effective and `0 = 0 + 0` is a Zariski decomposition (`projectivePlanePairModel_zariski`). F3: without the condition that `P` is nef, a decomposition exists for each divisor, with `P = D` and `N = 0` (`zariskiDecompositionNoNef`).
* T3-07. F2: on the blow-up `F₁` of `ℙ²` at a point, the exceptional curve `E` satisfies the hypotheses of `ArtinContraction` (`blowUpPlanePairModel_artin_hyp`): `E² = -1`, and `Z² + K · Z = -n² - n ≤ -2` for `Z = n E` with `n ≥ 1`. F3: without the condition that the fibre over `p` is the union of the curves, and without the vanishing of the higher direct images, the identity of `X` satisfies the conclusion (`artinContractionNoFibre`).
* T3-10. F3: in characteristic zero, S13 gives `LcSurfaceProgram` (`lcSurfaceProgram_of_lcSurfaceMMP`), and `AllCharSurfaceAbundance` is S14 (`allCharSurfaceAbundance_iff`). F2: the toric pair `(ℙ², H₀ + H₁ + H₂)` is an lc surface with a complete program (`spaceToricModel_lcSurfaceProgram`).
* T3-11. F3: `LogSurfaceAbundance` gives `AllCharSurfaceAbundance`, since the coefficients of the boundary of an lc pair are at most one (`allCharSurfaceAbundance_of_logSurfaceAbundance`). F2: the toric pair satisfies the hypotheses and the conclusion (`spaceToricModel_logSurfaceAbundance`).
* T3-12. F3: `surfaceVolumes` grows with the set of coefficients (`surfaceVolumes_mono`), and `AlexeevLiuSmallVolumes` puts `1/48983` in `K²(∅)` and `1/462` in `K²({1})` (`mem_surfaceVolumes_of_alexeevLiuSmallVolumes`). F2: the sets `∅` and `{1}` satisfy the hypotheses on `C` of `AlexeevLiuAccumulation` (`alexeevLiuAccumulation_hyp`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable (k : Type u) [Field k]

/-! ## T3-06 -/

/-- T3-06 without the condition that `P` is nef, and with existence only. -/
def ZariskiDecompositionNoNef [IsAlgClosed k] : Prop :=
  ∀ A : PairModel k, A.IsSmoothSurface → ∀ D : Divisor ℝ A.X, IsPseudoEffective D →
    ∃ P N : Divisor ℝ A.X, D = P + N ∧ 0 ≤ N ∧
      (∀ E : PrimeDivisor A.X, N E ≠ 0 →
        Surface.inter A.I P (Finsupp.single E 1 : Divisor ℝ A.X) = 0) ∧
      Surface.IsNegativeDefiniteOn A.I {E | N E ≠ 0}

/-- F3 for T3-06: without the condition that `P` is nef, `D = D + 0` is a decomposition. -/
theorem zariskiDecompositionNoNef [IsAlgClosed k] : ZariskiDecompositionNoNef k :=
  fun _ _ D _ => ⟨D, 0, (add_zero D).symm, le_rfl, fun _ h => (h (by simp)).elim,
    fun _ hx hs => hx (Finsupp.ext fun E => by simpa using hs E (by simp))⟩

/-- F2 for T3-06: let `k` have characteristic zero. On the smooth surface `ℙ²`, the divisor `0` is pseudo-effective, and `0 = 0 + 0` is a Zariski decomposition of it. -/
theorem projectivePlanePairModel_zariski [CharZero k] :
    (projectivePlanePairModel k).IsSmoothSurface ∧
      IsPseudoEffective (0 : Divisor ℝ (projectivePlanePairModel k).X) ∧
      IsZariskiDecomposition (projectivePlanePairModel k).I 0 0 0 := by
  obtain ⟨H, hH⟩ := exists_isAmple (projectivePlanePairModel k).projective
  have h0 : IsREffective (0 : Divisor ℝ (projectivePlanePairModel k).X) :=
    ⟨0, le_rfl, by rw [RLinEquiv, sub_self]; exact Submodule.zero_mem _⟩
  exact ⟨projectivePlanePairModel_isSmoothSurface, h0.isPseudoEffective hH, (add_zero 0).symm,
    fun C => (Surface.dot_zero _ C).ge, le_rfl, fun _ h => (h (by simp)).elim,
    fun _ hx hs => hx (Finsupp.ext fun E => by simpa using hs E (by simp))⟩

/-! ## T3-07 -/

/-- T3-07 without the condition `f⁻¹(p) = E` on the fibre and without the vanishing of the higher direct images. -/
def ArtinContractionNoFibre [IsAlgClosed k] : Prop :=
  ∀ A : PairModel k, A.IsSmoothSurface → ∀ S : Finset (PrimeDivisor A.X), S.Nonempty →
    _root_.IsConnected (⋃ E ∈ S, closure ({E.1} : Set A.X.toScheme)) →
    Surface.IsNegativeDefiniteOn A.I (S : Set (PrimeDivisor A.X)) →
    (∀ Z : Divisor ℤ A.X, 0 ≤ Z → Z ≠ 0 → (∀ E, E ∉ S → Z E = 0) →
      Surface.inter A.I Z.toReal Z.toReal + Surface.inter A.I A.P.KΔ Z.toReal ≤ -2) →
    ∃ (Y : NormalVariety k) (f : A.X.toScheme ⟶ Y.toScheme), Y.dim = 2 ∧ IsProjective Y ∧
      f ≫ Y.str = A.X.str ∧ IsProper f ∧
      ∃ (p : Y.toScheme) (hp : IsClosed ({p} : Set Y.toScheme)),
        IsIso (f ∣_ ⟨{p}ᶜ, hp.isOpen_compl⟩)

/-- F3 for T3-07: without the conditions on the fibre and on the higher direct images, the identity of `X` and any closed point of `X` satisfy the conclusion. So the condition `f⁻¹(p) = E` carries the content of the statement. -/
theorem artinContractionNoFibre [IsAlgClosed k] : ArtinContractionNoFibre k := by
  intro A hA _ _ _ _ _
  obtain ⟨p, hp⟩ := A.X.exists_isClosed_singleton
  exact ⟨A.X, 𝟙 _, hA.2.1, A.projective, Category.id_comp _, inferInstance, p, hp, inferInstance⟩

section BlowUp

variable {k} [CharZero k]

/-- Each `ℝ`-divisor of `F₁` is `ℝ`-Cartier. -/
theorem blowUpPlane_isRCartier (D : Divisor ℝ (blowUpPlane k)) : IsRCartier D :=
  isRCartier_of_forall_isCartier_single (fun _ => isCartier_blowUpPlane _) D

/-- `D · (c E) = c (D · E)` on `F₁`. -/
theorem inter_single_blowUpExceptional (D : Divisor ℝ (blowUpPlane k)) (c : ℝ) :
    Surface.inter (blowUpIntersectionData k) D (Finsupp.single (blowUpExceptional k) c) =
      c * (blowUpIntersectionData k).dot D (blowUpECurve k) := by
  rw [Surface.inter_single_right, dif_pos height_blowUpExceptional]
  rfl

/-- `(c E) · E = -c` on `F₁`. -/
theorem dot_single_blowUpExceptional (c : ℝ) :
    (blowUpIntersectionData k).dot (Finsupp.single (blowUpExceptional k) c) (blowUpECurve k) = -c := by
  rw [Divisor.single_eq_smul_toReal, (blowUpIntersectionData k).dot_smul _ _ (blowUpPlane_isRCartier _),
    dot_exceptional_exceptional, mul_neg_one]

/-- A divisor of `F₁` supported on `E` is a multiple of `E`. -/
theorem eq_single_blowUpExceptional {R : Type*} [Zero R] {x : PrimeDivisor (blowUpPlane k) →₀ R}
    (hx : ∀ E, E ∉ (({blowUpExceptional k} : Finset (PrimeDivisor (blowUpPlane k))) :
      Set (PrimeDivisor (blowUpPlane k))) → x E = 0) :
    x = Finsupp.single (blowUpExceptional k) (x (blowUpExceptional k)) := by
  ext E
  by_cases h : E = blowUpExceptional k
  · subst h
    simp
  · rw [hx E (by simpa using h), Finsupp.single_apply, if_neg (Ne.symm h)]

/-- F2 for T3-07: let `k` have characteristic zero. On the smooth surface `F₁`, the exceptional curve `E` satisfies the hypotheses of `ArtinContraction` with `S = {E}`: `E` is connected, `(c E)² = -c² < 0` for `c ≠ 0`, and `Z² + K · Z = -n² - n ≤ -2` for `Z = n E` with `n ≥ 1`. -/
theorem blowUpPlanePairModel_artin_hyp :
    (blowUpPlanePairModel k).IsSmoothSurface ∧
      _root_.IsConnected (⋃ E ∈ ({blowUpExceptional k} : Finset (PrimeDivisor (blowUpPlane k))),
        closure ({E.1} : Set (blowUpPlane k).toScheme)) ∧
      Surface.IsNegativeDefiniteOn (blowUpPlanePairModel k).I
        (({blowUpExceptional k} : Finset (PrimeDivisor (blowUpPlane k))) :
          Set (PrimeDivisor (blowUpPlane k))) ∧
      ∀ Z : Divisor ℤ (blowUpPlane k), 0 ≤ Z → Z ≠ 0 →
        (∀ E, E ∉ ({blowUpExceptional k} : Finset (PrimeDivisor (blowUpPlane k))) → Z E = 0) →
        Surface.inter (blowUpPlanePairModel k).I Z.toReal Z.toReal +
          Surface.inter (blowUpPlanePairModel k).I (blowUpPlanePairModel k).P.KΔ Z.toReal ≤ -2 := by
  refine ⟨blowUpPlanePairModel_isSmoothSurface, ?_, ?_, ?_⟩
  · simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
    exact isConnected_singleton.closure
  · intro x hx hs
    have hc : x (blowUpExceptional k) ≠ 0 := fun h => hx (by rw [eq_single_blowUpExceptional hs, h,
      Finsupp.single_zero])
    change Surface.inter (blowUpIntersectionData k) x x < 0
    rw [eq_single_blowUpExceptional hs, inter_single_blowUpExceptional, dot_single_blowUpExceptional]
    rw [mul_neg, neg_lt_zero]
    exact mul_self_pos.2 hc
  · intro Z hZ hZ0 hs
    have hs' : ∀ E, E ∉ (({blowUpExceptional k} : Finset (PrimeDivisor (blowUpPlane k))) :
        Set (PrimeDivisor (blowUpPlane k))) → Z E = 0 := fun E h => hs E (by simpa using h)
    have hn : (1 : ℝ) ≤ Z (blowUpExceptional k) := by
      have h0 : 0 ≤ Z (blowUpExceptional k) := by
        simpa using Finsupp.le_def.1 hZ (blowUpExceptional k)
      have h1 : Z (blowUpExceptional k) ≠ 0 := fun h => hZ0 (by rw [eq_single_blowUpExceptional hs', h,
        Finsupp.single_zero])
      exact_mod_cast (show 1 ≤ Z (blowUpExceptional k) by omega)
    change Surface.inter (blowUpIntersectionData k) Z.toReal Z.toReal +
      Surface.inter (blowUpIntersectionData k) (blowUpPlanePair k).KΔ Z.toReal ≤ -2
    rw [eq_single_blowUpExceptional hs', Divisor.toReal_single, inter_single_blowUpExceptional,
      inter_single_blowUpExceptional, dot_single_blowUpExceptional,
      dot_blowUpPlaneCanonical_exceptional]
    nlinarith

end BlowUp

/-! ## T3-10 -/

/-- F3 for T3-10: in characteristic zero, S13 gives `LcSurfaceProgram`, since a pair from which each program ends has a complete program. -/
theorem lcSurfaceProgram_of_lcSurfaceMMP [IsAlgClosed k] [CharZero k] (h : LcSurfaceMMP k) :
    LcSurfaceProgram k :=
  fun A hd hlc => (h A hd hlc).exists_isComplete

/-- F3 for T3-10: in characteristic zero, `AllCharSurfaceAbundance` is S14. -/
theorem allCharSurfaceAbundance_iff [IsAlgClosed k] [CharZero k] :
    AllCharSurfaceAbundance k ↔ SurfaceAbundance k :=
  Iff.rfl

/-- F2 for T3-10: let `k` be algebraically closed of characteristic zero. The toric pair `(ℙ², H₀ + H₁ + H₂)` is an lc pair of dimension 2 with a complete program. -/
theorem spaceToricModel_lcSurfaceProgram [IsAlgClosed k] [CharZero k] :
    (spaceToricModel k 1).X.dim = 2 ∧ IsLc (spaceToricModel k 1).P ∧
      ∃ q : Program (spaceToricModel k 1), q.IsComplete :=
  ⟨(spaceToricModel_surfaceAbundance k).1, (spaceToricModel_surfaceAbundance k).2.1,
    (spaceToricModel_everyProgramEnds (k := k) (n := 1)).exists_isComplete⟩

/-! ## T3-11 -/

/-- F3 for T3-11: `LogSurfaceAbundance` gives `AllCharSurfaceAbundance`, since the boundary of an lc pair has coefficients at most one. -/
theorem allCharSurfaceAbundance_of_logSurfaceAbundance [IsAlgClosed k] (h : LogSurfaceAbundance k) :
    AllCharSurfaceAbundance k :=
  fun A hd hlc hn => h A hd hlc.1 hn

/-- F2 for T3-11: let `k` have characteristic zero. The toric pair `(ℙ², H₀ + H₁ + H₂)` has dimension 2 and coefficients at most one, and `K + Δ` is nef and semiample. -/
theorem spaceToricModel_logSurfaceAbundance [CharZero k] :
    (spaceToricModel k 1).X.dim = 2 ∧ (∀ Q, (spaceToricModel k 1).P.Δ Q ≤ 1) ∧
      IsNef (spaceToricModel k 1).I (spaceToricModel k 1).P.KΔ ∧
        IsSemiample (spaceToricModel k 1).P.KΔ :=
  ⟨(spaceToricModel_surfaceAbundance k).1, fun Q => spaceToricPair_Δ_le_one Q,
    (spaceToricModel_surfaceAbundance k).2.2.1, (spaceToricModel_surfaceAbundance k).2.2.2⟩

/-! ## T3-12 -/

/-- F3 for T3-12: the set of volumes grows with the set of coefficients. -/
theorem surfaceVolumes_mono [IsAlgClosed k] {C C' : Set ℝ} (h : C ⊆ C') :
    surfaceVolumes k C ⊆ surfaceVolumes k C' :=
  fun _ ⟨A, hd, hlc, hC, ha, hv⟩ => ⟨A, hd, hlc, fun Q hQ => h (hC Q hQ), ha, hv⟩

/-- F3 for T3-12: the two surfaces of `AlexeevLiuSmallVolumes` give the volume `1/48983` with no boundary and the volume `1/462` with a reduced boundary. -/
theorem mem_surfaceVolumes_of_alexeevLiuSmallVolumes [IsAlgClosed k] (h : AlexeevLiuSmallVolumes k) :
    (1 / 48983 : ℝ) ∈ surfaceVolumes k ∅ ∧ (1 / 462 : ℝ) ∈ surfaceVolumes k {1} := by
  obtain ⟨⟨A, hd, hΔ, hklt, ha, hv⟩, B, hd', hlc, -, hB, ha', hv'⟩ := h
  exact ⟨⟨A, hd, hklt.isLc, fun Q hQ => (hQ (by simp [hΔ])).elim, ha, hv⟩,
    ⟨B, hd', hlc, fun Q hQ => (hB Q).resolve_left hQ, ha', hv'⟩⟩

/-- F2 for T3-12: the sets `∅` and `{1}` satisfy the hypotheses on `C` of `AlexeevLiuAccumulation`. -/
theorem alexeevLiuAccumulation_hyp :
    ((∅ : Set ℝ) ⊆ Set.Ioc 0 1 ∧ (∅ : Set ℝ).IsWF) ∧
      (({1} : Set ℝ) ⊆ Set.Ioc 0 1 ∧ ({1} : Set ℝ).IsWF) :=
  ⟨⟨Set.empty_subset _, Set.isWF_empty⟩,
    ⟨Set.singleton_subset_iff.2 ⟨one_pos, le_rfl⟩, Set.isWF_singleton⟩⟩

end MinimalModel
