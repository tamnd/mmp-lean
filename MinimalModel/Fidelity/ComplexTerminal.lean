/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Algebra.Module.FiniteDimension
import MinimalModel.Fidelity.ComplexLineBundles
import MinimalModel.Fidelity.ComplexSpacePoints
import MinimalModel.Kahler.ComplexRegularStalk
import MinimalModel.Kahler.ComplexTerminal
import MinimalModel.Kahler.KahlerSpaceCharts

/-!
# Fidelity: resolutions and terminal singularities

Checks F2 and F3 of spec 06.3 for `MinimalModel/Kahler/ComplexTerminal.lean`. It does not state S59 `KahlerThreefoldMMP`.

* F2. The identity of a space whose points are regular is a resolution (`isResolution_id`), so the condition on resolutions in `IsTerminal` is not empty. The complex line has terminal singularities (`complexLineComplexSpace_isTerminal`). More generally, on an open set `V` of `ℂⁿ`, the discrepancy of each exceptional prime divisor of each resolution `f : Y → V` is positive (`ComplexLocalModel.hasPositiveDiscrepancy`). The proof is the classical one: in a regular chart of `Y`, the coefficient of the pull-back of `dz₁ ∧ ⋯ ∧ dzₙ` is the Jacobian determinant of `f`, which is holomorphic (`differentiableOn_jacobianDet`). Where it does not vanish, `f` is injective near the point by the inverse function theorem (`exists_injOn_of_jacobianDet_ne_zero`). So it vanishes on each exceptional prime divisor.
* F2. An open set of `ℂⁿ` is normal (`ComplexLocalModel.ofOpen_isNormal` in `MinimalModel/Kahler/ComplexRegularStalk.lean`), so it has terminal singularities (`ComplexLocalModel.ofOpen_isTerminal`). So `ℂ³` has dimension three at each point and terminal singularities (`complexSpaceThree_dimAt`, `complexSpaceThree_isTerminal`). It is not compact, so it is not an instance of the hypotheses of S59 `KahlerThreefoldMMP`.
* F3. A space with terminal singularities is normal, so the cusp `w ^ 2 = z ^ 3` does not have terminal singularities (`cuspComplexSpace_not_isTerminal`). No prime divisor is exceptional for the identity (`not_isExceptional_id`).
-/

open CategoryTheory Opposite TopologicalSpace Filter Topology AlgebraicGeometry

noncomputable section

namespace MinimalModel

namespace ReducedComplexSpace

/-- The Jacobian determinant of a holomorphic map is holomorphic. -/
theorem differentiableOn_jacobianDet {N n : ℕ} {Φ : (Fin N → ℂ) → Fin n → ℂ}
    {O : Set (Fin N → ℂ)} (hΦ : AnalyticOnNhd ℂ Φ O) :
    DifferentiableOn ℂ (jacobianDet Φ) O := by
  by_cases hn : n = N
  · subst hn
    have hd : ∀ k j, DifferentiableOn ℂ (fun z => fderiv ℂ Φ z (Pi.single j 1) k) O := fun k j =>
      differentiableOn_pi.1 (hΦ.fderiv.differentiableOn.clm_apply (differentiableOn_const _)) k
    have hprod : ∀ (s : Finset (Fin n)) (g : Fin n → (Fin n → ℂ) → ℂ),
        (∀ i, DifferentiableOn ℂ (g i) O) → DifferentiableOn ℂ (fun z => ∏ i ∈ s, g i z) O := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        exact (hg a).mul ih
    have hsum : ∀ (s : Finset (Equiv.Perm (Fin n))) (g : Equiv.Perm (Fin n) → (Fin n → ℂ) → ℂ),
        (∀ i, DifferentiableOn ℂ (g i) O) → DifferentiableOn ℂ (fun z => ∑ i ∈ s, g i z) O := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hg a).add ih
    have heq : jacobianDet Φ =
        fun z => (Matrix.of fun i j : Fin n => fderiv ℂ Φ z (Pi.single j 1) i).det := by
      funext z
      simp only [jacobianDet, ↓reduceDIte, Fin.cast_eq_self]
    rw [heq]
    simp only [Matrix.det_apply', Matrix.of_apply]
    exact hsum _ _ fun σ => (differentiableOn_const _).mul (hprod _ _ fun i => hd _ _)
  · have heq : jacobianDet Φ = fun _ => 0 := by
      funext z
      simp only [jacobianDet, hn, ↓reduceDIte]
    rw [heq]
    exact differentiableOn_const 0

/-- The inverse function theorem: a holomorphic map whose Jacobian determinant at `z` is not zero is injective near `z`. -/
theorem exists_injOn_of_jacobianDet_ne_zero {N n : ℕ} {Φ : (Fin N → ℂ) → Fin n → ℂ}
    {O : Set (Fin N → ℂ)} (hΦ : AnalyticOnNhd ℂ Φ O) {z : Fin N → ℂ} (hz : z ∈ O)
    (h : jacobianDet Φ z ≠ 0) : ∃ S ∈ 𝓝 z, Set.InjOn Φ S := by
  by_cases hn : n = N
  · subst hn
    have hmat : LinearMap.toMatrix' (fderiv ℂ Φ z : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ) =
        Matrix.of fun i j => fderiv ℂ Φ z (Pi.single j 1) i := by
      ext i j
      rw [LinearMap.toMatrix'_apply, Matrix.of_apply, ContinuousLinearMap.coe_coe]
    have hdet : LinearMap.det (fderiv ℂ Φ z : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ) ≠ 0 := by
      rw [← LinearMap.det_toMatrix', hmat]
      simpa only [jacobianDet, ↓reduceDIte, Fin.cast_eq_self] using h
    let e := (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.2 hdet)).toContinuousLinearEquiv
    have hs : HasStrictFDerivAt Φ (e : (Fin n → ℂ) →L[ℂ] Fin n → ℂ) z := by
      convert (hΦ z hz).hasStrictFDerivAt using 1
      ext v : 1
      simp [e, LinearMap.equivOfIsUnitDet_apply]
    refine ⟨_, (hs.toOpenPartialHomeomorph Φ).open_source.mem_nhds
      hs.mem_toOpenPartialHomeomorph_source, ?_⟩
    simpa using (hs.toOpenPartialHomeomorph Φ).injOn
  · simp [jacobianDet, hn] at h

theorem isAnalyticSubset_empty (X : ReducedComplexSpace) : X.IsAnalyticSubset ∅ := fun _ =>
  ⟨⊤, trivial, 1, fun _ => 1, fun _ _ => ⟨fun h => h.elim, fun h => absurd (h 0) (by
    rw [map_one]
    exact (Ideal.ne_top_iff_one _).1 (IsLocalRing.maximalIdeal.isMaximal _).ne_top)⟩⟩

/-- **F2.** The identity of a space whose points are regular is a resolution. -/
theorem isResolution_id (X : ReducedComplexSpace) (hX : ∀ x, X.IsRegularAt x) :
    (𝟙 X : X ⟶ X).IsResolution := by
  refine ⟨hX, isProperMap_id, ∅, isAnalyticSubset_empty X, interior_empty, by simp,
    ⟨fun _ _ => Set.notMem_empty _, fun _ _ _ _ h => h, fun x _ => ⟨x, Set.notMem_empty _, rfl⟩⟩,
    fun _ _ => ⟨⊤, trivial, (⊤ : Opens X.toLocallyRingedSpace).isOpenEmbedding', fun y' _ => ?_⟩⟩
  change IsIso (LocallyRingedSpace.Hom.stalkMap (𝟙 X.toLocallyRingedSpace) y')
  rw [LocallyRingedSpace.stalkMap_id]
  exact (Iso.refl _).isIso_hom

/-- **F3.** No prime divisor is exceptional for the identity. -/
theorem not_isExceptional_id (X : ReducedComplexSpace) (E : X.PrimeDivisor) :
    ¬ (𝟙 X : X ⟶ X).IsExceptional E := fun h =>
  let ⟨_, hy⟩ := E.2.1.2.1
  h hy Set.univ univ_mem fun _ _ _ _ h => h

/-- **F3.** A space with terminal singularities is normal, so the cusp does not have terminal singularities. -/
theorem cuspComplexSpace_not_isTerminal : ¬ cuspComplexSpace.IsTerminal :=
  fun h => cuspComplexSpace_not_isNormal h.isNormal

end ReducedComplexSpace

namespace ComplexLocalModel

open ReducedComplexSpace

variable {n : ℕ} {V : Set (Fin n → ℂ)} (hV : IsOpen V)

/-- On an open set of `ℂⁿ`, the trivial line bundle is `ω^{[1]}`: the frame of the canonical bundle is `dz₁ ∧ ⋯ ∧ dzₙ` in the identity chart, and the units `h` are `1`. -/
def canonicalPowerFrame : (ofOpen hV).toReducedComplexSpace.CanonicalPowerFrame 1 where
  L := LineBundle.trivial ⊤
  K := LineBundle.trivial _
  n _ := n
  c _ := regularChartTop hV
  le_domain _ := le_top
  isCanonical _ _ p hp := ⟨id, Eventually.of_forall fun _ _ _ => rfl, by
    rw [jacobianDet_id]
    exact ReducedComplexSpace.hasValueAt_one _ p hp⟩
  h _ _ := 1
  h_L _ _ _ := by simp
  h_K _ _ _ := by simp

/-- **F2.** On an open set `V` of `ℂⁿ`, the discrepancy of each exceptional prime divisor of each resolution is positive. In a regular chart of the source, the coefficient of the pull-back of `dz₁ ∧ ⋯ ∧ dzₙ` is the Jacobian determinant of the map. It is holomorphic, and it vanishes on the exceptional prime divisors by the inverse function theorem. -/
theorem hasPositiveDiscrepancy {Y : ReducedComplexSpace} (f : Y ⟶ (ofOpen hV).toReducedComplexSpace)
    (hf : f.IsResolution) (E : Y.PrimeDivisor) (hE : f.IsExceptional E) :
    (canonicalPowerFrame hV).HasPositiveDiscrepancy f E := by
  obtain ⟨y, hyE⟩ := E.2.1.2.1
  obtain ⟨U, hyU, N, W, hW, e, he⟩ := hf.1 y
  let b : Y.RegularChart N := ⟨U, W, hW, e, he⟩
  let ψ : (ofOpen hW).toLocallyRingedSpace ⟶ (ofOpen hV).toLocallyRingedSpace :=
    b.iso.inv ≫ Y.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding ≫ f.toHom
  have hψ : ψ ≫ (ofOpen hV).structureMap = (ofOpen hW).structureMap := by
    change (b.iso.inv ≫ Y.toLocallyRingedSpace.ofRestrict _ ≫ f.toHom) ≫
      (ofOpen hV).toReducedComplexSpace.structureMap = _
    rw [Category.assoc, Category.assoc, f.comp_structureMap, ← b.iso_comp, Iso.inv_hom_id_assoc]
  have hbase : ∀ w : U, ψ.base (b.iso.hom.base w) = f.toHom.base w.1 := fun w => by
    have h2 : b.iso.inv.base (b.iso.hom.base w) = w := congr($(b.iso.hom_inv_id).base w)
    change f.toHom.base (b.iso.inv.base (b.iso.hom.base w)).1 = _
    rw [h2]
  obtain ⟨O, hO, hyO, Φ, hΦ, hΦeq⟩ :=
    exists_analyticOnNhd_base (ofOpen hV) (ofOpen hW) ψ hψ (b.iso.hom.base ⟨y, hyU⟩)
  have hcoord : ∀ w : U, b.coord w ∈ O →
      (f.toHom.base w.1 : (ofOpen hV).A).1 = Φ (b.coord w) := fun w hw => by
    rw [← hbase w]
    exact hΦeq _ hw
  refine ⟨y, hyE, ⟨f.toHom.base y, trivial⟩, N, b, hyU, O, fun z => jacobianDet Φ z ^ 1, trivial,
    hO, hyO, (differentiableOn_jacobianDet hΦ).pow 1, ?_, ?_⟩
  · intro w hw hwO hwE
    by_contra hne
    obtain ⟨S, hS, hinj⟩ := exists_injOn_of_jacobianDet_ne_zero hΦ hwO (by simpa using hne)
    obtain ⟨S', hS'S, hS', hwS'⟩ := mem_nhds_iff.1 hS
    refine hE hwE _ (b.image_mem_nhds (hO.inter hS') ⟨w, hw⟩ ⟨hwO, hwS'⟩) ?_
    rintro _ ⟨w₁, ⟨hw₁O, hw₁S⟩, rfl⟩ _ ⟨w₂, ⟨hw₂O, hw₂S⟩, rfl⟩ h12
    have hΦ12 : Φ (b.coord w₁) = Φ (b.coord w₂) := by
      rw [← hcoord w₁ hw₁O, ← hcoord w₂ hw₂O, h12]
    exact congrArg Subtype.val (b.coord_injective (hinj (hS'S hw₁S) (hS'S hw₂S) hΦ12))
  · intro w hw hwO _ _
    refine ⟨1, Φ, ReducedComplexSpace.hasValueAt_one _ _ _, ?_, (one_mul _).symm⟩
    filter_upwards [b.image_mem_nhds hO ⟨w, hw⟩ hwO]
    rintro _ ⟨w', hw'O, rfl⟩ _ _
    exact hcoord w' hw'O

/-- **F2.** An open set of `ℂⁿ` has terminal singularities: it is normal, the trivial line bundle is `ω^{[1]}`, and the discrepancies of the exceptional prime divisors of its resolutions are positive. -/
theorem ofOpen_isTerminal : (ofOpen hV).toReducedComplexSpace.IsTerminal :=
  ⟨ofOpen_isNormal hV, 1, canonicalPowerFrame hV, one_pos,
    fun _ f hf E hE => hasPositiveDiscrepancy hV f hf E hE⟩

end ComplexLocalModel

namespace ReducedComplexSpace

/-- The complex space `ℂ³`. -/
abbrev complexSpaceThree : ReducedComplexSpace :=
  (ComplexLocalModel.ofOpen (isOpen_univ : IsOpen (Set.univ : Set (Fin 3 → ℂ)))).toReducedComplexSpace

/-- **F2.** The complex space `ℂ³` has dimension three at each point. -/
theorem complexSpaceThree_dimAt (x : complexSpaceThree.toLocallyRingedSpace) :
    complexSpaceThree.dimAt x = 3 := by
  exact_mod_cast ComplexLocalModel.ofOpen_dimAt isOpen_univ x

/-- **F2.** The complex space `ℂ³` has terminal singularities. -/
theorem complexSpaceThree_isTerminal : complexSpaceThree.IsTerminal :=
  ComplexLocalModel.ofOpen_isTerminal isOpen_univ

/-- **F2.** The complex line has terminal singularities. -/
theorem complexLineComplexSpace_isTerminal : complexLineComplexSpace.IsTerminal :=
  ⟨complexLineComplexSpace_isNormal, 1, ComplexLocalModel.canonicalPowerFrame isOpen_univ, one_pos,
    fun _ f hf E hE => ComplexLocalModel.hasPositiveDiscrepancy isOpen_univ f hf E hE⟩

end ReducedComplexSpace

end MinimalModel

end
