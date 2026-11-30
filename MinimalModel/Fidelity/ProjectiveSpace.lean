/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectivePlane

/-!
# Affine space and projective space

This file makes the affine space `𝔸ⁿ = Spec k[T₀, ..., Tₙ₋₁]` and the projective space `ℙⁿ = Proj k[X₀, ..., Xₙ]` smooth normal varieties of dimension `n` over `k`. It is the start of the check F2 of S22 (`TerminationLc4Rational`) on `ℙ⁴`. The method is the method of `MinimalModel/Fidelity/ProjectivePlane.lean` for `ℙ²`, for each `n`.

* The affine space is a smooth normal variety of dimension `n` (`MinimalModel.affineSpace`, `MinimalModel.isSmooth_affineSpace`, `MinimalModel.affineSpace_dim`).
* The structure morphism `ℙⁿ ⟶ Spec k` is proper (`MinimalModel.isProper_projectiveSpace`).
* The `n + 1` charts `𝔸ⁿ ⟶ ℙⁿ` cover `ℙⁿ` (`MinimalModel.spaceChart`). The chart `i` is an open immersion onto the open set `Xᵢ ≠ 0`. It sends the coordinate `Tⱼ` to `X_{s j} / Xᵢ`, where `s = Fin.succAbove i` lists the indices other than `i`.
* `ℙⁿ` is normal and smooth over `k` (`MinimalModel.isSmooth_projectiveSpace`), and it has dimension `n` (`MinimalModel.projectiveSpace_dim`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order HomogeneousLocalization MvPolynomial.ProjSpace

noncomputable section

namespace MinimalModel

variable (k : Type u) [Field k] (n : ℕ)

/-! ## The affine space -/

/-- The polynomial ring `k[T₀, ..., Tₙ₋₁]` of the affine space. -/
abbrev SpaceRing : Type u := MvPolynomial (Fin n) k

/-- The stalks of `Spec k[T₀, ..., Tₙ₋₁]` are integrally closed: each stalk is a localization of the unique factorization domain `k[T₀, ..., Tₙ₋₁]`. -/
theorem isNormalScheme_affineSpace : IsNormalScheme (Spec (CommRingCat.of (SpaceRing k n))) := by
  refine ⟨fun x => ?_⟩
  let p : PrimeSpectrum (SpaceRing k n) := x
  exact isIntegrallyClosed_of_isLocalization (R := SpaceRing k n)
    ((Spec.structureSheaf (SpaceRing k n)).presheaf.stalk p)
    p.asIdeal.primeCompl (Ideal.primeCompl_le_nonZeroDivisors _)

instance : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (SpaceRing k n)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- The affine space `𝔸ⁿ = Spec k[T₀, ..., Tₙ₋₁]` as a normal variety over `k`. -/
def affineSpace : NormalVariety k where
  toScheme := Spec (CommRingCat.of (SpaceRing k n))
  str := Spec.map (CommRingCat.ofHom (algebraMap k (SpaceRing k n)))
  isNormal := isNormalScheme_affineSpace k n

/-- The affine space is smooth over `k`, because `k[T₀, ..., Tₙ₋₁]` is a smooth `k`-algebra. -/
instance smooth_affineSpace_str : Smooth (affineSpace k n).str := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (SpaceRing k n))))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  rw [CommRingCat.hom_ofHom, RingHom.smooth_algebraMap]
  exact ⟨inferInstance, inferInstance⟩

/-- The affine space is smooth over `k`. -/
theorem isSmooth_affineSpace : (affineSpace k n).IsSmooth :=
  smooth_affineSpace_str k n

/-- The affine space `𝔸ⁿ` has topological Krull dimension `n`. -/
theorem topologicalKrullDim_affineSpace : topologicalKrullDim (affineSpace k n).toScheme = n := by
  refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (SpaceRing k n)).trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

/-- The affine space `𝔸ⁿ` has dimension `n`. -/
theorem affineSpace_dim : (affineSpace k n).dim = n := by
  unfold NormalVariety.dim
  rw [topologicalKrullDim_affineSpace]
  rfl

/-! ## The projective space -/

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The scheme `ℙⁿ = Proj k[X₀, ..., Xₙ]`. -/
abbrev PSpace : Scheme.{u} := Proj (grading k n)

/-- The scheme `ℙⁿ` is integral, because `k[X₀, ..., Xₙ]` is a domain. -/
instance : IsIntegral (PSpace k n) :=
  Proj.isIntegral_of_isDomain (X_mem_grading k n 0) one_pos (MvPolynomial.X_ne_zero 0)

/-- The structure morphism `ℙⁿ ⟶ Spec k`. -/
def PSpaceStr : PSpace k n ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (grading k n) ≫ Spec.map (gradingZeroEquiv k n).toCommRingCatIso.hom

/-- The structure morphism `ℙⁿ ⟶ Spec k` is proper, because `k[X₀, ..., Xₙ]` is of finite type over its degree zero part `k`. -/
instance : IsProper (PSpaceStr k n) := by
  unfold PSpaceStr
  infer_instance

/-- The ring isomorphism `A_(Xᵢ) ≅ k[T₀, ..., Tₙ₋₁]` of the chart `i`. -/
def spaceChartRingIso (i : Fin (n + 1)) :
    CommRingCat.of (Away (grading k n) (MvPolynomial.X i)) ≅ CommRingCat.of (SpaceRing k n) :=
  (awayEquiv (k := k) i).symm.toCommRingCatIso

/-- The chart `Spec k[T₀, ..., Tₙ₋₁] ⟶ ℙⁿ` onto the open set `Xᵢ ≠ 0`. -/
def spaceChartSpec (i : Fin (n + 1)) : Spec (CommRingCat.of (SpaceRing k n)) ⟶ PSpace k n :=
  Spec.map (spaceChartRingIso k n i).hom ≫
    Proj.awayι (grading k n) (MvPolynomial.X i) (X_mem_grading k n i) one_pos

/-- The chart `Spec k[T₀, ..., Tₙ₋₁] ⟶ ℙⁿ` is an open immersion. -/
instance (i : Fin (n + 1)) : IsOpenImmersion (spaceChartSpec k n i) := by
  unfold spaceChartSpec
  infer_instance

/-- The chart `𝔸ⁿ ⟶ ℙⁿ` onto the open set `Xᵢ ≠ 0`. It sends the coordinate `Tⱼ` to `X_{s j} / Xᵢ`, where `s = Fin.succAbove i`. -/
def spaceChart (i : Fin (n + 1)) : (affineSpace k n).toScheme ⟶ PSpace k n :=
  spaceChartSpec k n i

/-- The chart `𝔸ⁿ ⟶ ℙⁿ` is an open immersion. -/
instance (i : Fin (n + 1)) : IsOpenImmersion (spaceChart k n i) :=
  inferInstanceAs (IsOpenImmersion (spaceChartSpec k n i))

/-- The range of the chart `i` is the open set `Xᵢ ≠ 0`. -/
theorem opensRange_spaceChart (i : Fin (n + 1)) :
    (spaceChart k n i).opensRange = Proj.basicOpen (grading k n) (MvPolynomial.X i) :=
  (Scheme.Hom.opensRange_comp_of_isIso (Spec.map (spaceChartRingIso k n i).hom)
    (Proj.awayι (grading k n) (MvPolynomial.X i) (X_mem_grading k n i) one_pos)).trans
    (Proj.opensRange_awayι _ _ _ _)

/-- The ranges of the `n + 1` charts cover `ℙⁿ`. -/
theorem iSup_opensRange_spaceChart : ⨆ i, (spaceChart k n i).opensRange = ⊤ := by
  simp_rw [opensRange_spaceChart]
  exact Proj.iSup_basicOpen_eq_top' (grading k n)
    (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k)
    (fun i => ⟨1, X_mem_grading k n i⟩) (adjoin_range_X_grading k n)

/-- The `n + 1` charts cover `ℙⁿ`. -/
theorem exists_mem_range_spaceChart (x : PSpace k n) : ∃ i, x ∈ Set.range (spaceChart k n i) := by
  have hx : x ∈ (⨆ i, (spaceChart k n i).opensRange : (PSpace k n).Opens) := by
    rw [iSup_opensRange_spaceChart]; trivial
  exact TopologicalSpace.Opens.mem_iSup.mp hx

/-- The chart `i` is a morphism over `k`. -/
theorem spaceChart_comp_PSpaceStr (i : Fin (n + 1)) :
    spaceChart k n i ≫ PSpaceStr k n = (affineSpace k n).str := by
  change spaceChartSpec k n i ≫ PSpaceStr k n =
    Spec.map (CommRingCat.ofHom (algebraMap k (SpaceRing k n)))
  rw [spaceChartSpec, PSpaceStr, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  change (awayEquiv i).symm (awayConst i a) = MvPolynomial.C a
  rw [RingEquiv.symm_apply_eq, awayEquiv_C]

/-- The scheme `ℙⁿ` is normal, because the charts are open immersions from the normal scheme `𝔸ⁿ`. -/
theorem isNormalScheme_PSpace : IsNormalScheme (PSpace k n) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨i, y, rfl⟩ := exists_mem_range_spaceChart k n x
  have := (affineSpace k n).isNormal.isIntegrallyClosed_stalk y
  exact isIntegrallyClosed_stalk_of_isOpenImmersion (spaceChart k n i) y

/-- The projective space `ℙⁿ = Proj k[X₀, ..., Xₙ]` as a normal variety over `k`. -/
def projectiveSpace : NormalVariety k where
  toScheme := PSpace k n
  str := PSpaceStr k n
  compactSpace := QuasiCompact.compactSpace_of_compactSpace (PSpaceStr k n)
  isLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (PSpaceStr k n)
  isNormal := isNormalScheme_PSpace k n

/-- The structure morphism of the projective space is proper. -/
theorem isProper_projectiveSpace : IsProper (projectiveSpace k n).str :=
  inferInstanceAs (IsProper (PSpaceStr k n))

/-- The projective space is smooth over `k`, because the charts are open immersions from the smooth variety `𝔸ⁿ` and they cover `ℙⁿ`. -/
theorem isSmooth_projectiveSpace : (projectiveSpace k n).IsSmooth := by
  change Smooth (PSpaceStr k n)
  have : IsZariskiLocalAtSource @Smooth :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (fun i => (spaceChart k n i).opensRange)
    (iSup_opensRange_spaceChart k n) fun i => ?_
  have e := IsOpenImmersion.isoOfRangeEq_inv_fac (spaceChart k n i)
    ((spaceChart k n i).opensRange.ι) (by simp)
  rw [← e, Category.assoc, spaceChart_comp_PSpaceStr]
  have := smooth_affineSpace_str k n
  infer_instance

/-- The projective space `ℙⁿ` has topological Krull dimension `n`, because the charts cover it. -/
theorem topologicalKrullDim_projectiveSpace :
    topologicalKrullDim (projectiveSpace k n).toScheme = n :=
  topologicalKrullDim_eq_of_isOpenEmbedding_cover (fun i : Fin (n + 1) => spaceChart k n i)
    (fun i => (spaceChart k n i).isOpenEmbedding) (exists_mem_range_spaceChart k n)
    (fun _ => topologicalKrullDim_affineSpace k n)

/-- The projective space `ℙⁿ` has dimension `n`. -/
theorem projectiveSpace_dim : (projectiveSpace k n).dim = n := by
  unfold NormalVariety.dim
  rw [topologicalKrullDim_projectiveSpace]
  rfl

end MinimalModel
