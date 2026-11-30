/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.AffineLine
import MinimalModel.ForMathlib.HomogeneousLocalizationFin
import MinimalModel.ForMathlib.ProjIntegral
import MinimalModel.ForMathlib.TopologicalKrullDim
import MinimalModel.ForMathlib.OpenImmersionStalk

/-!
# The projective plane

This file makes the affine plane `𝔸² = Spec k[T₀, T₁]` and the projective plane `ℙ² = Proj k[X₀, X₁, X₂]` smooth normal varieties of dimension two over `k`. The projective plane is the first smooth projective surface of the project. It is the base for the checks F2 of the statements S11 and S12 on surfaces.

* The affine plane is a smooth normal variety of dimension two (`MinimalModel.affinePlane`, `MinimalModel.isSmooth_affinePlane`, `MinimalModel.affinePlane_dim`).
* The structure morphism `ℙ² ⟶ Spec k` is proper (`MinimalModel.isProper_projectivePlane`).
* Three charts `𝔸² ⟶ ℙ²` cover `ℙ²` (`MinimalModel.planeChart`). The chart `i` is an open immersion onto the open set `Xᵢ ≠ 0`. It sends the coordinate `Tⱼ` to `X_{s j} / Xᵢ`, where `s = Fin.succAbove i` lists the indices other than `i`.
* `ℙ²` is normal and smooth over `k` (`MinimalModel.isSmooth_projectivePlane`), and it has dimension two (`MinimalModel.projectivePlane_dim`).

The divisors, the intersection numbers and the canonical divisor of `ℙ²` come in later files.
-/

universe u

open AlgebraicGeometry CategoryTheory Order HomogeneousLocalization MvPolynomial.ProjSpace

noncomputable section

namespace MinimalModel

variable (k : Type u) [Field k]

/-! ## The affine plane -/

/-- The polynomial ring `k[T₀, T₁]` of the affine plane. -/
abbrev PlaneRing : Type u := MvPolynomial (Fin 2) k

/-- The stalks of `Spec k[T₀, T₁]` are integrally closed: each stalk is a localization of the unique factorization domain `k[T₀, T₁]`. -/
theorem isNormalScheme_affinePlane : IsNormalScheme (Spec (CommRingCat.of (PlaneRing k))) := by
  refine ⟨fun x => ?_⟩
  let p : PrimeSpectrum (PlaneRing k) := x
  exact isIntegrallyClosed_of_isLocalization (R := PlaneRing k)
    ((Spec.structureSheaf (PlaneRing k)).presheaf.stalk p)
    p.asIdeal.primeCompl (Ideal.primeCompl_le_nonZeroDivisors _)

instance : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (PlaneRing k)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- The affine plane `𝔸² = Spec k[T₀, T₁]` as a normal variety over `k`. -/
def affinePlane : NormalVariety k where
  toScheme := Spec (CommRingCat.of (PlaneRing k))
  str := Spec.map (CommRingCat.ofHom (algebraMap k (PlaneRing k)))
  isNormal := isNormalScheme_affinePlane k

/-- The affine plane is smooth over `k`, because `k[T₀, T₁]` is a smooth `k`-algebra. -/
instance smooth_affinePlane_str : Smooth (affinePlane k).str := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (PlaneRing k))))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  rw [CommRingCat.hom_ofHom, RingHom.smooth_algebraMap]
  exact ⟨inferInstance, inferInstance⟩

/-- The affine plane is smooth over `k`. -/
theorem isSmooth_affinePlane : (affinePlane k).IsSmooth :=
  smooth_affinePlane_str k

/-- The affine plane has topological Krull dimension two. -/
theorem topologicalKrullDim_affinePlane : topologicalKrullDim (affinePlane k).toScheme = 2 := by
  refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (PlaneRing k)).trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

/-- The affine plane has dimension two. -/
theorem affinePlane_dim : (affinePlane k).dim = 2 := by
  unfold NormalVariety.dim
  rw [topologicalKrullDim_affinePlane]
  rfl

/-! ## The projective plane -/

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The scheme `ℙ² = Proj k[X₀, X₁, X₂]`. -/
abbrev P2 : Scheme.{u} := Proj (grading k 2)

/-- The scheme `ℙ²` is integral, because `k[X₀, X₁, X₂]` is a domain. -/
instance : IsIntegral (P2 k) :=
  Proj.isIntegral_of_isDomain (X_mem_grading k 2 0) one_pos (MvPolynomial.X_ne_zero 0)

/-- The structure morphism `ℙ² ⟶ Spec k`. -/
def P2Str : P2 k ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (grading k 2) ≫ Spec.map (gradingZeroEquiv k 2).toCommRingCatIso.hom

/-- The structure morphism `ℙ² ⟶ Spec k` is proper, because `k[X₀, X₁, X₂]` is of finite type over its degree zero part `k`. -/
instance : IsProper (P2Str k) := by
  unfold P2Str
  infer_instance

/-- The ring isomorphism `A_(Xᵢ) ≅ k[T₀, T₁]` of the chart `i`. -/
def planeChartRingIso (i : Fin 3) :
    CommRingCat.of (Away (grading k 2) (MvPolynomial.X i)) ≅ CommRingCat.of (PlaneRing k) :=
  (awayEquiv (k := k) i).symm.toCommRingCatIso

/-- The chart `Spec k[T₀, T₁] ⟶ ℙ²` onto the open set `Xᵢ ≠ 0`. -/
def planeChartSpec (i : Fin 3) : Spec (CommRingCat.of (PlaneRing k)) ⟶ P2 k :=
  Spec.map (planeChartRingIso k i).hom ≫
    Proj.awayι (grading k 2) (MvPolynomial.X i) (X_mem_grading k 2 i) one_pos

/-- The chart `Spec k[T₀, T₁] ⟶ ℙ²` is an open immersion. -/
instance (i : Fin 3) : IsOpenImmersion (planeChartSpec k i) := by
  unfold planeChartSpec
  infer_instance

/-- The chart `𝔸² ⟶ ℙ²` onto the open set `Xᵢ ≠ 0`. It sends the coordinate `Tⱼ` to `X_{s j} / Xᵢ`, where `s = Fin.succAbove i`. -/
def planeChart (i : Fin 3) : (affinePlane k).toScheme ⟶ P2 k :=
  planeChartSpec k i

/-- The chart `𝔸² ⟶ ℙ²` is an open immersion. -/
instance (i : Fin 3) : IsOpenImmersion (planeChart k i) :=
  inferInstanceAs (IsOpenImmersion (planeChartSpec k i))

/-- The range of the chart `i` is the open set `Xᵢ ≠ 0`. -/
theorem opensRange_planeChart (i : Fin 3) :
    (planeChart k i).opensRange = Proj.basicOpen (grading k 2) (MvPolynomial.X i) :=
  (Scheme.Hom.opensRange_comp_of_isIso (Spec.map (planeChartRingIso k i).hom)
    (Proj.awayι (grading k 2) (MvPolynomial.X i) (X_mem_grading k 2 i) one_pos)).trans
    (Proj.opensRange_awayι _ _ _ _)

/-- The ranges of the three charts cover `ℙ²`. -/
theorem iSup_opensRange_planeChart : ⨆ i, (planeChart k i).opensRange = ⊤ := by
  simp_rw [opensRange_planeChart]
  exact Proj.iSup_basicOpen_eq_top' (grading k 2) (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) k)
    (fun i => ⟨1, X_mem_grading k 2 i⟩) (adjoin_range_X_grading k 2)

/-- The three charts cover `ℙ²`. -/
theorem exists_mem_range_planeChart (x : P2 k) : ∃ i, x ∈ Set.range (planeChart k i) := by
  have hx : x ∈ (⨆ i, (planeChart k i).opensRange : (P2 k).Opens) := by
    rw [iSup_opensRange_planeChart]; trivial
  exact TopologicalSpace.Opens.mem_iSup.mp hx

/-- The chart `i` is a morphism over `k`. -/
theorem planeChart_comp_P2Str (i : Fin 3) : planeChart k i ≫ P2Str k = (affinePlane k).str := by
  change planeChartSpec k i ≫ P2Str k = Spec.map (CommRingCat.ofHom (algebraMap k (PlaneRing k)))
  rw [planeChartSpec, P2Str, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  change (awayEquiv i).symm (awayConst i a) = MvPolynomial.C a
  rw [RingEquiv.symm_apply_eq, awayEquiv_C]

/-- The scheme `ℙ²` is normal, because the charts are open immersions from the normal scheme `𝔸²`. -/
theorem isNormalScheme_P2 : IsNormalScheme (P2 k) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨i, y, rfl⟩ := exists_mem_range_planeChart k x
  have := (affinePlane k).isNormal.isIntegrallyClosed_stalk y
  exact isIntegrallyClosed_stalk_of_isOpenImmersion (planeChart k i) y

/-- The projective plane `ℙ² = Proj k[X₀, X₁, X₂]` as a normal variety over `k`. -/
def projectivePlane : NormalVariety k where
  toScheme := P2 k
  str := P2Str k
  compactSpace := QuasiCompact.compactSpace_of_compactSpace (P2Str k)
  isLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (P2Str k)
  isNormal := isNormalScheme_P2 k

/-- The structure morphism of the projective plane is proper. -/
theorem isProper_projectivePlane : IsProper (projectivePlane k).str :=
  inferInstanceAs (IsProper (P2Str k))

/-- The projective plane is smooth over `k`, because the charts are open immersions from the smooth variety `𝔸²` and they cover `ℙ²`. -/
theorem isSmooth_projectivePlane : (projectivePlane k).IsSmooth := by
  change Smooth (P2Str k)
  have : IsZariskiLocalAtSource @Smooth :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (fun i => (planeChart k i).opensRange)
    (iSup_opensRange_planeChart k) fun i => ?_
  have e := IsOpenImmersion.isoOfRangeEq_inv_fac (planeChart k i)
    ((planeChart k i).opensRange.ι) (by simp)
  rw [← e, Category.assoc, planeChart_comp_P2Str]
  have := smooth_affinePlane_str k
  infer_instance

/-- The projective plane has topological Krull dimension two, because the three charts cover it. -/
theorem topologicalKrullDim_projectivePlane :
    topologicalKrullDim (projectivePlane k).toScheme = 2 :=
  topologicalKrullDim_eq_of_isOpenEmbedding_cover (fun i : Fin 3 => planeChart k i)
    (fun i => (planeChart k i).isOpenEmbedding) (exists_mem_range_planeChart k)
    (fun _ => topologicalKrullDim_affinePlane k)

/-- The projective plane has dimension two. -/
theorem projectivePlane_dim : (projectivePlane k).dim = 2 := by
  unfold NormalVariety.dim
  rw [topologicalKrullDim_projectivePlane]
  rfl

end MinimalModel
