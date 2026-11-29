/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.AffineLine
import MinimalModel.ForMathlib.HomogeneousLocalization
import MinimalModel.ForMathlib.ProjIntegral
import MinimalModel.ForMathlib.TopologicalKrullDim
import MinimalModel.ForMathlib.OpenImmersionStalk

/-!
# The projective line

This file makes the projective line `ℙ¹ = Proj k[X₀, X₁]` a normal variety over `k` (`MinimalModel.projectiveLine`). It is the first projective model of positive dimension.

* The structure morphism `ℙ¹ ⟶ Spec k` is proper (`MinimalModel.isProper_projectiveLine`).
* Two charts `𝔸¹ ⟶ ℙ¹` cover `ℙ¹` (`MinimalModel.chart`). The chart `i` is an open immersion onto the open set `Xᵢ ≠ 0`. It sends the coordinate `t` to `Xⱼ / Xᵢ`, where `j ≠ i`.
* `ℙ¹` has dimension one (`MinimalModel.projectiveLine_dim`).
* The points: every point other than the generic point is a prime divisor (`MinimalModel.coheight_eq_one_of_ne_genericPoint`). The prime divisors are the points of the chart `0` and the point `∞` (`MinimalModel.eq_infinity_or_mem_range_chart_zero`). The generic point is the only curve (`MinimalModel.instUniqueCurveProjectiveLine`).
* The function field: the chart `0` gives a `k`-algebra isomorphism of the function field of `ℙ¹` with the function field of `𝔸¹` (`MinimalModel.functionFieldAlgEquiv`). So the function field is a fraction field of `k[X]`.

The divisors, the degree and the intersection numbers of `ℙ¹` come in later files.
-/

universe u

open AlgebraicGeometry CategoryTheory Order HomogeneousLocalization

noncomputable section

namespace MinimalModel

section General

variable {k : Type u} [Field k] {X : NormalVariety k}

/-- The generic point of a normal variety has coheight zero: it is a maximal point in the specialization order. -/
theorem coheight_genericPoint : coheight (genericPoint X.toScheme) = 0 :=
  coheight_eq_zero.mpr fun z _ => genericPoint_specializes z

/-- Let `X` be a normal variety where every point other than the generic point has coheight one. Then the coheight of every point is at most one. -/
theorem coheight_le_one_of_forall (h : ∀ x : X.toScheme, x ≠ genericPoint X.toScheme → coheight x = 1)
    (x : X.toScheme) : coheight x ≤ 1 := by
  by_cases hx : x = genericPoint X.toScheme
  · rw [hx, coheight_genericPoint]; exact zero_le_one
  · rw [h x hx]

/-- Let `X` be a normal variety where every point other than the generic point has coheight one. Then every such point is minimal in the specialization order. -/
theorem isMin_of_forall (h : ∀ x : X.toScheme, x ≠ genericPoint X.toScheme → coheight x = 1)
    {x : X.toScheme} (hx : x ≠ genericPoint X.toScheme) : IsMin x := by
  intro w hw
  by_contra hxw
  have hlt : w < x := lt_of_le_not_ge hw hxw
  have h1 := (coheight_le_coe_iff (n := 1)).mp (coheight_le_one_of_forall h w) x hlt
  rw [h x hx] at h1
  exact lt_irrefl _ h1

/-- Let `X` be a normal variety where every point other than the generic point has coheight one, and where some point `x₀` is not the generic point. Then the generic point has height one. -/
theorem height_genericPoint_of_forall
    (h : ∀ x : X.toScheme, x ≠ genericPoint X.toScheme → coheight x = 1)
    {x₀ : X.toScheme} (hx₀ : x₀ ≠ genericPoint X.toScheme) :
    height (genericPoint X.toScheme) = 1 := by
  refine le_antisymm ((height_le_coe_iff (n := 1)).mpr fun y hy => ?_) ?_
  · have hy' : y ≠ genericPoint X.toScheme := hy.ne
    rw [height_eq_zero.mpr (isMin_of_forall h hy')]
    exact zero_lt_one
  · refine Order.one_le_iff_ne_zero.mpr (height_ne_zero.mpr fun hmin => hx₀ ?_)
    have hle : x₀ ≤ genericPoint X.toScheme := genericPoint_specializes x₀
    exact (Specializes.antisymm (hmin hle) hle).eq

/-- Let `X` be a normal variety where every point other than the generic point has coheight one. Then a point of height one is the generic point. -/
theorem eq_genericPoint_of_height_eq_one
    (h : ∀ x : X.toScheme, x ≠ genericPoint X.toScheme → coheight x = 1) {c : X.toScheme}
    (hc : height c = 1) : c = genericPoint X.toScheme := by
  by_contra hne
  rw [height_eq_zero.mpr (isMin_of_forall h hne)] at hc
  exact zero_ne_one hc

end General

section ProjectiveLine

attribute [local instance] MvPolynomial.gradedAlgebra

open MvPolynomial

variable (k : Type u) [Field k]

/-- The scheme `ℙ¹ = Proj k[X₀, X₁]`. -/
abbrev P1 : Scheme.{u} := Proj (grading2 k)

/-- The scheme `ℙ¹` is integral, because `k[X₀, X₁]` is a domain. -/
instance : IsIntegral (P1 k) :=
  Proj.isIntegral_of_isDomain (X_mem_grading2 k 0) one_pos (X_ne_zero 0)

/-- The structure morphism `ℙ¹ ⟶ Spec k`. -/
def P1Str : P1 k ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (grading2 k) ≫ Spec.map (grading2ZeroEquiv k).toCommRingCatIso.hom

/-- The structure morphism `ℙ¹ ⟶ Spec k` is proper, because `k[X₀, X₁]` is of finite type over its degree zero part `k`. -/
instance : IsProper (P1Str k) := by
  unfold P1Str
  infer_instance

/-- The ring isomorphism `A_(Xᵢ) ≅ k[t]` of the chart `i`. -/
def chartRingIso (i : Fin 2) :
    CommRingCat.of (Away (grading2 k) (X i)) ≅ CommRingCat.of (Polynomial k) :=
  (awayEquiv (k := k) i).symm.toCommRingCatIso

/-- The chart `Spec k[t] ⟶ ℙ¹` onto the open set `Xᵢ ≠ 0`. -/
def chartSpec (i : Fin 2) : Spec (CommRingCat.of (Polynomial k)) ⟶ P1 k :=
  Spec.map (chartRingIso k i).hom ≫ Proj.awayι (grading2 k) (X i) (X_mem_grading2 k i) one_pos

/-- The chart `Spec k[t] ⟶ ℙ¹` is an open immersion. -/
instance (i : Fin 2) : IsOpenImmersion (chartSpec k i) := by
  unfold chartSpec
  infer_instance

/-- The chart `𝔸¹ ⟶ ℙ¹` onto the open set `Xᵢ ≠ 0`. It sends the coordinate `t` to `Xⱼ / Xᵢ`, where `j ≠ i`. -/
def chart (i : Fin 2) : (affineLine k).toScheme ⟶ P1 k :=
  chartSpec k i

/-- The chart `𝔸¹ ⟶ ℙ¹` is an open immersion. -/
instance (i : Fin 2) : IsOpenImmersion (chart k i) :=
  inferInstanceAs (IsOpenImmersion (chartSpec k i))

/-- The range of the chart `i` is the open set `Xᵢ ≠ 0`. -/
theorem opensRange_chart (i : Fin 2) :
    (chart k i).opensRange = Proj.basicOpen (grading2 k) (X i) := by
  exact (Scheme.Hom.opensRange_comp_of_isIso (Spec.map (chartRingIso k i).hom)
    (Proj.awayι (grading2 k) (X i) (X_mem_grading2 k i) one_pos)).trans
    (Proj.opensRange_awayι _ _ _ _)

/-- The two charts cover `ℙ¹`. -/
theorem exists_mem_range_chart (x : P1 k) : ∃ i, x ∈ Set.range (chart k i) := by
  have h := Proj.iSup_basicOpen_eq_top' (grading2 k) (X : Fin 2 → MvPolynomial (Fin 2) k)
    (fun i => ⟨1, X_mem_grading2 k i⟩) (adjoin_range_X_grading2 k)
  have hx : x ∈ (⨆ i, Proj.basicOpen (grading2 k) (X i) : (P1 k).Opens) := by
    rw [h]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  refine ⟨i, ?_⟩
  rw [← opensRange_chart k i] at hi
  exact hi

/-- The chart `i` is a morphism over `k`. -/
theorem chart_comp_P1Str (i : Fin 2) : chart k i ≫ P1Str k = (affineLine k).str := by
  change chartSpec k i ≫ P1Str k = Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))
  rw [chartSpec, P1Str, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  change (awayEquiv i).symm (awayConst i a) = Polynomial.C a
  rw [RingEquiv.symm_apply_eq, awayEquiv_C]

/-- The scheme `ℙ¹` is normal, because the charts are open immersions from the normal scheme `𝔸¹`. -/
theorem isNormalScheme_P1 : IsNormalScheme (P1 k) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨i, y, rfl⟩ := exists_mem_range_chart k x
  have := (affineLine k).isNormal.isIntegrallyClosed_stalk y
  exact isIntegrallyClosed_stalk_of_isOpenImmersion (chart k i) y

/-- The projective line `ℙ¹ = Proj k[X₀, X₁]` as a normal variety over `k`. -/
def projectiveLine : NormalVariety k where
  toScheme := P1 k
  str := P1Str k
  compactSpace := QuasiCompact.compactSpace_of_compactSpace (P1Str k)
  isLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (P1Str k)
  isNormal := isNormalScheme_P1 k

/-- The structure morphism of the projective line is proper. -/
theorem isProper_projectiveLine : IsProper (projectiveLine k).str :=
  inferInstanceAs (IsProper (P1Str k))

/-- The affine line has topological Krull dimension one. -/
theorem topologicalKrullDim_affineLine : topologicalKrullDim (affineLine k).toScheme = 1 :=
  (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (Polynomial k)).trans
    (IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField k))

/-- The projective line has topological Krull dimension one, because the two charts cover it. -/
theorem topologicalKrullDim_projectiveLine : topologicalKrullDim (projectiveLine k).toScheme = 1 :=
  topologicalKrullDim_eq_of_isOpenEmbedding_cover (fun i : Fin 2 => chart k i)
    (fun i => (chart k i).isOpenEmbedding) (exists_mem_range_chart k)
    (fun _ => topologicalKrullDim_affineLine k)

/-- The projective line has dimension one. -/
theorem projectiveLine_dim : (projectiveLine k).dim = 1 := by
  unfold NormalVariety.dim
  rw [topologicalKrullDim_projectiveLine]
  rfl


/-! ### The points of the projective line -/

variable {k}

/-- A point of the affine line other than the generic point has coheight one: its prime ideal is a nonzero prime ideal of the principal ideal domain `k[X]`. -/
theorem coheight_affineLine_of_ne {y : (affineLine k).toScheme}
    (hy : y ≠ genericPoint (affineLine k).toScheme) : coheight y = 1 := by
  have h := idealHeight_eq_coheight (CommRingCat.of (Polynomial k)) y
  have hne : (toPrime y).asIdeal ≠ ⊥ := by
    intro hb
    apply hy
    have : IsDomain (CommRingCat.of (Polynomial k)) := inferInstanceAs (IsDomain (Polynomial k))
    change y = genericPoint (Spec (CommRingCat.of (Polynomial k)))
    rw [genericPoint_eq_bot_of_affine]
    exact PrimeSpectrum.ext hb
  obtain ⟨p, hp⟩ := Submodule.IsPrincipal.principal (toPrime y).asIdeal
  have hp' : (toPrime y).asIdeal = Ideal.span {p} := hp
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hne (by rw [hp', Ideal.span_singleton_eq_bot])
  have hpu : ¬ IsUnit p := fun hu =>
    (toPrime y).isPrime.ne_top (by rw [hp', Ideal.span_singleton_eq_top]; exact hu)
  have h1 : (toPrime y).asIdeal.height = 1 := by
    rw [hp']
    exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hp0) hpu
  exact h.symm.trans h1

/-- The point `0` of the affine line is not the generic point. -/
theorem zeroPoint_ne_genericPoint : zeroPoint k ≠ genericPoint (affineLine k).toScheme := by
  intro h
  have h1 := coheight_zeroPoint k
  rw [h, coheight_genericPoint (X := affineLine k)] at h1
  exact zero_ne_one h1

attribute [local instance] specializationOrder in
/-- The charts keep the coheight of a point. -/
theorem coheight_chart (i : Fin 2) (y : (affineLine k).toScheme) :
    coheight (chart k i y) = coheight y :=
  Topology.IsOpenEmbedding.coheight_eq (x := y) (chart k i) (chart k i).isOpenEmbedding

/-- The charts send the generic point to the generic point. -/
theorem chart_genericPoint (i : Fin 2) :
    chart k i (genericPoint (affineLine k).toScheme) = genericPoint (P1 k) :=
  genericPoint_eq_of_isOpenImmersion (chart k i)

/-- Every point of the projective line other than the generic point has coheight one. -/
theorem coheight_eq_one_of_ne_genericPoint (x : (projectiveLine k).toScheme)
    (hx : x ≠ genericPoint (projectiveLine k).toScheme) : coheight x = 1 := by
  obtain ⟨i, y, rfl⟩ := exists_mem_range_chart k x
  refine (coheight_chart i y).trans (coheight_affineLine_of_ne fun hy => hx ?_)
  rw [hy]
  exact chart_genericPoint i

/-- A point of the projective line is a prime divisor exactly when it is not the generic point. -/
theorem coheight_eq_one_iff (x : (projectiveLine k).toScheme) :
    coheight x = 1 ↔ x ≠ genericPoint (projectiveLine k).toScheme := by
  refine ⟨fun h hx => ?_, coheight_eq_one_of_ne_genericPoint x⟩
  rw [hx, coheight_genericPoint] at h
  exact zero_ne_one h

/-- The prime divisor of the projective line given by a prime divisor `Q` of the chart `i`. -/
def chartDivisor (i : Fin 2) (Q : PrimeDivisor (affineLine k)) : PrimeDivisor (projectiveLine k) :=
  ⟨chart k i Q.1, (coheight_chart i Q.1).trans Q.2⟩

variable (k) in
/-- The point `∞` of the projective line: the point `0` of the chart `1`, where `X₀ = 0`. -/
def infinityPoint : (projectiveLine k).toScheme := chart k 1 (zeroPoint k)

variable (k) in
/-- The prime divisor `[∞]` of the projective line. -/
def infinity : PrimeDivisor (projectiveLine k) := chartDivisor 1 (zeroDivisor k)

/-- The point of the prime divisor `[∞]` is `∞`. -/
theorem infinity_val : (infinity k).1 = infinityPoint k := rfl

/-- The point `∞` is not the generic point. -/
theorem infinityPoint_ne_genericPoint :
    infinityPoint k ≠ genericPoint (projectiveLine k).toScheme :=
  (coheight_eq_one_iff _).mp (infinity k).2

/-- The generic point of the projective line has height one. -/
theorem height_genericPoint_projectiveLine :
    height (genericPoint (projectiveLine k).toScheme) = 1 :=
  height_genericPoint_of_forall coheight_eq_one_of_ne_genericPoint infinityPoint_ne_genericPoint

/-- The generic point is the only curve on the projective line. -/
instance instUniqueCurveProjectiveLine : Unique (Curve (projectiveLine k)) where
  default := ⟨genericPoint _, height_genericPoint_projectiveLine⟩
  uniq c := Subtype.ext (eq_genericPoint_of_height_eq_one coheight_eq_one_of_ne_genericPoint c.2)

/-- The preimage of the open set `X₀ ≠ 0` under the chart `1` is the open set `t ≠ 0`. -/
theorem chart_one_preimage_basicOpen :
    chart k 1 ⁻¹ᵁ Proj.basicOpen (grading2 k) (X 0) =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k) := by
  change chartSpec k 1 ⁻¹ᵁ Proj.basicOpen (grading2 k) (X 0) = _
  rw [chartSpec, Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen (grading2 k)
    (X_mem_grading2 k 1) one_pos (X_mem_grading2 k 0) one_pos, SpecMap_preimage_basicOpen]
  congr 1
  change (awayEquiv (k := k) 1).symm _ = _
  rw [RingEquiv.symm_apply_eq, awayEquiv_X]
  apply val_injective
  simp [awayCoord, other]

/-- A point of the chart `1` lies in the open set `X₀ ≠ 0` exactly when `t` is not in its prime ideal. -/
theorem chart_one_mem_basicOpen_iff (y : (affineLine k).toScheme) :
    chart k 1 y ∈ Proj.basicOpen (grading2 k) (X 0) ↔ Polynomial.X ∉ (toPrime y).asIdeal := by
  change y ∈ chart k 1 ⁻¹ᵁ Proj.basicOpen (grading2 k) (X 0) ↔ _
  rw [chart_one_preimage_basicOpen]
  rfl

/-- A point of the projective line lies in the range of the chart `0` exactly when it lies in the open set `X₀ ≠ 0`. -/
theorem mem_range_chart_zero_iff (x : P1 k) :
    x ∈ Set.range (chart k 0) ↔ x ∈ Proj.basicOpen (grading2 k) (X 0) := by
  rw [← opensRange_chart k 0]
  rfl

/-- The point `∞` is not in the chart `0`. -/
theorem infinityPoint_notMem_range_chart_zero : infinityPoint k ∉ Set.range (chart k 0) := by
  intro h
  have h1 : chart k 1 (zeroPoint k) ∈ Proj.basicOpen (grading2 k) (X 0) :=
    (mem_range_chart_zero_iff (chart k 1 (zeroPoint k))).mp h
  rw [chart_one_mem_basicOpen_iff, toPrime_zeroPoint] at h1
  exact h1 (Ideal.subset_span rfl)

/-- A point of the projective line that is not in the chart `0` is the point `∞`. -/
theorem eq_infinityPoint_of_notMem {x : P1 k}
    (hx : x ∉ Set.range (chart k 0)) : x = infinityPoint k := by
  obtain ⟨i, hi⟩ := exists_mem_range_chart k x
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · exact absurd hi hx
  obtain ⟨y, rfl⟩ := hi
  rw [mem_range_chart_zero_iff, chart_one_mem_basicOpen_iff, not_not] at hx
  have hmax : (Ideal.span {Polynomial.X} : Ideal (Polynomial k)).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  have heq := hmax.eq_of_le (toPrime y).isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  have h' : toPrime y = toPrime (zeroPoint k) := PrimeSpectrum.ext heq.symm
  exact congrArg (chart k 1) h'

/-- Every prime divisor of the projective line is `[∞]` or comes from a prime divisor of the chart `0`. -/
theorem eq_infinity_or_mem_range_chart_zero (P : PrimeDivisor (projectiveLine k)) :
    P = infinity k ∨ ∃ Q : PrimeDivisor (affineLine k), P = chartDivisor 0 Q := by
  by_cases hP : P.1 ∈ Set.range (chart k 0)
  · obtain ⟨y, hy⟩ := hP
    have hQ : coheight y = 1 := by rw [← coheight_chart 0 y, hy]; exact P.2
    exact Or.inr ⟨⟨y, hQ⟩, Subtype.ext hy.symm⟩
  · exact Or.inl (Subtype.ext (eq_infinityPoint_of_notMem hP))

/-- The prime divisor `[∞]` does not come from the chart `0`. -/
theorem infinity_ne_chartDivisor_zero (Q : PrimeDivisor (affineLine k)) :
    infinity k ≠ chartDivisor 0 Q := fun h =>
  infinityPoint_notMem_range_chart_zero ⟨Q.1, (congrArg Subtype.val h).symm⟩

/-- The chart `i` is injective on prime divisors. -/
theorem chartDivisor_injective (i : Fin 2) : Function.Injective (chartDivisor (k := k) i) :=
  fun a b h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext ((chart k i).isOpenEmbedding.injective h')

/-! ### The function field of the projective line -/

variable (k)

/-- The isomorphism of the function field of `ℙ¹` with the function field of the chart `0`. It is the map of stalks at the generic point. -/
def functionFieldEquiv : FF (projectiveLine k) ≃+* FF (affineLine k) :=
  ((P1 k).presheaf.stalkCongr (.of_eq (chart_genericPoint 0))).symm.commRingCatIsoToRingEquiv.trans
    (stalkRingEquivOfIsOpenImmersion (chart k 0) (genericPoint (affineLine k).toScheme))

variable {k}

/-- The isomorphism `functionFieldEquiv` sends the germ of a global section `s` to the germ of the pull back of `s` by the chart `0`. -/
theorem functionFieldEquiv_germ (s : Γ(P1 k, ⊤)) :
    functionFieldEquiv k ((P1 k).presheaf.germ ⊤ (genericPoint (P1 k)) trivial s) =
      (affineLine k).toScheme.presheaf.germ ⊤ (genericPoint (affineLine k).toScheme) trivial
        ((chart k 0).appTop s) := by
  have h := Scheme.Hom.germ_stalkMap (chart k 0) ⊤ (genericPoint (affineLine k).toScheme) trivial
  have h' := TopCat.Presheaf.germ_stalkSpecializes (P1 k).presheaf (U := ⊤) trivial
    (Inseparable.of_eq (chart_genericPoint (k := k) 0)).specializes
  change ((chart k 0).stalkMap _).hom
    (((P1 k).presheaf.stalkSpecializes
      (Inseparable.of_eq (chart_genericPoint (k := k) 0)).specializes).hom ((P1 k).presheaf.germ ⊤ _ trivial s)) = _
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Category.assoc, h', h]
  rfl

/-- The isomorphism `functionFieldEquiv` is `k`-linear. -/
theorem functionFieldEquiv_algebraMap (c : k) :
    functionFieldEquiv k (algebraMap k (FF (projectiveLine k)) c) =
      algebraMap k (FF (affineLine k)) c := by
  change functionFieldEquiv k ((P1 k).presheaf.germ ⊤ (genericPoint (P1 k)) trivial
    ((P1Str k).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))) = _
  rw [functionFieldEquiv_germ, ← CommRingCat.comp_apply (P1Str k).appTop (chart k 0).appTop,
    ← Scheme.Hom.comp_appTop,
    chart_comp_P1Str]
  rfl

variable (k)

/-- The function field of `ℙ¹` is isomorphic to the function field of `𝔸¹` as a `k`-algebra. -/
def functionFieldAlgEquiv : FF (projectiveLine k) ≃ₐ[k] FF (affineLine k) :=
  { functionFieldEquiv k with commutes' := functionFieldEquiv_algebraMap }

/-- The function field of `ℙ¹` is a `k[X]`-algebra through the chart `0`. -/
instance : Algebra (Polynomial k) (FF (projectiveLine k)) :=
  ((functionFieldEquiv k).symm.toRingHom.comp
    (algebraMap (Polynomial k) (FF (affineLine k)))).toAlgebra

/-- The function field of `ℙ¹` is a fraction field of `k[X]`. -/
instance : IsFractionRing (Polynomial k) (FF (projectiveLine k)) :=
  IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors (Polynomial k))
    { (functionFieldEquiv k).symm with commutes' := fun _ => rfl }

/-- The rational function `X₁ / X₀` on the projective line: the coordinate of the chart `0`. -/
def P1coord : FF (projectiveLine k) := algebraMap (Polynomial k) (FF (projectiveLine k)) Polynomial.X

/-- The isomorphism `functionFieldEquiv` sends `X₁ / X₀` to the coordinate of `𝔸¹`. -/
theorem functionFieldEquiv_P1coord : functionFieldEquiv k (P1coord k) = coord k := by
  change functionFieldEquiv k ((functionFieldEquiv k).symm _) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

end ProjectiveLine

end MinimalModel
