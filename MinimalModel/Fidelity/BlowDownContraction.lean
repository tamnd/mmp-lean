/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.BlowDown
import MinimalModel.Fidelity.BlowUpPlaneIntersection
import MinimalModel.Fidelity.ProjectivePlaneDivisors
import MinimalModel.Fidelity.ProjectivePlaneLength
import MinimalModel.ForMathlib.FunctionFieldSections

/-!
# The blow-down `F₁ ⟶ ℙ²` is a contraction

This file shows that the blow-down `π : F₁ ⟶ ℙ²` (`MinimalModel.blowDown`) is a contraction of the exceptional curve `E`. It is the second part of the check F4 of S22: the step from `(F₁, ½ E)` to `(ℙ², 0)` needs a birational extremal contraction with `π_* 𝒪_{F₁} = 𝒪_{ℙ²}`.

* On the charts `0` and `1` of `F₁`, `π` is the chart `1` or `2` of `ℙ²` (`MinimalModel.blowUpChart_blowDownLift_comp`). The preimage of the open set `D₊(X₁)` or `D₊(X₂)` of `ℙ²` is the chart, so `π` is an isomorphism over these open sets (`MinimalModel.isIso_blowDown_restrict`), and `π` is birational (`MinimalModel.isBirationalHom_blowDown`).
* The only point of `ℙ²` outside `D₊(X₁)` and `D₊(X₂)` is `[1 : 0 : 0]` (`MinimalModel.eq_of_notMem_planeChart`). It is a closed point, and `π` sends the generic point of `E` to it (`MinimalModel.blowDown_blowUpECurve_notMem`). So `π` contracts `E` (`MinimalModel.isContracted_blowDown_blowUpECurve`). A curve that meets the chart `0` or `1` of `F₁` is not contracted, because `π` is injective there, and the only curve outside these charts is `E`. So `E` is the only contracted curve (`MinimalModel.eq_blowUpECurve_of_isContracted`), and `π` is an extremal contraction (`MinimalModel.isExtremalContraction_blowDown`).
* A morphism of integral schemes that sends the generic point to the generic point gives a map of function fields (`MinimalModel.functionFieldMap`), and it is injective on sections (`MinimalModel.injective_app`).
* The map `π` is surjective on sections (`MinimalModel.surjective_blowDown_app`). A section `t` on `π⁻¹ U` gives a rational function `φ` on `ℙ²`. At the points of `D₊(X₁)` and `D₊(X₂)`, `π` is a local isomorphism, so `φ` is regular there. Each prime divisor of `ℙ²` meets `D₊(X₁)` or `D₊(X₂)` (`MinimalModel.exists_mem_range_planeChart_succ`), so `φ` is regular at `[1 : 0 : 0]` by the Hartogs property of `ℙ²`. So `π_* 𝒪_{F₁} = 𝒪_{ℙ²}` (`MinimalModel.isIso_blowDown_app`).
-/

universe u

open AlgebraicGeometry CategoryTheory Limits Order MvPolynomial.ProjSpace
open MvPolynomial (X C eval₂Hom eval₂Hom_C eval₂Hom_X')

noncomputable section

namespace MinimalModel

/-! ## A morphism that is an isomorphism over an open set -/

/-- Let `f : X ⟶ Y`, and let `i : W ⟶ X` and `j : W ⟶ Y` be open immersions with `i ≫ f = j`. If the preimage under `f` of the range of `j` is the range of `i`, then `f` is an isomorphism over the range of `j`. -/
theorem isIso_morphismRestrict_of_comp_eq {W X Y : Scheme.{u}} (f : X ⟶ Y) (i : W ⟶ X)
    (j : W ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j] (h : i ≫ f = j)
    (hpre : f ⁻¹ᵁ j.opensRange = i.opensRange) : IsIso (f ∣_ j.opensRange) := by
  let a := IsOpenImmersion.isoOfRangeEq i (f ⁻¹ᵁ j.opensRange).ι
    (by rw [Scheme.Opens.range_ι, hpre]; rfl)
  let b := IsOpenImmersion.isoOfRangeEq j j.opensRange.ι (by rw [Scheme.Opens.range_ι]; rfl)
  have e : a.hom ≫ f ∣_ j.opensRange = b.hom := by
    rw [← cancel_mono j.opensRange.ι, Category.assoc, morphismRestrict_ι,
      IsOpenImmersion.isoOfRangeEq_hom_fac_assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, h]
  have : f ∣_ j.opensRange = a.inv ≫ b.hom := by rw [← e, Iso.inv_hom_id_assoc]
  rw [this]
  infer_instance


/-! ## The map of function fields of a morphism -/

section FunctionField

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
  (hf : f (genericPoint X) = genericPoint Y)

/-- The map of function fields of a morphism `f : X ⟶ Y` of integral schemes that sends the generic point to the generic point. It is the map of stalks at the generic point. -/
def functionFieldMap : Y.functionField →+* X.functionField :=
  (Y.presheaf.stalkSpecializes (Inseparable.of_eq hf).specializes ≫
    f.stalkMap (genericPoint X)).hom

/-- The map `functionFieldMap f hf` is compatible with the maps of stalks. -/
theorem functionFieldMap_algebraMap (x : X) (a : Y.presheaf.stalk (f x)) :
    functionFieldMap f hf (algebraMap (Y.presheaf.stalk (f x)) Y.functionField a) =
      algebraMap (X.presheaf.stalk x) X.functionField (f.stalkMap x a) := by
  have h3 : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  have h2 : genericPoint Y ⤳ f x := (genericPoint_spec Y).specializes trivial
  change f.stalkMap (genericPoint X) (Y.presheaf.stalkSpecializes _
      (Y.presheaf.stalkSpecializes h2 a)) = X.presheaf.stalkSpecializes h3 (f.stalkMap x a)
  rw [TopCat.Presheaf.stalkSpecializes_comp_apply]
  exact f.stalkSpecializes_stalkMap_apply (genericPoint X) x h3 a

/-- The map `functionFieldMap f hf` sends the germ of a section `s` to the germ of `f.app U s`. -/
theorem functionFieldMap_germ (U : Y.Opens) [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] (s : Γ(Y, U)) :
    functionFieldMap f hf (Y.germToFunctionField U s) =
      X.germToFunctionField (f ⁻¹ᵁ U) (f.app U s) := by
  obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty (f ⁻¹ᵁ U)›
  have hx' : f x ∈ U := hx
  refine (congrArg (functionFieldMap f hf)
    (Scheme.algebraMap_germ_eq_germToFunctionField (X := Y) hx' s).symm).trans ?_
  rw [functionFieldMap_algebraMap, Scheme.Hom.germ_stalkMap_apply]
  exact Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx (f.app U s)

include hf in
theorem nonempty_preimage {U : Y.Opens} (hU : (U : Set Y).Nonempty) : Nonempty (f ⁻¹ᵁ U) := by
  refine ⟨⟨genericPoint X, ?_⟩⟩
  change f (genericPoint X) ∈ U
  rw [hf]
  exact ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by rwa [Set.univ_inter])

include hf in
/-- A morphism of integral schemes that sends the generic point to the generic point is injective on sections. -/
theorem injective_app (U : Y.Opens) : Function.Injective (f.app U) := by
  by_cases hU : (U : Set Y).Nonempty
  · have : Nonempty U := hU.to_subtype
    have := nonempty_preimage f hf hU
    intro a b h
    apply Scheme.germToFunctionField_injective Y U
    apply (functionFieldMap f hf).injective
    rw [functionFieldMap_germ, functionFieldMap_germ, h]
  · have : U = ⊥ := SetLike.coe_injective (Set.not_nonempty_iff_eq_empty.mp hU)
    subst this
    intro a b _
    exact Subsingleton.elim a b

end FunctionField

variable {k : Type u} [Field k]

/-! ## The charts `0` and `1` -/

section Charts

/-- A monomial of the chart `c` is outside a prime ideal when a monomial with at least the same variables is. -/
theorem torusMono_notMem_of_imp {c : Fin 4} {P : Ideal (PlaneRing k)} [P.IsPrime]
    {n m : Fin 4 → ℕ} (hn : torusMono k c n ∉ P)
    (h : ∀ t, m (blowUpIdx c t) ≠ 0 → n (blowUpIdx c t) ≠ 0) : torusMono k c m ∉ P := by
  intro hm
  refine hn ?_
  rcases Ideal.IsPrime.mem_or_mem ‹_› hm with h0 | h1
  · have hm0 : m (blowUpIdx c 0) ≠ 0 := fun e => by
      rw [e, pow_zero] at h0
      exact Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one _).mpr h0)
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _
      (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h0) _ (Nat.pos_of_ne_zero (h 0 hm0)))
  · have hm1 : m (blowUpIdx c 1) ≠ 0 := fun e => by
      rw [e, pow_zero] at h1
      exact Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one _).mpr h1)
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _
      (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h1) _ (Nat.pos_of_ne_zero (h 1 hm1)))

theorem torusMono_castSucc (c : Fin 4) : torusMono k c (blowUpGenVec c.castSucc) = 1 := by
  fin_cases c <;> simp [torusMono, blowUpGenVec, blowUpIdx]

/-- The image under the blow-down of a point of the chart `c` is in the chart `p` of `ℙ²` exactly when the coordinate `X_p` of the blow-down does not vanish there. -/
theorem blowDown_chart_mem_range {c : Fin 4} {p : Fin 3} {y : (affinePlane k).toScheme}
    (h : blowDown k (blowUpChart k c y) ∈ Set.range (planeChart k p)) :
    torusMono k c (blowUpGenVec (blowDownGen c p)) ∉ (toPlanePrime y).asIdeal := by
  have e : blowDown k (blowUpChart k c y) =
      planeChart k (blowDownIdx c) (Spec.map (CommRingCat.ofHom (blowDownPoly k c)) y) := by
    change (blowUpChart k c ≫ blowDown k) y = _
    rw [blowUpChart_comp_blowDown]
    rfl
  rw [e] at h
  by_cases hp : p = blowDownIdx c
  · subst hp
    rw [blowDownGen_idx, torusMono_castSucc]
    exact (Ideal.ne_top_iff_one _).mp (toPlanePrime y).isPrime.ne_top
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hp
    have h' := (planeChart_mem_range_iff (k := k) (blowDownIdx c) l
      (Spec.map (CommRingCat.ofHom (blowDownPoly k c)) y)).mp h
    change MvPolynomial.X l ∉
      (PrimeSpectrum.comap (blowDownPoly k c) (toPlanePrime y)).asIdeal at h'
    rwa [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, blowDownPoly, eval₂Hom_X'] at h'

/-- The chart of `F₁` over the chart `j + 1` of `ℙ²`, for `j = 0, 1`. -/
def blowDownLift : Fin 2 → Fin 4 := ![1, 0]

theorem blowDownPoly_blowDownLift (j : Fin 2) :
    blowDownPoly k (blowDownLift j) = RingHom.id _ := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
  · rw [blowDownPoly, eval₂Hom_C, RingHom.id_apply]
  · rw [blowDownPoly, eval₂Hom_X', RingHom.id_apply]
    fin_cases j <;> fin_cases l
    all_goals first
      | (change (X 0 ^ 1 * X 1 ^ 0 : PlaneRing k) = X 0; simp)
      | (change (X 0 ^ 0 * X 1 ^ 1 : PlaneRing k) = X 1; simp)

theorem blowDownIdx_blowDownLift (j : Fin 2) : blowDownIdx (blowDownLift j) = j.succ := by
  fin_cases j <;> rfl

/-- On the charts `0` and `1` of `F₁`, the blow-down is a chart of `ℙ²`. -/
theorem blowUpChart_blowDownLift_comp (j : Fin 2) :
    blowUpChart k (blowDownLift j) ≫ blowDown k = planeChart k j.succ := by
  rw [blowUpChart_comp_blowDown, blowDownPoly_blowDownLift, blowDownIdx_blowDownLift]
  exact (Spec.map_id _ ▸ Category.id_comp _ : _)

/-- A point of `F₁` over the chart `j + 1` of `ℙ²` is in the chart `blowDownLift j` of `F₁`. -/
theorem mem_range_blowUpChart_of_blowDown (j : Fin 2) {x : BlP2 k}
    (h : blowDown k x ∈ Set.range (planeChart k j.succ)) :
    x ∈ Set.range (blowUpChart k (blowDownLift j)) := by
  obtain ⟨c, y, rfl⟩ := exists_mem_range_blowUpChart k x
  have h1 := blowDown_chart_mem_range h
  rw [blowUpChart_mem_range_iff, monomial_expMap_eq_torusMono, blowUpGen_val]
  have key : ∀ (c : Fin 4) (j t : Fin 2), blowUpGenVec (blowDownLift j).castSucc (blowUpIdx c t) ≠ 0 →
      blowUpGenVec (blowDownGen c j.succ) (blowUpIdx c t) ≠ 0 := by
    decide
  exact torusMono_notMem_of_imp (P := (toPlanePrime y).asIdeal) h1 (key c j)

theorem preimage_blowDown_opensRange (j : Fin 2) :
    blowDown k ⁻¹ᵁ (planeChart k j.succ).opensRange =
      (blowUpChart k (blowDownLift j)).opensRange := by
  ext x
  refine ⟨fun h => mem_range_blowUpChart_of_blowDown j h, ?_⟩
  rintro ⟨y, rfl⟩
  exact ⟨y, by rw [← Scheme.Hom.comp_apply, blowUpChart_blowDownLift_comp]⟩

/-- The blow-down is an isomorphism over the charts `1` and `2` of `ℙ²`. -/
theorem isIso_blowDown_restrict (j : Fin 2) :
    IsIso (blowDown k ∣_ (planeChart k j.succ).opensRange) :=
  isIso_morphismRestrict_of_comp_eq _ _ _ (blowUpChart_blowDownLift_comp j)
    (preimage_blowDown_opensRange j)

end Charts

/-! ## The point `[1 : 0 : 0]` -/

section Point

/-- Two prime ideals of `k[T₀, T₁]` that contain `T₀` and `T₁` are equal: they are the kernel of the constant coefficient. -/
theorem eq_of_X_mem {P P' : Ideal (PlaneRing k)} [P.IsPrime] [P'.IsPrime]
    (h : ∀ l, (X l : PlaneRing k) ∈ P) (h' : ∀ l, (X l : PlaneRing k) ∈ P') : P = P' := by
  have key : ∀ (Q : Ideal (PlaneRing k)) [Q.IsPrime], (∀ l, (X l : PlaneRing k) ∈ Q) →
      ∀ f, f ∈ Q ↔ MvPolynomial.constantCoeff f = 0 := by
    intro Q _ hQ f
    have hs : f - C (MvPolynomial.constantCoeff f) ∈ Q := by
      have hle : Ideal.span (X '' Set.univ) ≤ Q := by
        rw [Ideal.span_le]
        rintro _ ⟨l, -, rfl⟩
        exact hQ l
      refine hle (MvPolynomial.mem_ideal_span_X_image.mpr fun m hm => ?_)
      have hm0 : m ≠ 0 := by
        rintro rfl
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_zero_C,
          ← MvPolynomial.constantCoeff_eq, sub_self] at hm
        exact hm rfl
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
      exact ⟨i, Set.mem_univ _, hi⟩
    refine ⟨fun hf => by_contra fun h0 => ?_, fun h0 => ?_⟩
    · have hC : C (MvPolynomial.constantCoeff f) ∈ Q := by
        have := Q.sub_mem hf hs
        rwa [sub_sub_cancel] at this
      exact Ideal.IsPrime.ne_top ‹_›
        (Ideal.eq_top_of_isUnit_mem _ hC ((isUnit_iff_ne_zero.mpr h0).map C))
    · rwa [h0, map_zero, sub_zero] at hs
  ext f
  rw [key P h, key P' h']

/-- A point of `ℙ²` outside the charts `1` and `2` is a point of the chart `0` where `T₀` and `T₁` vanish. -/
theorem exists_of_notMem_planeChart {z : P2 k} (h : ∀ j : Fin 2, z ∉ Set.range (planeChart k j.succ)) :
    ∃ w, planeChart k 0 w = z ∧ ∀ l, (X l : PlaneRing k) ∈ (toPlanePrime w).asIdeal := by
  obtain ⟨i, w, rfl⟩ := exists_mem_range_planeChart k z
  have hi : i = 0 := by
    by_contra hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
    exact h j ⟨w, rfl⟩
  subst hi
  refine ⟨w, rfl, fun l => ?_⟩
  by_contra hl
  exact h l ((planeChart_mem_range_iff 0 l w).mpr hl)

/-- The point `[1 : 0 : 0]` is the only point of `ℙ²` outside the charts `1` and `2`. -/
theorem eq_of_notMem_planeChart {z z' : P2 k} (h : ∀ j : Fin 2, z ∉ Set.range (planeChart k j.succ))
    (h' : ∀ j : Fin 2, z' ∉ Set.range (planeChart k j.succ)) : z = z' := by
  obtain ⟨w, rfl, hw⟩ := exists_of_notMem_planeChart h
  obtain ⟨w', rfl, hw'⟩ := exists_of_notMem_planeChart h'
  have e : toPlanePrime w = toPlanePrime w' := PrimeSpectrum.ext (eq_of_X_mem hw hw')
  exact congrArg (planeChart k 0) e

/-- Each prime divisor of `ℙ²` is in the chart `1` or in the chart `2`: the point `[1 : 0 : 0]` is not a prime divisor, because the line `X₁ = 0` passes through it. -/
theorem exists_mem_range_planeChart_succ (Q : PrimeDivisor (projectivePlane k)) :
    ∃ j : Fin 2, Q.1 ∈ Set.range (planeChart k j.succ) := by
  by_contra hQ
  push Not at hQ
  obtain ⟨w, hw, hX⟩ := exists_of_notMem_planeChart hQ
  have hle : (toPlanePrime (coordDivisor k 0).1).asIdeal ≤ (toPlanePrime w).asIdeal := by
    change Ideal.span {(X 0 : PlaneRing k)} ≤ _
    rw [Ideal.span_singleton_le_iff_mem]
    exact hX 0
  have hsp : (planeChartDivisor 0 (coordDivisor k 0)).1 ⤳ Q.1 := hw ▸
    ((PrimeSpectrum.le_iff_specializes _ _).mp hle).map (planeChart k 0).continuous
  rw [← PrimeDivisor.eq_of_specializes hsp] at hQ
  refine hQ 1 ((planeChart_mem_range_iff 0 1 _).mpr fun h => ?_)
  change (X 1 : PlaneRing k) ∈ Ideal.span {X 0} at h
  rw [Ideal.mem_span_singleton, MvPolynomial.X_dvd_X] at h
  exact absurd h (by decide)

/-- A point of `ℙ²` outside the charts `1` and `2` is closed. -/
theorem isClosed_singleton_of_notMem_planeChart {z : P2 k}
    (h : ∀ j : Fin 2, z ∉ Set.range (planeChart k j.succ)) : IsClosed ({z} : Set (P2 k)) := by
  have e : ({z} : Set (P2 k)) =
      (((planeChart k 1).opensRange ⊔ (planeChart k 2).opensRange : (P2 k).Opens) : Set (P2 k))ᶜ := by
    ext z'
    simp only [Set.mem_singleton_iff, Set.mem_compl_iff, TopologicalSpace.Opens.coe_sup,
      Set.mem_union, Scheme.Hom.coe_opensRange, not_or]
    refine ⟨fun e => e ▸ ⟨h 0, h 1⟩, fun hz' => eq_of_notMem_planeChart ?_ h⟩
    intro j
    fin_cases j
    · exact hz'.1
    · exact hz'.2
  rw [e]
  exact (TopologicalSpace.Opens.isOpen _).isClosed_compl

/-- The blow-down maps `E` to the point `[1 : 0 : 0]`, outside the charts `1` and `2`. -/
theorem blowDown_blowUpECurve_notMem (j : Fin 2) :
    blowDown k (blowUpECurve k).1 ∉ Set.range (planeChart k j.succ) := fun h => by
  have := eq_of_mem_range_blowUpECurve (mem_range_blowUpChart_of_blowDown j h)
  fin_cases j <;> simp [blowDownLift] at this

end Point

/-! ## The contracted curves -/

section Contracted

/-- The blow-down contracts the exceptional curve `E`. -/
theorem isContracted_blowDown_blowUpECurve :
    IsContracted (X := blowUpPlane k) (blowDown k) (blowUpECurve k) :=
  isClosed_singleton_of_notMem_planeChart blowDown_blowUpECurve_notMem

/-- The blow-down contracts only the exceptional curve `E`. Off `E`, the blow-down is injective near the generic point of a curve, so it does not map the curve to a point. -/
theorem eq_blowUpECurve_of_isContracted {C : Curve (blowUpPlane k)}
    (hC : IsContracted (X := blowUpPlane k) (blowDown k) C) : C = blowUpECurve k := by
  by_cases hm : ∃ j : Fin 2, C.1 ∈ Set.range (blowUpChart k (blowDownLift j))
  · exfalso
    obtain ⟨j, w, hw⟩ := hm
    have hne : ¬IsMin C.1 := fun h => by
      have := height_eq_zero.mpr h
      rw [C.2] at this
      exact one_ne_zero this
    obtain ⟨y, hy⟩ := not_isMin_iff.mp hne
    have hsp : C.1 ⤳ y := Scheme.le_iff_specializes.mp hy.le
    have hfy : blowDown k y = blowDown k C.1 := by
      have := specializes_iff_mem_closure.mp (hsp.map (blowDown k).continuous)
      have hcl : closure ({blowDown k C.1} : Set (P2 k)) = {blowDown k C.1} := hC.closure_eq
      rwa [hcl, Set.mem_singleton_iff] at this
    have hz : ∀ v, blowDown k (blowUpChart k (blowDownLift j) v) = planeChart k j.succ v := fun v => by
      rw [← Scheme.Hom.comp_apply, blowUpChart_blowDownLift_comp]
    obtain ⟨w', hw'⟩ := mem_range_blowUpChart_of_blowDown j
      (hfy ▸ hw ▸ ⟨w, (hz w).symm⟩ : blowDown k y ∈ Set.range (planeChart k j.succ))
    have e : w' = w := (planeChart k j.succ).isOpenEmbedding.injective (by
      rw [← hz, ← hz, hw', hw, hfy])
    rw [← hw', e, hw] at hy
    exact hy.ne rfl
  · push Not at hm
    have h0 := hm 1
    rw [mem_range_blowUpChart_iff_forall] at h0
    push Not at h0
    obtain ⟨P, hP, hP0⟩ := h0
    rw [blowUpTorus_apply] at hP0
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP0
    have hxP : blowUpTorusPrime k x = P := by
      by_contra hne
      rw [Finsupp.single_eq_of_ne' hne, mul_zero] at hx
      exact hx rfl
    have hx0 : blowUpGenVec (blowDownLift 1).castSucc x ≠ 0 := fun h => by
      rw [h, Nat.cast_zero, zero_mul] at hx
      exact hx rfl
    have hP1 : height P.1 = 1 → P.1 = C.1 := fun h1 => by
      refine by_contra fun hne => ?_
      have hlt : C.1 < P.1 := (Scheme.le_iff_specializes.mpr hP).lt_of_not_ge fun hge =>
        hne (hP.antisymm (Scheme.le_iff_specializes.mp hge)).eq
      have := height_strictMono hlt (by rw [C.2]; exact ENat.one_lt_top)
      rw [C.2, h1] at this
      exact lt_irrefl _ this
    subst hxP
    have hx23 : x = 2 ∨ x = 3 := by
      revert hx0
      fin_cases x <;> decide
    rcases hx23 with rfl | rfl
    · rw [blowUpTorusPrime_two] at hP1
      have := hP1 height_blowUpFibre
      exact absurd (this ▸ (blowUpTorusPrime_mem_iff (k := k) 1 2).mpr rfl) (hm 0)
    · rw [blowUpTorusPrime_three] at hP1
      exact (Subtype.ext (hP1 height_blowUpExceptional)).symm

/-- The blow-down is an extremal contraction: it contracts the curve `E` only. -/
theorem isExtremalContraction_blowDown (I : IntersectionData (blowUpPlane k)) :
    IsExtremalContraction I (X := blowUpPlane k) (blowDown k) :=
  ⟨blowUpECurve k, isContracted_blowDown_blowUpECurve, fun C hC =>
    ⟨1, one_pos, by rw [eq_blowUpECurve_of_isContracted hC, one_smul]⟩⟩

/-- The blow-down is birational: it is an isomorphism over the chart `1` of `ℙ²`. -/
theorem isBirationalHom_blowDown : IsBirationalHom (blowDown k) :=
  ⟨(planeChart k (0 : Fin 2).succ).opensRange, Set.range_nonempty _, isIso_blowDown_restrict 0⟩

end Contracted

/-! ## The sections -/

section Sections

/-- The blow-down sends the generic point of `F₁` to the generic point of `ℙ²`. -/
theorem blowDown_genericPoint : blowDown k (genericPoint (BlP2 k)) = genericPoint (P2 k) := by
  rw [← genericPoint_eq_of_isOpenImmersion (blowUpChart k (blowDownLift 0)), ← Scheme.Hom.comp_apply,
    blowUpChart_blowDownLift_comp, genericPoint_eq_of_isOpenImmersion]

/-- The blow-down is a local isomorphism at the points of the charts `0` and `1` of `F₁`. -/
theorem isIso_stalkMap_blowDown (j : Fin 2) (w : (affinePlane k).toScheme) :
    IsIso ((blowDown k).stalkMap (blowUpChart k (blowDownLift j) w)) := by
  have h : IsIso ((blowUpChart k (blowDownLift j) ≫ blowDown k).stalkMap w) := by
    rw [Scheme.Hom.stalkMap_congr_hom _ _ (blowUpChart_blowDownLift_comp j)]
    infer_instance
  rw [Scheme.Hom.stalkMap_comp] at h
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance h

/-- The blow-down is surjective on sections. A section `t` over `π⁻¹ U` gives a rational function on `ℙ²`. It is regular on `U` away from `[1 : 0 : 0]`, because `π` is an isomorphism there. It is regular at `[1 : 0 : 0]` by the Hartogs property of `ℙ²`. -/
theorem surjective_blowDown_app (U : (P2 k).Opens) : Function.Surjective ((blowDown k).app U) := by
  intro t
  by_cases hU : (U : Set (P2 k)).Nonempty
  swap
  · have : U = ⊥ := SetLike.coe_injective (Set.not_nonempty_iff_eq_empty.mp hU)
    subst this
    have : Subsingleton Γ(BlP2 k, blowDown k ⁻¹ᵁ ⊥) :=
      CommRingCat.subsingleton_of_isTerminal ((BlP2 k).sheaf.isTerminalOfEqEmpty rfl)
    exact ⟨0, Subsingleton.elim _ _⟩
  have : Nonempty U := hU.to_subtype
  have := nonempty_preimage (blowDown k) blowDown_genericPoint hU
  let Φ := functionFieldMap (blowDown k) blowDown_genericPoint
  have hloc : ∀ (j : Fin 2) (w : (affinePlane k).toScheme),
      blowDown k (blowUpChart k (blowDownLift j) w) ∈ U →
      ∃ a : (P2 k).presheaf.stalk (blowDown k (blowUpChart k (blowDownLift j) w)),
        Φ (algebraMap _ _ a) = (BlP2 k).germToFunctionField _ t := by
    intro j w hw
    have := isIso_stalkMap_blowDown (k := k) j w
    obtain ⟨a, ha⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp this).2
      ((BlP2 k).presheaf.germ _ _ hw t)
    refine ⟨a, ?_⟩
    rw [functionFieldMap_algebraMap, ha]
    exact Scheme.algebraMap_germ_eq_germToFunctionField (X := BlP2 k) hw t
  have hz : ∀ (j : Fin 2) (w : (affinePlane k).toScheme),
      blowDown k (blowUpChart k (blowDownLift j) w) = planeChart k j.succ w := fun j w => by
    rw [← Scheme.Hom.comp_apply, blowUpChart_blowDownLift_comp]
  obtain ⟨y₀, hy₀⟩ := hU
  have hη : blowDown k (blowUpChart k (blowDownLift 0) (genericPoint _)) ∈ U := by
    rw [hz, genericPoint_eq_of_isOpenImmersion]
    exact ((genericPoint_spec _).mem_open_set_iff U.isOpen).mpr ⟨y₀, trivial, hy₀⟩
  obtain ⟨a₀, ha₀⟩ := hloc 0 _ hη
  set φ : (P2 k).functionField := algebraMap _ _ a₀ with hφ
  have hmem : ∀ y ∈ U, (∃ j : Fin 2, y ∈ Set.range (planeChart k j.succ)) →
      φ ∈ stalkSubring (X := projectivePlane k) y := by
    rintro _ hy ⟨j, w, rfl⟩
    rw [← hz] at hy ⊢
    obtain ⟨a, ha⟩ := hloc j w hy
    exact ⟨a, Φ.injective (ha.trans ha₀.symm)⟩
  have hall : ∀ y ∈ U, φ ∈ stalkSubring (X := projectivePlane k) y := by
    intro y hy
    by_cases hV : ∃ j : Fin 2, y ∈ Set.range (planeChart k j.succ)
    · exact hmem y hy hV
    by_cases hφ0 : φ = 0
    · rw [hφ0]
      exact zero_mem _
    refine isHartogsAt_projectivePlane y φ hφ0 fun Q hQ => ?_
    exact (mem_stalkSubring_iff Q hφ0).mp
      (hmem Q.1 (hQ.mem_open U.isOpen hy) (exists_mem_range_planeChart_succ Q))
  obtain ⟨s, hs⟩ := Scheme.exists_germToFunctionField_eq U φ hall
  refine ⟨s, Scheme.germToFunctionField_injective (BlP2 k) _ ?_⟩
  rw [← functionFieldMap_germ (blowDown k) blowDown_genericPoint, hs]
  exact ha₀

/-- The blow-down is an isomorphism on sections: `π_* 𝒪_{F₁} = 𝒪_{ℙ²}`. -/
theorem isIso_blowDown_app (U : (P2 k).Opens) : IsIso ((blowDown k).app U) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨injective_app _ blowDown_genericPoint U, surjective_blowDown_app U⟩

end Sections

end MinimalModel
