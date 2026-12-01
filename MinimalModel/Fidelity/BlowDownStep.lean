/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.BlowDownContraction
import MinimalModel.Fidelity.BlowUpPlaneCanonical
import MinimalModel.Fidelity.KleimanVariants

/-!
# A step of a program: the blow-down `(F₁, ½ E) ⟶ (ℙ², 0)`

This file shows that the blow-down `π : F₁ ⟶ ℙ²` is a step of a program, the check F4 for S22. The source is the pair `(F₁, ½ E)`, with the canonical divisor `K = -2 E - 3 F` and the boundary `½ E`. The target is the pair `(ℙ², 0)`. The base is `Z = ℙ²`, with `f = π` and `g` the identity, so the step is a divisorial contraction.

* `IsRelAmple.of_str`: a divisor that is ample relative to `X ⟶ Spec k` is ample relative to each morphism `X ⟶ Z` of varieties.
* `exists_primeDivisor_notMem`: each affine open set of `ℙ²` misses a prime divisor. So each divisor is ample relative to the identity of `ℙ²` (`isRelAmple_id_projectivePlane`), and the identity is a small contraction with `K_{ℙ²}` ample over it.
* `neg_blowUpHalfPair_KΔ`: `-(K + ½ E) = 3/2 (E + 2 F)`, and `E + 2 F` is ample on `F₁`.
* `dot_blowUpHalfPair_KΔ_exceptional_neg`: `(K + ½ E) · E = -3/2 < 0` with the intersection numbers of `F₁`.
* `exists_blowDown_eq`: each prime divisor of `ℙ²` is the image of a prime divisor of `F₁` other than `E`, which gives the strict transform of the boundary.
* `isMMPStep_blowUpHalfPairModel`: the assembled step `IsMMPStep (F₁, ½ E) (ℙ², 0)`.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## Ampleness relative to a morphism -/

section Restrict

/-- Let `f : X ⟶ Z` be a morphism of varieties. A divisor that is ample relative to `X ⟶ Spec k` is ample relative to `f`. The nonvanishing locus `U` of a section on `X` is affine, and `Z` is separated, so `U ∩ f⁻¹ V` is affine for each affine open set `V` of `Z`. -/
theorem IsRelAmple.of_str {X Z : NormalVariety k} (f : X.toScheme ⟶ Z.toScheme) {D : Divisor ℤ X}
    (hD : IsRelAmple D X.str) : IsRelAmple D f := by
  refine ⟨hD.1, fun V hV => ⟨hD.1, fun x hx => ?_⟩⟩
  have hall : ∀ y : X.toScheme, y ∈ X.str ⁻¹ᵁ ⊤ := fun _ => trivial
  obtain ⟨m, hm, φ, E, hdiv, hE, hxE, U, hU, hUE⟩ := (hD.2 ⊤ (isAffineOpen_top _)).2 x (hall x)
  refine ⟨m, hm, φ, E, hdiv.mono fun y _ => hall y, fun P _ => hE P (hall _), ⟨hx, hxE.2⟩,
    U ⊓ f ⁻¹ᵁ V, ?_, ?_⟩
  · have : IsAffine U := hU
    have : IsAffineHom (U.ι ≫ f) := IsAffineHom.of_comp _ Z.str
    have h := (hV.preimage (U.ι ≫ f)).image_of_isOpenImmersion U.ι
    rwa [Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι] at h
  · ext y
    change y ∈ (U : Set X.toScheme) ∧ y ∈ f ⁻¹ᵁ V ↔ _
    rw [hUE]
    exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨⟨hall y, h1⟩, h2⟩⟩

end Restrict

/-! ## The identity of `ℙ²` -/

section Identity

/-- Each affine open set `V` of `ℙ²` misses a prime divisor. Otherwise each section on `V` is a rational function with no pole, so it is a constant. Then the ring of sections on `V` is the field `k`, and `V` has only one point. But `V` contains two different prime divisors. -/
theorem exists_primeDivisor_notMem {V : (projectivePlane k).toScheme.Opens} (hV : IsAffineOpen V) :
    ∃ Q : PrimeDivisor (projectivePlane k), Q.1 ∉ V := by
  by_contra h
  push Not at h
  have : Nonempty V := ⟨⟨(planeLine k 0).1, h _⟩⟩
  have hconst : ∀ t : Γ((projectivePlane k).toScheme, V), ∃ c : k,
      (projectivePlane k).toScheme.germToFunctionField V t = algebraMap k _ c := by
    intro t
    by_cases ht : (projectivePlane k).toScheme.germToFunctionField V t = 0
    · exact ⟨0, by rw [ht, map_zero]⟩
    · exact exists_eq_algebraMap_of_ordAt_nonneg (n := 1) ht fun P =>
        (mem_stalkSubring_iff P ht).mp
          ⟨_, Scheme.algebraMap_germ_eq_germToFunctionField _ (h P) t⟩
  let ψ : k →+* Γ((projectivePlane k).toScheme, V) :=
    ((projectivePlane k).toScheme.presheaf.map (homOfLE le_top : V ⟶ ⊤).op).hom.comp
      (projectivePlane k).toΓ
  have hψ : ∀ c : k, (projectivePlane k).toScheme.germToFunctionField V (ψ c) = algebraMap k _ c :=
    fun c => by
      simp only [ψ, RingHom.comp_apply, Scheme.germToFunctionField, TopCat.Presheaf.germ_res_apply]
      rfl
  have hsurj : Function.Surjective ψ := by
    intro t
    obtain ⟨c, hc⟩ := hconst t
    exact ⟨c, Scheme.germToFunctionField_injective _ _ ((hψ c).trans hc.symm)⟩
  have hfield : IsField Γ((projectivePlane k).toScheme, V) :=
    MulEquiv.isField (Field.toIsField k) (RingEquiv.ofBijective ψ ⟨ψ.injective, hsurj⟩).symm
  have h2 := hV.subsingleton_of_isField hfield (h (planeLine k 0))
    (h (planeChartDivisor 0 (coordDivisor k 0)))
  exact planeLine_notMem 0 ⟨_, h2.symm⟩

/-- Each divisor `D` of `ℙ²` is ample relative to the identity of `ℙ²`. Let `V` be an affine open set, and let `Q` be a prime divisor that misses `V`. Then `deg Q · D` is linearly equivalent to `deg D · Q`, which is zero on `V`. So `V` is the nonvanishing locus of a section of `deg Q · D` on `V`. -/
theorem isRelAmple_id_projectivePlane (D : Divisor ℤ (projectivePlane k)) :
    IsRelAmple D (𝟙 (projectivePlane k).toScheme) := by
  classical
  refine ⟨isCartier_projectivePlane D, fun V hV => ⟨isCartier_projectivePlane D, fun x hx => ?_⟩⟩
  obtain ⟨Q, hQ⟩ := exists_primeDivisor_notMem (k := k) hV
  set E : Divisor ℤ (projectivePlane k) := planeDegree k D • Finsupp.single Q 1 with hE
  have hzero : ∀ P : PrimeDivisor (projectivePlane k), P.1 ∈ V → E P = 0 := fun P hP => by
    rw [hE, Finsupp.smul_apply, Finsupp.single_eq_of_ne' (fun h => hQ (by rw [h]; exact hP)), smul_zero]
  have hnv : nonvanishing E (𝟙 (projectivePlane k).toScheme ⁻¹ᵁ V) = (V : Set _) := by
    ext y
    exact ⟨fun h => h.1, fun hy => ⟨hy, fun P hP => hzero P (hP.mem_open V.isOpen hy)⟩⟩
  obtain ⟨φ, hφ⟩ := (isPrincipal_sub_iff E ((primeDegree Q : ℕ) • D)).mpr (by
    rw [hE, map_zsmul, map_nsmul, planeDegree_single, smul_eq_mul, nsmul_eq_mul]
    ring)
  refine ⟨primeDegree Q, primeDegree_pos Q, φ, E, ?_, fun P hP => (hzero P hP).ge, ?_, V, hV, hnv.symm⟩
  · rw [natCast_zsmul]
    exact hφ.mono (Set.subset_univ _)
  · rw [hnv]
    exact hx

/-- The identity of `ℙ²` is a contraction. -/
theorem isContraction_id_projectivePlane :
    IsContraction (𝟙 (projectivePlane k).toScheme : _ ⟶ (projectivePlane k).toScheme) :=
  ⟨⟨inferInstance, 0, isRelAmple_id_projectivePlane 0⟩, fun _ => inferInstance⟩

/-- The identity of `ℙ²` is small. -/
theorem isSmallHom_id_projectivePlane :
    IsSmallHom (𝟙 (projectivePlane k).toScheme : _ ⟶ (projectivePlane k).toScheme) :=
  ⟨⟨⊤, ⟨(planeLine k 0).1, trivial⟩, inferInstance⟩, fun _ => ⟨⊤, trivial, inferInstance⟩⟩

/-- The canonical divisor of `ℙ²` is ample relative to the identity of `ℙ²`. -/
theorem isRAmpleOver_id_projectivePlanePair :
    IsRAmpleOver (projectivePlanePair k).KΔ (𝟙 (projectivePlane k).toScheme) := by
  refine ⟨1, fun _ => 1, fun _ => (projectivePlaneCanonical k).K, one_pos, fun _ => one_pos,
    fun _ => isRelAmple_id_projectivePlane _, ?_⟩
  rw [RLinEquiv, Fin.sum_univ_one, one_smul, Pair.KΔ, projectivePlanePair, add_zero, sub_self]
  exact zero_mem _

end Identity

/-! ## The pair `(F₁, ½ E)` -/

section Pair

variable (k) in
/-- The pair `(F₁, ½ E)` with the canonical divisor `-2 E - 3 F`. Each divisor of `F₁` is Cartier, so `K + ½ E` is `ℝ`-Cartier. -/
def blowUpHalfPair : Pair (blowUpPlane k) where
  K := blowUpPlaneCanonical k
  Δ := Finsupp.single (blowUpExceptional k) (1 / 2)
  nonneg := Finsupp.single_nonneg.mpr (by norm_num)
  rCartier := by
    have h : (blowUpPlaneCanonical k).K.toReal + Finsupp.single (blowUpExceptional k) (1 / 2 : ℝ) =
        (blowUpPlaneCanonical k).K.toReal +
          (1 / 2 : ℝ) • Divisor.toReal (Finsupp.single (blowUpExceptional k) (1 : ℤ)) := by
      congr 1
      simp [Divisor.toReal, Finsupp.mapRange_single, Finsupp.smul_single]
    rw [h]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨_, isCartier_blowUpPlane _, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, isCartier_blowUpPlane _, rfl⟩))

/-- The boundary of `(F₁, ½ E)` is zero away from `E`. -/
theorem blowUpHalfPair_Δ_of_ne {P : PrimeDivisor (blowUpPlane k)} (h : P ≠ blowUpExceptional k) :
    (blowUpHalfPair k).Δ P = 0 :=
  Finsupp.single_eq_of_ne' (Ne.symm h)

variable (k) in
/-- Let `k` have characteristic zero. The surface `F₁` with the pair `(F₁, ½ E)` is a `PairModel`. -/
def blowUpHalfPairModel [CharZero k] : PairModel k where
  X := blowUpPlane k
  P := blowUpHalfPair k
  I := blowUpIntersectionData k
  projective := isProjective_blowUpPlane

/-- For the pair `(F₁, ½ E)`, `-(K + Δ) = 3/2 (E + 2 F)`, and `E + 2 F` is the torus divisor `T s₀`. -/
theorem neg_blowUpHalfPair_KΔ :
    -(blowUpHalfPair k).KΔ =
      (3 / 2 : ℝ) • (blowUpTorus k (fun x => (blowUpGenVec 0 x : ℤ))).toReal := by
  classical
  have hEF := blowUpExceptional_ne_blowUpFibre (k := k)
  rw [blowUpTorus_gen_zero]
  ext P
  simp only [Pair.KΔ, blowUpHalfPair, blowUpPlaneCanonical_K, Divisor.toReal, Finsupp.neg_apply,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, Finsupp.single_apply,
    smul_eq_mul]
  by_cases hE : blowUpExceptional k = P
  · subst hE
    simp [hEF.symm]
    norm_num
  · by_cases hF : blowUpFibre k = P
    · subst hF
      simp [hEF]
    · simp [hE, hF]

/-- Let `k` have characteristic zero. The step is negative on `E`: `(K + ½ E) · E = -3/2`. -/
theorem dot_blowUpHalfPair_KΔ_exceptional [CharZero k] :
    (blowUpIntersectionData k).dot (blowUpHalfPair k).KΔ (blowUpECurve k) = -3 / 2 := by
  have h := congrArg (fun D => (blowUpIntersectionData k).dot D (blowUpECurve k))
    (neg_blowUpHalfPair_KΔ (k := k))
  simp only [blowUpTorus_gen_zero, Finsupp.smul_single, smul_eq_mul, mul_one,
    blowUpIntersectionData_dot, map_neg, map_smul, blowUpClassE_toReal, blowUpClassF_toReal,
    (blowUpClassInt_add (k := k) 1 2).1, (blowUpClassInt_add (k := k) 1 2).2,
    blowUpLDeg_blowUpECurve, blowUpFDeg_blowUpECurve] at h
  rw [blowUpIntersectionData_dot, blowUpLDeg_blowUpECurve, blowUpFDeg_blowUpECurve]
  push_cast at h ⊢
  linarith

/-- Let `k` have characteristic zero. The divisor `K + ½ E` is negative on the curve `E` that the blow-down contracts. -/
theorem dot_blowUpHalfPair_KΔ_exceptional_neg [CharZero k] :
    (blowUpIntersectionData k).dot (blowUpHalfPair k).KΔ (blowUpECurve k) < 0 := by
  rw [dot_blowUpHalfPair_KΔ_exceptional]
  norm_num

/-- The divisor `-(K + ½ E)` is ample relative to the blow-down. -/
theorem isRAmpleOver_neg_blowUpHalfPair_KΔ :
    IsRAmpleOver (X := blowUpPlane k) (-(blowUpHalfPair k).KΔ) (blowDown k) := by
  refine ⟨1, fun _ => 3 / 2, fun _ => blowUpTorus k (fun x => (blowUpGenVec 0 x : ℤ)), one_pos,
    fun _ => by norm_num, fun _ => IsRelAmple.of_str (Z := projectivePlane k) _
      isRelAmple_blowUpTorus, ?_⟩
  rw [RLinEquiv, Fin.sum_univ_one, neg_blowUpHalfPair_KΔ, sub_self]
  exact zero_mem _

end Pair

/-! ## The step -/

section Step

/-- The blow-down maps a point of the chart `blowDownLift j` of `F₁` to the same point of the chart `j + 1` of `ℙ²`. -/
theorem blowDown_blowUpChart_blowDownLift (j : Fin 2) (w : (affinePlane k).toScheme) :
    blowDown k (blowUpChart k (blowDownLift j) w) = planeChart k j.succ w := by
  rw [← Scheme.Hom.comp_apply, blowUpChart_blowDownLift_comp]

/-- Each prime divisor `Q` of `ℙ²` is the image of a prime divisor of `F₁` other than `E`. -/
theorem exists_blowDown_eq (Q : PrimeDivisor (projectivePlane k)) :
    ∃ P : PrimeDivisor (blowUpPlane k), blowDown k P.1 = Q.1 ∧ P ≠ blowUpExceptional k := by
  obtain ⟨j, hj⟩ := exists_mem_range_planeChart_succ Q
  obtain ⟨Q', rfl⟩ := exists_eq_planeChartDivisor j.succ hj
  refine ⟨blowUpChartDivisor (blowDownLift j) Q', blowDown_blowUpChart_blowDownLift j Q'.1,
    fun h => blowDown_blowUpECurve_notMem (k := k) j ?_⟩
  change blowDown k (blowUpExceptional k).1 ∈ _
  rw [← h]
  exact ⟨Q'.1, (blowDown_blowUpChart_blowDownLift j Q'.1).symm⟩

variable [CharZero k]

variable (k) in
/-- Let `k` have characteristic zero. The blow-down `π : F₁ ⟶ ℙ²` is a step of a program from `(F₁, ½ E)` to `(ℙ², 0)`, with `Z = ℙ²` and `g` the identity: a divisorial contraction. -/
def blowDownStepData : MMPStepData (blowUpHalfPairModel k) (projectivePlanePairModel k) where
  Z := projectivePlane k
  f := blowDown k
  g := 𝟙 _
  over_f := blowDown_comp_P2Str
  over_g := Category.id_comp _
  contraction_f := ⟨⟨by exact (inferInstance : IsProper (blowDown k)), _,
    IsRelAmple.of_str (Z := projectivePlane k) _ isRelAmple_blowUpTorus⟩, isIso_blowDown_app⟩
  birational_f := isBirationalHom_blowDown
  extremal := isExtremalContraction_blowDown _
  negative := isRAmpleOver_neg_blowUpHalfPair_KΔ
  contraction_g := isContraction_id_projectivePlane
  small_g := isSmallHom_id_projectivePlane
  positive := isRAmpleOver_id_projectivePlanePair
  strict Q := by
    obtain ⟨P, hP, hPE⟩ := exists_blowDown_eq Q
    exact ⟨P, hP, (blowUpHalfPair_Δ_of_ne hPE).symm⟩

/-- F4 for S22: let `k` have characteristic zero. The blow-down `(F₁, ½ E) ⟶ (ℙ², 0)` is a step of a program, so the predicate `IsMMPStep` has an instance. -/
theorem isMMPStep_blowUpHalfPairModel :
    IsMMPStep (blowUpHalfPairModel k) (projectivePlanePairModel k) :=
  ⟨blowDownStepData k⟩

end Step

end MinimalModel
