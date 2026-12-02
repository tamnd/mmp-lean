/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.FlopSmall

/-!
# The flop contraction `f : X ⟶ Z` is an isomorphism on sections

This file shows that the contraction `f : X ⟶ Z` of the flop (`MinimalModel.flopContraction`) gives `f_* 𝒪_X = 𝒪_Z`: the map `f.app U` is an isomorphism for each open set `U` of `Z` (`MinimalModel.isIso_flopContraction_app`). It is a part of the plan for the check F4 of S20.

* Some general facts on the map of function fields of a morphism of integral schemes (`MinimalModel.functionFieldMap`): it is compatible with composition and with germs at the generic point. For an affine scheme `Spec R` with `R` a domain, the map `R → K(Spec R)` is injective (`MinimalModel.specGerm_injective`), and a section on an open set that holds `D(g)` times a power of `g` comes from `R` (`MinimalModel.exists_mul_pow_eq`).
* On the base charts of `Z`, `f` is an isomorphism (`MinimalModel.isIso_stalkMap_flopContraction`), so a section `t` on `f⁻¹ U` gives a rational function on `Z` that is regular at the points of `U` in these charts.
* At a point of `U` in the apex chart `U₄` of `Z`, the two charts `4` and `5` of `X` over `U₄` give two descriptions of the rational function. The ring `k[S_Z]_(t₄)` is the set of elements that agree on the overlap of the two charts (`MinimalModel.exists_flopHA_eq`), and this shows that the rational function is regular there (`MinimalModel.exists_algebraMap_eq_of_apex`).
-/

universe u

open AlgebraicGeometry CategoryTheory Limits Order HomogeneousLocalization AddMonoidAlgebra

noncomputable section

namespace MinimalModel

/-! ## The map of function fields -/

section FunctionField

variable {W X Y : Scheme.{u}} [IsIntegral W] [IsIntegral X] [IsIntegral Y]

/-- The map of function fields of a composition is the composition of the maps. -/
theorem functionFieldMap_comp (g : W ⟶ X) (f : X ⟶ Y) (hg : g (genericPoint W) = genericPoint X)
    (hf : f (genericPoint X) = genericPoint Y) (a : Y.functionField) :
    functionFieldMap (g ≫ f) (by rw [Scheme.Hom.comp_apply, hg, hf]) a =
      functionFieldMap g hg (functionFieldMap f hf a) := by
  have hg' : g (genericPoint W) ⤳ genericPoint X := (Inseparable.of_eq hg).specializes
  have hf' : f (genericPoint X) ⤳ genericPoint Y := (Inseparable.of_eq hf).specializes
  have hgf' : f (g (genericPoint W)) ⤳ genericPoint Y :=
    (Inseparable.of_eq (by rw [hg, hf] : f (g (genericPoint W)) = genericPoint Y)).specializes
  change (g ≫ f).stalkMap (genericPoint W) (Y.presheaf.stalkSpecializes hgf' a) =
    g.stalkMap (genericPoint W) (X.presheaf.stalkSpecializes hg'
      (f.stalkMap (genericPoint X) (Y.presheaf.stalkSpecializes hf' a)))
  rw [← f.stalkSpecializes_stalkMap_apply (g (genericPoint W)) (genericPoint X) hg',
    TopCat.Presheaf.stalkSpecializes_comp_apply, Scheme.Hom.stalkMap_comp]
  rfl

/-- Equal morphisms give the same map of function fields. -/
theorem functionFieldMap_congr {f f' : X ⟶ Y} (h : f = f') (hf : f (genericPoint X) = genericPoint Y)
    (hf' : f' (genericPoint X) = genericPoint Y) (a : Y.functionField) :
    functionFieldMap f hf a = functionFieldMap f' hf' a := by
  subst h
  rfl

/-- The map of function fields sends the germ of a section at the generic point to the germ of its pull back. -/
theorem functionFieldMap_germ_genericPoint (f : X ⟶ Y) (hf : f (genericPoint X) = genericPoint Y)
    (U : Y.Opens) (hU : genericPoint Y ∈ U) (hU' : genericPoint X ∈ f ⁻¹ᵁ U) (s : Γ(Y, U)) :
    functionFieldMap f hf (Y.presheaf.germ U (genericPoint Y) hU s) =
      X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) hU' (f.app U s) := by
  have h1 : f (genericPoint X) ⤳ genericPoint Y := (Inseparable.of_eq hf).specializes
  change f.stalkMap (genericPoint X)
    (Y.presheaf.stalkSpecializes h1 (Y.presheaf.germ U (genericPoint Y) hU s)) = _
  rw [TopCat.Presheaf.germ_stalkSpecializes_apply]
  exact f.germ_stalkMap_apply U (genericPoint X) hU' s

/-- The image in the function field of the germ of a section at a point is the germ at the generic point. -/
theorem algebraMap_germ_eq_germ (U : X.Opens) {x : X} (hx : x ∈ U) (hη : genericPoint X ∈ U)
    (s : Γ(X, U)) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx s) =
      X.presheaf.germ U (genericPoint X) hη s := by
  change X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)
    (X.presheaf.germ U x hx s) = _
  rw [TopCat.Presheaf.germ_stalkSpecializes_apply]

/-- Let `j : X ⟶ Y` be an open immersion. If `g ≫ j` sends the generic point to the generic point, so does `g`. -/
theorem genericPoint_of_comp_eq (g : W ⟶ X) (j : X ⟶ Y) [IsOpenImmersion j]
    (h : (g ≫ j) (genericPoint W) = genericPoint Y) : g (genericPoint W) = genericPoint X := by
  have h2 : j (g (genericPoint W)) = j (genericPoint X) := by
    rw [← Scheme.Hom.comp_apply, h, genericPoint_eq_of_isOpenImmersion j]
  exact j.isOpenEmbedding.injective h2

end FunctionField

/-! ## The function field of an affine scheme -/

section SpecGerm

variable (R : CommRingCat.{u}) [IsDomain R]

/-- The map `R → K(Spec R)` for a domain `R`. -/
def specGerm : R →+* (Spec R).functionField :=
  ((Spec R).presheaf.germ ⊤ (genericPoint (Spec R)) trivial).hom.comp (Scheme.ΓSpecIso R).inv.hom

theorem specGerm_injective : Function.Injective (specGerm R) := by
  have h1 := ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso R).inv).mp inferInstance).1
  have h2 := germ_injective_of_isIntegral (Spec R) (U := ⊤) (genericPoint (Spec R)) trivial
  intro x y h
  apply h1
  apply h2
  exact h

/-- The map of function fields of `Spec.map ψ` is compatible with `ψ`. -/
theorem functionFieldMap_specGerm {S : CommRingCat.{u}} [IsDomain S] (ψ : R ⟶ S)
    (h : Spec.map ψ (genericPoint (Spec S)) = genericPoint (Spec R)) (x : R) :
    functionFieldMap (Spec.map ψ) h (specGerm R x) = specGerm S (ψ x) := by
  have e : (Scheme.ΓSpecIso S).inv (ψ x) = (Spec.map ψ).appTop ((Scheme.ΓSpecIso R).inv x) :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality ψ) x
  change functionFieldMap (Spec.map ψ) h ((Spec R).presheaf.germ ⊤ (genericPoint (Spec R)) trivial
    ((Scheme.ΓSpecIso R).inv x)) =
      (Spec S).presheaf.germ ⊤ (genericPoint (Spec S)) trivial ((Scheme.ΓSpecIso S).inv (ψ x))
  refine (functionFieldMap_germ_genericPoint _ h ⊤ trivial trivial _).trans ?_
  exact (congrArg (fun z => (Spec S).presheaf.germ ⊤ (genericPoint (Spec S)) trivial z) e).symm

/-- Let `V` be an open set of `Spec R` that holds `D(g)`, and let `s` be a section on `V`. Then `s gⁿ` is in the image of `R` in the function field for some `n`. -/
theorem exists_mul_pow_eq (g : R) (V : (Spec R).Opens) (hV : PrimeSpectrum.basicOpen g ≤ V)
    (hη : genericPoint (Spec R) ∈ PrimeSpectrum.basicOpen g) (s : Γ(Spec R, V)) :
    ∃ (n : ℕ) (a : R), (Spec R).presheaf.germ V (genericPoint (Spec R)) (hV hη) s *
      specGerm R g ^ n = specGerm R a := by
  have hD : (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv g) = PrimeSpectrum.basicOpen g :=
    basicOpen_eq_of_affine g
  have hV' : (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv g) ≤ V := by
    rw [hD]
    exact hV
  have hη' : genericPoint (Spec R) ∈ (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv g) := by
    rw [hD]
    exact hη
  obtain ⟨n, y, e⟩ := exists_eq_pow_mul_of_isAffineOpen (Spec R) ⊤ (isAffineOpen_top _)
    ((Scheme.ΓSpecIso R).inv g) ((Spec R).presheaf.map (homOfLE hV').op s)
  have h2 := congrArg (fun z => (Spec R).presheaf.germ ((Spec R).basicOpen
    ((Scheme.ΓSpecIso R).inv g)) (genericPoint (Spec R)) hη' z) e
  simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict, map_mul, map_pow,
    TopCat.Presheaf.germ_res_apply] at h2
  refine ⟨n, (Scheme.ΓSpecIso R).hom y, ?_⟩
  change _ * (Spec R).presheaf.germ ⊤ (genericPoint (Spec R)) trivial
      ((Scheme.ΓSpecIso R).inv g) ^ n =
    (Spec R).presheaf.germ ⊤ (genericPoint (Spec R)) trivial
      ((Scheme.ΓSpecIso R).inv ((Scheme.ΓSpecIso R).hom y))
  rw [Iso.hom_inv_id_apply, h2, mul_comm]

end SpecGerm

/-! ## The charts -/

variable (k : Type u) [Field k]

theorem flopContrS_ne_zero (c : Fin 6) : flopContrS k c ≠ 0 := by
  rw [flopContrS_eq]
  exact single_ne_zero.mpr one_ne_zero

instance (c : Fin 6) : IsDomain (Away (flopBaseGrading k) (flopContrT k c)) := by
  have hne : flopContrT k c ≠ 0 := single_ne_zero.mpr one_ne_zero
  have : IsDomain (Localization.Away (flopContrT k c)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  exact Function.Injective.isDomain
    (algebraMap (Away (flopBaseGrading k) (flopContrT k c)) (Localization.Away _))
    fun a b h => val_injective _ h

instance (c : Fin 6) : IsDomain (Away (flopGrading k) (flopContrS k c)) := by
  have hne : flopContrS k c ≠ 0 := flopContrS_ne_zero k c
  have : IsDomain (Localization.Away (flopContrS k c)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  exact Function.Injective.isDomain
    (algebraMap (Away (flopGrading k) (flopContrS k c)) (Localization.Away _))
    fun a b h => val_injective _ h

instance : IsDomain (Away (flopGrading k) (flopContrS k 4 * flopContrS k 5)) := by
  have hne : flopContrS k 4 * flopContrS k 5 ≠ 0 :=
    mul_ne_zero (flopContrS_ne_zero k 4) (flopContrS_ne_zero k 5)
  have : IsDomain (Localization.Away (flopContrS k 4 * flopContrS k 5)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  exact Function.Injective.isDomain
    (algebraMap (Away (flopGrading k) (flopContrS k 4 * flopContrS k 5)) (Localization.Away _))
    fun a b h => val_injective _ h

/-- The ring of the chart `c` of `X`. -/
abbrev flopXRing (c : Fin 6) : CommRingCat.{u} :=
  CommRingCat.of (Away (flopGrading k) (flopContrS k c))

/-- The ring of the chart of `Z` under the chart `c` of `X`. -/
abbrev flopZRing (c : Fin 6) : CommRingCat.{u} :=
  CommRingCat.of (Away (flopBaseGrading k) (flopContrT k c))

/-- The ring of the overlap of the charts `4` and `5` of `X`. -/
abbrev flopCRing : CommRingCat.{u} :=
  CommRingCat.of (Away (flopGrading k) (flopContrS k 4 * flopContrS k 5))

/-- The chart `c` of `X`. -/
abbrev flopXι (c : Fin 6) : Spec (flopXRing k c) ⟶ FlopX k :=
  Proj.awayι (flopGrading k) (flopContrS k c) (flopContrS_mem k c) one_pos

/-- The chart of `Z` under the chart `c` of `X`. -/
abbrev flopZι (c : Fin 6) : Spec (flopZRing k c) ⟶ FlopZ k :=
  Proj.awayι (flopBaseGrading k) (flopContrT k c) (flopContrT_mem k c) one_pos

/-- The overlap of the charts `4` and `5` of `X`. -/
abbrev flopCι : Spec (flopCRing k) ⟶ FlopX k :=
  Proj.awayι (flopGrading k) (flopContrS k 4 * flopContrS k 5)
    (SetLike.mul_mem_graded (flopContrS_mem k 4) (flopContrS_mem k 5)) (by norm_num)

/-- The map of rings of the piece of `f` on the chart `c` of `X`. -/
abbrev flopHA (c : Fin 6) :
    Away (flopBaseGrading k) (flopContrT k c) →+* Away (flopGrading k) (flopContrS k c) :=
  Away.map (flopContrHom k (flopContrShift c)) (flopContrT k c)

/-- The map of affine schemes of the piece of `f` on the chart `c` of `X`. -/
abbrev flopSpecHA (c : Fin 6) : Spec (flopXRing k c) ⟶ Spec (flopZRing k c) :=
  Spec.map (CommRingCat.ofHom (flopHA k c))

/-- The restriction from the chart `4` of `X` to the overlap. -/
abbrev flopAwA :
    Away (flopGrading k) (flopContrS k 4) →+* Away (flopGrading k) (flopContrS k 4 * flopContrS k 5) :=
  awayMap (flopGrading k) (flopContrS_mem k 5)
    (show flopContrS k 4 * flopContrS k 5 = flopContrS k 4 * flopContrS k 5 from rfl)

theorem flopContrS_mul_comm :
    flopContrS k 4 * flopContrS k 5 = flopContrS k 5 * flopContrS k 4 :=
  mul_comm _ _

/-- The restriction from the chart `5` of `X` to the overlap. -/
abbrev flopAwB :
    Away (flopGrading k) (flopContrS k 5) →+* Away (flopGrading k) (flopContrS k 4 * flopContrS k 5) :=
  awayMap (flopGrading k) (flopContrS_mem k 4) (flopContrS_mul_comm k)

theorem flopXι_genericPoint (c : Fin 6) :
    flopXι k c (genericPoint (Spec (flopXRing k c))) = genericPoint (FlopX k) :=
  genericPoint_eq_of_isOpenImmersion _

theorem flopZι_genericPoint (c : Fin 6) :
    flopZι k c (genericPoint (Spec (flopZRing k c))) = genericPoint (FlopZ k) :=
  genericPoint_eq_of_isOpenImmersion _

theorem flopCι_genericPoint : flopCι k (genericPoint (Spec (flopCRing k))) = genericPoint (FlopX k) :=
  genericPoint_eq_of_isOpenImmersion _

/-- The contraction sends the generic point of `X` to the generic point of `Z`. -/
theorem flopContraction_genericPoint :
    flopContraction k (genericPoint (FlopX k)) = genericPoint (FlopZ k) := by
  rw [← genericPoint_eq_of_isOpenImmersion (flopXι k (flopLift 0)), ← Scheme.Hom.comp_apply,
    awayι_comp_flopContraction k (flopLift 0),
    genericPoint_eq_of_isOpenImmersion (flopContrPiece k (flopLift 0))]

theorem flopSpecHA_genericPoint (c : Fin 6) :
    flopSpecHA k c (genericPoint (Spec (flopXRing k c))) = genericPoint (Spec (flopZRing k c)) :=
  genericPoint_of_comp_eq (flopSpecHA k c) (flopZι k c) (by
    show flopContrPiece k c (genericPoint _) = genericPoint (FlopZ k)
    rw [← awayι_comp_flopContraction, Scheme.Hom.comp_apply,
      genericPoint_eq_of_isOpenImmersion (flopXι k c), flopContraction_genericPoint])

theorem flopJA_comp : Spec.map (CommRingCat.ofHom (flopAwA k)) ≫ flopXι k 4 = flopCι k :=
  Proj.SpecMap_awayMap_awayι (flopGrading k) (flopContrS_mem k 4) one_pos (flopContrS_mem k 5) rfl

/-- The restriction from the chart `5` to an overlap `D₊(x)` with `x = s₅ s₄`, for a variable `x`. -/
theorem flopJB_comp_aux {x : FlopRing k} (hx : x = flopContrS k 5 * flopContrS k 4)
    (hx' : x ∈ flopGrading k (1 + 1)) (h0 : 0 < 1 + 1) :
    Spec.map (CommRingCat.ofHom (awayMap (flopGrading k) (flopContrS_mem k 4) hx)) ≫ flopXι k 5 =
      Proj.awayι (flopGrading k) x hx' h0 := by
  subst hx
  exact Proj.SpecMap_awayMap_awayι (flopGrading k) (flopContrS_mem k 5) one_pos
    (flopContrS_mem k 4) rfl

theorem flopJB_comp : Spec.map (CommRingCat.ofHom (flopAwB k)) ≫ flopXι k 5 = flopCι k :=
  flopJB_comp_aux k (x := flopContrS k 4 * flopContrS k 5) (flopContrS_mul_comm k)
    (SetLike.mul_mem_graded (flopContrS_mem k 4) (flopContrS_mem k 5)) (by norm_num)

theorem flopJA_genericPoint :
    Spec.map (CommRingCat.ofHom (flopAwA k)) (genericPoint (Spec (flopCRing k))) =
      genericPoint (Spec (flopXRing k 4)) :=
  genericPoint_of_comp_eq _ (flopXι k 4) (by rw [flopJA_comp]; exact flopCι_genericPoint k)

theorem flopJB_genericPoint :
    Spec.map (CommRingCat.ofHom (flopAwB k)) (genericPoint (Spec (flopCRing k))) =
      genericPoint (Spec (flopXRing k 5)) :=
  genericPoint_of_comp_eq _ (flopXι k 5) (by rw [flopJB_comp]; exact flopCι_genericPoint k)

/-! ## The maps of function fields of the charts -/

/-- The map of function fields of the contraction. -/
abbrev flopΦ : (FlopZ k).functionField →+* (FlopX k).functionField :=
  functionFieldMap (flopContraction k) (flopContraction_genericPoint k)

/-- The map of function fields of the chart `c` of `X`. -/
abbrev flopΦX (c : Fin 6) : (FlopX k).functionField →+* (Spec (flopXRing k c)).functionField :=
  functionFieldMap (flopXι k c) (flopXι_genericPoint k c)

/-- The map of function fields of the chart of `Z` under the chart `c` of `X`. -/
abbrev flopΦZ (c : Fin 6) : (FlopZ k).functionField →+* (Spec (flopZRing k c)).functionField :=
  functionFieldMap (flopZι k c) (flopZι_genericPoint k c)

/-- The map of function fields of the overlap of the charts `4` and `5` of `X`. -/
abbrev flopΦC : (FlopX k).functionField →+* (Spec (flopCRing k)).functionField :=
  functionFieldMap (flopCι k) (flopCι_genericPoint k)

/-- The map of function fields of the piece of `f` on the chart `c` of `X`. -/
abbrev flopΦH (c : Fin 6) :
    (Spec (flopZRing k c)).functionField →+* (Spec (flopXRing k c)).functionField :=
  functionFieldMap (flopSpecHA k c) (flopSpecHA_genericPoint k c)

/-- The map of function fields of the restriction from the chart `4` to the overlap. -/
abbrev flopΦA : (Spec (flopXRing k 4)).functionField →+* (Spec (flopCRing k)).functionField :=
  functionFieldMap (Spec.map (CommRingCat.ofHom (flopAwA k))) (flopJA_genericPoint k)

/-- The map of function fields of the restriction from the chart `5` to the overlap. -/
abbrev flopΦB : (Spec (flopXRing k 5)).functionField →+* (Spec (flopCRing k)).functionField :=
  functionFieldMap (Spec.map (CommRingCat.ofHom (flopAwB k))) (flopJB_genericPoint k)

theorem flopJA_functionFieldMap (ψ : (FlopX k).functionField) :
    flopΦA k (flopΦX k 4 ψ) = flopΦC k ψ :=
  (functionFieldMap_comp (Spec.map (CommRingCat.ofHom (flopAwA k))) (flopXι k 4)
    (flopJA_genericPoint k) (flopXι_genericPoint k 4) ψ).symm.trans
    (functionFieldMap_congr (flopJA_comp k) _ _ ψ)

theorem flopJB_functionFieldMap (ψ : (FlopX k).functionField) :
    flopΦB k (flopΦX k 5 ψ) = flopΦC k ψ :=
  (functionFieldMap_comp (Spec.map (CommRingCat.ofHom (flopAwB k))) (flopXι k 5)
    (flopJB_genericPoint k) (flopXι_genericPoint k 5) ψ).symm.trans
    (functionFieldMap_congr (flopJB_comp k) _ _ ψ)

theorem flopJA_specGerm (x : flopXRing k 4) :
    flopΦA k (specGerm (flopXRing k 4) x) = specGerm (flopCRing k) (flopAwA k x) :=
  functionFieldMap_specGerm _ _ _ x

theorem flopJB_specGerm (x : flopXRing k 5) :
    flopΦB k (specGerm (flopXRing k 5) x) = specGerm (flopCRing k) (flopAwB k x) :=
  functionFieldMap_specGerm _ _ _ x

theorem flopSpecHA_specGerm (c : Fin 6) (x : flopZRing k c) :
    flopΦH k c (specGerm (flopZRing k c) x) = specGerm (flopXRing k c) (flopHA k c x) :=
  functionFieldMap_specGerm _ _ _ x

/-- On the chart `c` of `X`, the map of function fields of `f` is the map of the piece. -/
theorem flopContr_functionFieldMap (c : Fin 6) (φ : (FlopZ k).functionField) :
    flopΦH k c (flopΦZ k c φ) = flopΦX k c (flopΦ k φ) :=
  (functionFieldMap_comp (flopSpecHA k c) (flopZι k c) (flopSpecHA_genericPoint k c)
    (flopZι_genericPoint k c) φ).symm.trans
    ((functionFieldMap_congr (awayι_comp_flopContraction k c).symm _ _ φ).trans
      (functionFieldMap_comp (flopXι k c) (flopContraction k) (flopXι_genericPoint k c)
        (flopContraction_genericPoint k) φ))

/-! ## The ring of the apex chart of `Z` -/

theorem flopShift_injective (e : Fin 2) : Function.Injective (flopShift e) := by
  intro a b h
  have hd : flopBaseDeg a = flopBaseDeg b := by
    rw [← flopDeg_flopShift e a, ← flopDeg_flopShift e b, h]
  refine Subtype.ext (funext fun i => ?_)
  have hi := congrArg (fun w : flopMonoid => w.1 i) h
  simp only [flopShift_apply, hd] at hi
  split_ifs at hi <;> omega

/-- A lattice point `w` of `S` with `w₃` at least the degree of `w` is the image of a point of `S_Z` under the map `0`. -/
theorem exists_flopShift_zero_eq (w : flopMonoid) (h : flopDeg w ≤ w.1 3) :
    w ∈ Set.range (flopShift 0) := by
  have hw := mem_flopMonoid.mp w.2
  rw [flopDeg_apply] at h
  refine ⟨⟨![w.1 0, w.1 1, w.1 2, w.1 3 - (w.1 0 + w.1 2 + w.1 4), w.1 4], ?_⟩, ?_⟩
  · rw [mem_flopBaseMonoid]
    change w.1 1 + (w.1 3 - (w.1 0 + w.1 2 + w.1 4)) = w.1 2 + w.1 4
    omega
  · refine Subtype.ext (funext fun i => ?_)
    rw [flopShift_apply, flopBaseDeg_apply]
    fin_cases i <;> simp [flopShiftIdx]; omega

theorem le_of_mul_single_eq {p q : FlopRing k} {V V' : flopMonoid}
    (h : p * single V (1 : k) = q * single V' (1 : k)) {w : flopMonoid}
    (hw : w ∈ p.coeff.support) : V'.1 3 ≤ w.1 3 + V.1 3 := by
  by_contra hlt
  have h1 := coeff_mul_single_add p (1 : k) V w
  have h2 : (q * single V' (1 : k)).coeff (w + V) = 0 :=
    coeff_mul_single_of_forall_add_ne (1 : k) q fun d hd => hlt (by
      have : (d + V').1 3 = (w + V).1 3 := by rw [hd]
      simp only [AddMemClass.coe_add, Pi.add_apply] at this
      omega)
  rw [h, h2, mul_one] at h1
  exact Finsupp.mem_support_iff.mp hw h1.symm

theorem flopShift_comapDomain_mem {p : FlopRing k} {n : ℕ} (hp : p ∈ flopGrading k (n • 1)) :
    comapDomain (⇑(flopShift 0)) (flopShift_injective 0) p ∈ flopBaseGrading k (n • 1) := by
  intro v hv
  rw [Finsupp.mem_support_iff, coeff_comapDomain, Finsupp.comapDomain_apply] at hv
  show flopBaseDeg v = n • 1
  rw [← flopDeg_flopShift 0 v]
  exact hp _ (Finsupp.mem_support_iff.mpr hv)

/-- The two maps of the charts `4` and `5` of `X` to the overlap agree on `k[S_Z]_(t₄)`. -/
theorem flopContr_awayMap_eq (G : Away (flopBaseGrading k) (flopContrT k 4)) :
    flopAwA k (flopHA k 4 G) = flopAwB k (flopHA k 5 G) := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (flopBaseGrading k) (flopContrT_mem k 4) G
  have key : flopContrHom k 0 a * flopContrS k 5 ^ n = flopContrHom k 1 a * flopContrS k 4 ^ n :=
    flopContrHom_mul_pow k 0 1 (flopBaseGen 4) (flopBaseDeg_gen _) n a (by simpa using ha)
  have e4 : flopHA k 4 (Away.mk (flopBaseGrading k) (flopContrT_mem k 4) n a ha) =
      Away.mk (flopGrading k) (flopContrS_mem k 4) n (flopContrHom k 0 a)
        ((flopContrHom k 0).map_mem ha) :=
    Away.map_mk _ _ (flopContrT_mem k 4) n a ha
  have e5 : flopHA k 5 (Away.mk (flopBaseGrading k) (flopContrT_mem k 4) n a ha :
        Away (flopBaseGrading k) (flopContrT k 4)) =
      Away.mk (flopGrading k) (flopContrS_mem k 5) n (flopContrHom k 1 a)
        ((flopContrHom k 1).map_mem ha) :=
    Away.map_mk _ _ (flopContrT_mem k 5) n a ha
  rw [e4, e5]
  simp only [flopAwA, flopAwB, awayMap_mk]
  apply val_injective
  simp only [Away.val_mk]
  rw [key]

/-- An element of `k[S]_(s₄)` whose image on the overlap comes from `k[S]_(s₅)` comes from `k[S_Z]_(t₄)`. -/
theorem exists_flopHA_eq (α : Away (flopGrading k) (flopContrS k 4))
    (β : Away (flopGrading k) (flopContrS k 5)) (h : flopAwA k α = flopAwB k β) :
    ∃ r : Away (flopBaseGrading k) (flopContrT k 4), flopHA k 4 r = α := by
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (flopGrading k) (flopContrS_mem k 4) α
  obtain ⟨m, q, hq, rfl⟩ := Away.mk_surjective (flopGrading k) (flopContrS_mem k 5) β
  simp only [flopAwA, flopAwB, awayMap_mk] at h
  have h' := congrArg HomogeneousLocalization.val h
  simp only [Away.val_mk] at h'
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h'
  obtain ⟨⟨_, j, rfl⟩, hc⟩ := h'
  dsimp only at hc
  have hkey : p * (flopContrS k 4 ^ (j + m) * flopContrS k 5 ^ (j + m + n)) =
      q * (flopContrS k 4 ^ (j + n + m) * flopContrS k 5 ^ (j + n)) := by
    linear_combination hc
  have e : ∀ a b : ℕ, flopContrS k 4 ^ a * flopContrS k 5 ^ b =
      single (a • flopGen (flopVertex 4) + b • flopGen (flopVertex 5)) (1 : k) := by
    intro a b
    rw [flopContrS_eq, flopContrS_eq]
    simp only [single_pow, single_mul_single, one_pow, mul_one]
  rw [e, e] at hkey
  have h4 : (flopGen (flopVertex 4)).1 3 = 1 := rfl
  have h5 : (flopGen (flopVertex 5)).1 3 = 0 := rfl
  have hsub : ↑p.coeff.support ⊆ Set.range ⇑(flopShift 0) := by
    intro w hw
    have hdeg : flopDeg w = n := by
      rw [hp w (Finset.mem_coe.mp hw), smul_eq_mul, mul_one]
    have hle := le_of_mul_single_eq k hkey (Finset.mem_coe.mp hw)
    simp only [AddMemClass.coe_add, AddSubmonoidClass.coe_nsmul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, h4, h5] at hle
    exact exists_flopShift_zero_eq w (by omega)
  have hPp : flopContrHom k (flopContrShift 4)
      (comapDomain (⇑(flopShift 0)) (flopShift_injective 0) p) = p :=
    mapDomain_comapDomain hsub (flopShift_injective 0)
  refine ⟨Away.mk (flopBaseGrading k) (flopContrT_mem k 4) n _ (flopShift_comapDomain_mem k hp), ?_⟩
  refine (Away.map_mk _ _ (flopContrT_mem k 4) n _ _).trans ?_
  apply val_injective
  simp only [Away.val_mk, hPp]

/-! ## The local sections -/

/-- On the chart `c` of `X`, a section `t` on `f⁻¹ U` times a power of the image of `G` is in the image of the ring of the chart, when `D(G)` maps into `U`. -/
theorem flopChart_exists_mul_pow (c : Fin 6) {U : (FlopZ k).Opens}
    (t : Γ(FlopX k, flopContraction k ⁻¹ᵁ U))
    (hU : genericPoint (FlopX k) ∈ flopContraction k ⁻¹ᵁ U)
    (G : Away (flopBaseGrading k) (flopContrT k c))
    (hGU : PrimeSpectrum.basicOpen G ≤ flopZι k c ⁻¹ᵁ U)
    (hηZ : genericPoint (Spec (flopZRing k c)) ∈ PrimeSpectrum.basicOpen G) :
    ∃ (n : ℕ) (a : flopXRing k c),
      flopΦX k c ((FlopX k).presheaf.germ _ (genericPoint (FlopX k)) hU t) *
        specGerm (flopXRing k c) (flopHA k c G) ^ n = specGerm (flopXRing k c) a := by
  have hηX : genericPoint (Spec (flopXRing k c)) ∈ PrimeSpectrum.basicOpen (flopHA k c G) := by
    show flopSpecHA k c (genericPoint _) ∈ PrimeSpectrum.basicOpen G
    rw [flopSpecHA_genericPoint]
    exact hηZ
  have hV : PrimeSpectrum.basicOpen (flopHA k c G) ≤
      flopXι k c ⁻¹ᵁ (flopContraction k ⁻¹ᵁ U) := by
    intro (x : Spec (flopXRing k c)) hx
    have h1 := hGU (show flopSpecHA k c x ∈ PrimeSpectrum.basicOpen G from hx)
    show flopContraction k (flopXι k c x) ∈ U
    rw [flopContraction_awayι_apply]
    exact h1
  rw [functionFieldMap_germ_genericPoint (flopXι k c) (flopXι_genericPoint k c) _ hU (hV hηX)]
  exact exists_mul_pow_eq (flopXRing k c) (flopHA k c G) _ hV hηX ((flopXι k c).app _ t)

/-- The rational function of a section on `f⁻¹ U` is regular at the points of `U` in the apex chart `U₄` of `Z`. -/
theorem exists_algebraMap_eq_of_apex {U : (FlopZ k).Opens} (t : Γ(FlopX k, flopContraction k ⁻¹ᵁ U))
    (hU : genericPoint (FlopX k) ∈ flopContraction k ⁻¹ᵁ U) (φ : (FlopZ k).functionField)
    (hφ : flopΦ k φ = (FlopX k).presheaf.germ _ (genericPoint (FlopX k)) hU t)
    (m : Spec (flopZRing k 4)) (hm : flopZι k 4 m ∈ U) :
    ∃ a : (FlopZ k).presheaf.stalk (flopZι k 4 m),
      algebraMap _ (FlopZ k).functionField a = φ := by
  obtain ⟨_, ⟨_, ⟨G, rfl⟩, rfl⟩, hmG, hGU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (show m ∈ flopZι k 4 ⁻¹ᵁ U from hm) (flopZι k 4 ⁻¹ᵁ U).isOpen
  have hmG' : m ∈ PrimeSpectrum.basicOpen G := hmG
  have hGU' : PrimeSpectrum.basicOpen G ≤ flopZι k 4 ⁻¹ᵁ U := hGU
  have hηZ : genericPoint (Spec (flopZRing k 4)) ∈ PrimeSpectrum.basicOpen G :=
    ((genericPoint_spec _).mem_open_set_iff (PrimeSpectrum.basicOpen G).isOpen).mpr
      ⟨m, trivial, hmG'⟩
  obtain ⟨n4, a, ha⟩ := flopChart_exists_mul_pow k 4 t hU G hGU' hηZ
  obtain ⟨n5, b, hb⟩ := flopChart_exists_mul_pow k 5 t hU G hGU' hηZ
  have hA := congrArg (flopΦA k) ha
  rw [map_mul, map_pow, flopJA_functionFieldMap, flopJA_specGerm, flopJA_specGerm] at hA
  have hB := congrArg (flopΦB k) hb
  rw [map_mul, map_pow, flopJB_functionFieldMap, flopJB_specGerm, flopJB_specGerm] at hB
  have hC : specGerm (flopCRing k) (flopAwA k (a * flopHA k 4 G ^ n5)) =
      specGerm (flopCRing k) (flopAwB k (b * flopHA k 5 G ^ n4)) := by
    simp only [map_mul, map_pow]
    rw [← hA, ← hB, ← flopContr_awayMap_eq k G]
    ring
  obtain ⟨r, hr⟩ := exists_flopHA_eq k _ _ (specGerm_injective (flopCRing k) hC)
  have h6 : flopΦX k 4 ((FlopX k).presheaf.germ _ (genericPoint (FlopX k)) hU t) *
      specGerm (flopXRing k 4) (flopHA k 4 G) ^ (n4 + n5) =
      specGerm (flopXRing k 4) (flopHA k 4 r) := by
    rw [hr, map_mul, map_pow, ← ha]
    ring
  have h7 : flopΦH k 4 (flopΦZ k 4 φ * specGerm (flopZRing k 4) G ^ (n4 + n5)) =
      flopΦH k 4 (specGerm (flopZRing k 4) r) := by
    rw [map_mul, map_pow, flopContr_functionFieldMap, hφ, flopSpecHA_specGerm, flopSpecHA_specGerm]
    exact h6
  have h8 := (flopΦH k 4).injective h7
  have hu : IsUnit ((Spec (flopZRing k 4)).presheaf.germ ⊤ m trivial
      ((Scheme.ΓSpecIso (flopZRing k 4)).inv G)) := by
    rw [← Scheme.mem_basicOpen_top, basicOpen_eq_of_affine]
    exact hmG'
  have hF : ∀ x : flopZRing k 4, algebraMap _ (Spec (flopZRing k 4)).functionField
      ((Spec (flopZRing k 4)).presheaf.germ ⊤ m trivial ((Scheme.ΓSpecIso (flopZRing k 4)).inv x)) =
      specGerm (flopZRing k 4) x :=
    fun x => algebraMap_germ_eq_germ (⊤ : (Spec (flopZRing k 4)).Opens) (x := m) trivial trivial _
  have hinv : algebraMap _ (Spec (flopZRing k 4)).functionField
      (↑hu.unit⁻¹ : (Spec (flopZRing k 4)).presheaf.stalk m) * specGerm (flopZRing k 4) G = 1 := by
    rw [← hF, ← map_mul, IsUnit.val_inv_mul, map_one]
  obtain ⟨a', ha'⟩ := ((ConcreteCategory.isIso_iff_bijective
    ((flopZι k 4).stalkMap m)).mp inferInstance).2
      ((Spec (flopZRing k 4)).presheaf.germ ⊤ m trivial ((Scheme.ΓSpecIso (flopZRing k 4)).inv r) *
        (↑hu.unit⁻¹ : (Spec (flopZRing k 4)).presheaf.stalk m) ^ (n4 + n5))
  refine ⟨a', (flopΦZ k 4).injective ?_⟩
  rw [functionFieldMap_algebraMap, ha', map_mul, map_pow, hF, ← h8, mul_assoc, ← mul_pow,
    mul_comm (specGerm (flopZRing k 4) G), hinv, one_pow, mul_one]

/-! ## The sections -/

/-- The contraction is a local isomorphism at the points of the charts `0`, `1`, `2` and `3` of `X`. -/
theorem isIso_stalkMap_flopContraction (c : Fin 4) (w : Spec (flopXRing k (flopLift c))) :
    IsIso ((flopContraction k).stalkMap (flopXι k (flopLift c) w)) := by
  have h : IsIso ((Proj.awayι (flopGrading k) (flopContrS k (flopLift c))
      (flopContrS_mem k (flopLift c)) one_pos ≫ flopContraction k).stalkMap w) := by
    rw [Scheme.Hom.stalkMap_congr_hom _ _ (awayι_comp_flopContraction k (flopLift c))]
    infer_instance
  rw [Scheme.Hom.stalkMap_comp] at h
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance h

/-- The contraction is surjective on sections. A section `t` on `f⁻¹ U` gives a rational function on `Z`. It is regular on `U` in the base charts of `Z`, because `f` is an isomorphism there, and it is regular on `U` in the apex chart by `MinimalModel.exists_algebraMap_eq_of_apex`. -/
theorem surjective_flopContraction_app (U : (FlopZ k).Opens) :
    Function.Surjective ((flopContraction k).app U) := by
  intro t
  by_cases hU : (U : Set (FlopZ k)).Nonempty
  swap
  · have : U = ⊥ := SetLike.coe_injective (Set.not_nonempty_iff_eq_empty.mp hU)
    subst this
    have : Subsingleton Γ(FlopX k, flopContraction k ⁻¹ᵁ ⊥) :=
      CommRingCat.subsingleton_of_isTerminal ((FlopX k).sheaf.isTerminalOfEqEmpty rfl)
    exact ⟨0, Subsingleton.elim _ _⟩
  have : Nonempty U := hU.to_subtype
  have := nonempty_preimage (flopContraction k) (flopContraction_genericPoint k) hU
  let Φ := flopΦ k
  have hloc : ∀ (c : Fin 4) (w : Spec (flopXRing k (flopLift c))),
      flopContraction k (flopXι k (flopLift c) w) ∈ U →
      ∃ a : (FlopZ k).presheaf.stalk (flopContraction k (flopXι k (flopLift c) w)),
        Φ (algebraMap _ _ a) = (FlopX k).germToFunctionField _ t := by
    intro c w hw
    have := isIso_stalkMap_flopContraction k c w
    obtain ⟨a, ha⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp this).2
      ((FlopX k).presheaf.germ _ _ hw t)
    refine ⟨a, ?_⟩
    rw [functionFieldMap_algebraMap, ha]
    exact Scheme.algebraMap_germ_eq_germToFunctionField (X := FlopX k) hw t
  obtain ⟨y₀, hy₀⟩ := hU
  have hU' : genericPoint (FlopX k) ∈ flopContraction k ⁻¹ᵁ U := by
    show flopContraction k (genericPoint (FlopX k)) ∈ U
    rw [flopContraction_genericPoint]
    exact ((genericPoint_spec _).mem_open_set_iff U.isOpen).mpr ⟨y₀, trivial, hy₀⟩
  have hη : flopContraction k (flopXι k (flopLift 0) (genericPoint _)) ∈ U := by
    rw [flopXι_genericPoint]
    exact hU'
  obtain ⟨a₀, ha₀⟩ := hloc 0 _ hη
  set φ : (FlopZ k).functionField := algebraMap _ _ a₀ with hφ
  have hall : ∀ y ∈ U, ∃ s : (FlopZ k).presheaf.stalk y,
      algebraMap ((FlopZ k).presheaf.stalk y) (FlopZ k).functionField s = φ := by
    intro y hy
    obtain ⟨i, hi⟩ := exists_mem_flopBaseOpen y
    rcases Fin.eq_castSucc_or_eq_last i with ⟨c, rfl⟩ | rfl
    · rw [← opensRange_flopContrPiece] at hi
      obtain ⟨w, rfl⟩ : y ∈ Set.range (flopContrPiece k (flopLift c)) := hi
      rw [← flopContraction_awayι_apply] at hy ⊢
      obtain ⟨a, ha⟩ := hloc c w hy
      exact ⟨a, Φ.injective (ha.trans ha₀.symm)⟩
    · have hy4 : y ∈ (flopZι k 4).opensRange := by
        rw [Proj.opensRange_awayι]
        exact hi
      obtain ⟨m, rfl⟩ : y ∈ Set.range (flopZι k 4) := hy4
      exact exists_algebraMap_eq_of_apex k t hU' φ ha₀ m hy
  obtain ⟨s, hs⟩ := Scheme.exists_germToFunctionField_eq U φ hall
  refine ⟨s, Scheme.germToFunctionField_injective (FlopX k) _ ?_⟩
  rw [← functionFieldMap_germ (flopContraction k) (flopContraction_genericPoint k), hs]
  exact ha₀

/-- The contraction is an isomorphism on sections: `f_* 𝒪_X = 𝒪_Z`. -/
theorem isIso_flopContraction_app (U : (FlopZ k).Opens) : IsIso ((flopContraction k).app U) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨injective_app _ (flopContraction_genericPoint k) U, surjective_flopContraction_app k U⟩

end MinimalModel
