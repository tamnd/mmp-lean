/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.FlopBase
import MinimalModel.Fidelity.FlopSpace
import MinimalModel.ForMathlib.ProjAwayCompat

/-!
# The contraction of the small resolution to the cone

This file builds the contraction `f : X ⟶ Z` of the small resolution `X` of `MinimalModel/Fidelity/FlopSpace.lean` to the projective cone `Z = {xy = zw}` of `MinimalModel/Fidelity/FlopBase.lean`, and the swap `τ : Z ⟶ Z` of `x` and `y`. The flop of `X` over `Z` is `f` followed by `τ`, for the check (2) of the statement S20 (`Termination`).

The polytope `P = {x, y, z ≥ 0, x + z ≤ 2, y + z ≤ 1}` of `X` and the pyramid `Q = {x, y, z ≥ 0, x + z ≤ 1, y + z ≤ 1}` of `Z` have the same facet normals. The map `f` is given by the sections of the line bundle of `Q` on `X`, and not by `𝒪_X(1)`, so no graded map `k[S_Z] → k[S]` gives it. It is glued from pieces on the six charts of `X`.

* A lattice point of `d Q` is a lattice point of `d P` and of `d P - (d, 0, 0)`. On the distances to the facets, these are the maps `ι₃ (w) = w + d e₃` and `ι₁ (w) = w + d e₁` (`MinimalModel.flopShift`). They give two graded maps `k[S_Z] → k[S]` (`MinimalModel.flopContrHom`).
* The vertices `(0, 0, 0)`, `(0, 1, 0)` and `(0, 0, 1)` of `P` are the images under `ι₃` of the vertices `(0, 0, 0)`, `(0, 1, 0)` and `(0, 0, 1)` of `Q`. The vertices `(2, 0, 0)`, `(2, 1, 0)` and `(1, 0, 1)` of `P` are the images under `ι₁` of the vertices `(1, 0, 0)`, `(1, 1, 0)` and `(0, 0, 1)` of `Q`. On the chart of `X` at a vertex `ι (v)`, the piece of `f` is the map `Spec k[S]_(ι v) ⟶ Spec k[S_Z]_(v) ⟶ Z` of the graded map `ι` (`MinimalModel.flopContrPiece`).
* Two pieces agree on the overlap of their charts by the criterion `AlgebraicGeometry.Proj.specMap_awayι_eq`, because `ι₃ (w) + d ι₁ (v) = ι₁ (w) + d ι₃ (v)` for `w` of degree `d` and `v` of degree one (`MinimalModel.flopContrPiece_compat`).
* So the pieces glue to `f` (`MinimalModel.flopContraction`). It is a morphism over `k` (`MinimalModel.flopContraction_comp_FlopZStr`), and it is proper, because `X` is proper and `Z` is separated.
* The swap `(w₁, w₂, w₃, w₄) ↦ (w₂, w₁, w₄, w₃)` keeps the degree `w₀ + w₂ + w₄ = w₀ + w₁ + w₃` of `S_Z`, so it is a graded automorphism of `k[S_Z]`. It gives the swap `τ : Z ⟶ Z` (`MinimalModel.flopBaseSwap`), an involution over `k`. The other contraction of the flop is `f ≫ τ` (`MinimalModel.flopContraction'`).
-/

universe u

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization AddMonoidAlgebra

noncomputable section

namespace MinimalModel

/-! ## The two maps of monoids `S_Z → S` -/

/-- The index of the shift: the map `0` adds the degree to `w₃`, the map `1` adds it to `w₁`. -/
def flopShiftIdx : Fin 2 → Fin 5 :=
  ![3, 1]

/-- The two maps `S_Z → S`, `w ↦ w + d e₃` and `w ↦ w + d e₁`, with `d` the degree of `w`. A lattice point of `d Q` goes to the same point of `d P`, or to the point moved by `(d, 0, 0)`. -/
def flopShift (e : Fin 2) : flopBaseMonoid →+ flopMonoid where
  toFun w := ⟨fun i => w.1 i + if i = flopShiftIdx e then flopBaseDeg w else 0, by
    have h := mem_flopBaseMonoid.mp w.2
    rw [mem_flopMonoid, flopBaseDeg_apply]
    fin_cases e <;> simp [flopShiftIdx] <;> omega⟩
  map_zero' := Subtype.ext (funext fun i => by simp)
  map_add' a b := Subtype.ext (funext fun i => by
    simp only [AddMemClass.coe_add, Pi.add_apply, map_add]
    split_ifs <;> ring)

theorem flopShift_apply (e : Fin 2) (w : flopBaseMonoid) (i : Fin 5) :
    (flopShift e w).1 i = w.1 i + if i = flopShiftIdx e then flopBaseDeg w else 0 :=
  rfl

/-- The maps `S_Z → S` keep the degree. -/
theorem flopDeg_flopShift (e : Fin 2) (w : flopBaseMonoid) :
    flopDeg (flopShift e w) = flopBaseDeg w := by
  rw [flopDeg_apply, flopShift_apply, flopShift_apply, flopShift_apply]
  conv_rhs => rw [flopBaseDeg_apply]
  fin_cases e <;> simp [flopShiftIdx]

/-- The relation `ι (w) + d ι' (v) = ι' (w) + d ι (v)` for `w` of degree `d` and `v` of degree one. -/
theorem flopShift_add_nsmul (e e' : Fin 2) (w v : flopBaseMonoid) (n : ℕ)
    (hw : flopBaseDeg w = n) (hv : flopBaseDeg v = 1) :
    flopShift e w + n • flopShift e' v = flopShift e' w + n • flopShift e v := by
  refine Subtype.ext (funext fun i => ?_)
  simp only [AddMemClass.coe_add, AddSubmonoid.coe_nsmul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, flopShift_apply, hw, hv]
  split_ifs <;> ring

variable (k : Type u) [Field k]

/-- The two graded maps `k[S_Z] → k[S]` of the maps `S_Z → S`. -/
abbrev flopContrHom (e : Fin 2) : flopBaseGrading k →+*ᵍ flopGrading k :=
  gradedMapDomain (flopShift e) (flopDeg_flopShift e)

theorem flopContrHom_single (e : Fin 2) (w : flopBaseMonoid) (a : k) :
    flopContrHom k e (single w a) = single (flopShift e w) a :=
  gradedMapDomain_single _ _ w a

/-- The relation `ι (a) ι' (v)ᵈ = ι' (a) ι (v)ᵈ` for `a` of degree `d` and `v` of degree one. -/
theorem flopContrHom_mul_pow (e e' : Fin 2) (v : flopBaseMonoid) (hv : flopBaseDeg v = 1) (n : ℕ)
    (a : FlopBaseRing k) (ha : a ∈ flopBaseGrading k n) :
    flopContrHom k e a * flopContrHom k e' (single v 1) ^ n =
      flopContrHom k e' a * flopContrHom k e (single v 1) ^ n := by
  rw [← sum_coeff_single a, Finsupp.sum, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [flopContrHom_single, flopContrHom_single, flopContrHom_single, flopContrHom_single,
    single_pow, single_pow, single_mul_single, single_mul_single,
    flopShift_add_nsmul e e' w v n (ha w hw) hv]

/-! ## The pieces on the six charts of `X` -/

/-- The map of the chart `c` of `X`: `0` for `ι₃` and `1` for `ι₁`. -/
def flopContrShift : Fin 6 → Fin 2 :=
  ![0, 1, 0, 1, 0, 1]

/-- The vertex of `Q` under the vertex `c` of `P`, as an index of the generators of `S_Z`. -/
def flopContrBase : Fin 6 → Fin 5 :=
  ![0, 1, 2, 3, 4, 4]

theorem flopShift_flopBaseGen (c : Fin 6) :
    flopShift (flopContrShift c) (flopBaseGen (flopContrBase c)) = flopGen (flopVertex c) := by
  refine Subtype.ext (funext fun i => ?_)
  fin_cases c <;> fin_cases i <;> rfl

/-- The element `single (flopBaseGen v) 1` of `k[S_Z]` at the vertex `v` of `Q` under the vertex `c` of `P`. -/
abbrev flopContrT (c : Fin 6) : FlopBaseRing k :=
  single (flopBaseGen (flopContrBase c)) 1

theorem flopContrT_mem (c : Fin 6) : flopContrT k c ∈ flopBaseGrading k 1 :=
  single_flopBaseGen_mem k _

/-- The image of the vertex of `Q` in `k[S]`, the vertex `c` of `P`. -/
abbrev flopContrS (c : Fin 6) : FlopRing k :=
  flopContrHom k (flopContrShift c) (flopContrT k c)

theorem flopContrS_eq (c : Fin 6) : flopContrS k c = single (flopGen (flopVertex c)) 1 := by
  rw [flopContrS, flopContrT, flopContrHom_single, flopShift_flopBaseGen]

theorem flopContrS_mem (c : Fin 6) : flopContrS k c ∈ flopGrading k 1 := by
  rw [flopContrS_eq]
  exact single_flopGen_mem k _

/-- The six charts of `X`, as an affine open cover by the open sets `Spec k[S]_(s)` at the vertices of `P`. -/
def flopContrCover : (FlopX k).AffineOpenCover where
  I₀ := Fin 6
  X c := CommRingCat.of (Away (flopGrading k) (flopContrS k c))
  f c := Proj.awayι (flopGrading k) (flopContrS k c) (flopContrS_mem k c) one_pos
  idx x := (exists_mem_range_flopChart k x).choose
  covers x := by
    have h : x ∈ (flopChart k (exists_mem_range_flopChart k x).choose).opensRange :=
      (exists_mem_range_flopChart k x).choose_spec
    rw [opensRange_flopChart, ← flopContrS_eq,
      ← Proj.opensRange_awayι _ _ (flopContrS_mem k _) one_pos] at h
    exact h

/-- The piece of `f` on the chart `c` of `X`: the map of the graded map `k[S_Z] → k[S]` to the chart of `Z` at the vertex of `Q` under the vertex `c`. -/
def flopContrPiece (c : Fin 6) :
    Spec (CommRingCat.of (Away (flopGrading k) (flopContrS k c))) ⟶ FlopZ k :=
  Spec.map (CommRingCat.ofHom (Away.map (flopContrHom k (flopContrShift c)) (flopContrT k c))) ≫
    Proj.awayι (flopBaseGrading k) (flopContrT k c) (flopContrT_mem k c) one_pos

/-- The pieces of `f` agree on the overlaps of the charts. -/
theorem flopContrPiece_compat (c c' : Fin 6) :
    pullback.fst ((flopContrCover k).openCover.f c) ((flopContrCover k).openCover.f c') ≫
        flopContrPiece k c =
      pullback.snd ((flopContrCover k).openCover.f c) ((flopContrCover k).openCover.f c') ≫
        flopContrPiece k c' := by
  have hx : flopContrS k c * flopContrS k c' = flopContrS k c * flopContrS k c' := rfl
  change pullback.fst (Proj.awayι (flopGrading k) (flopContrS k c) (flopContrS_mem k c) one_pos)
      (Proj.awayι (flopGrading k) (flopContrS k c') (flopContrS_mem k c') one_pos) ≫ _ =
    pullback.snd (Proj.awayι (flopGrading k) (flopContrS k c) (flopContrS_mem k c) one_pos)
      (Proj.awayι (flopGrading k) (flopContrS k c') (flopContrS_mem k c') one_pos) ≫ _
  rw [← cancel_epi (Proj.pullbackAwayιIso (flopGrading k) (flopContrS_mem k c) one_pos
    (flopContrS_mem k c') one_pos hx).inv, Proj.pullbackAwayιIso_inv_fst_assoc,
    Proj.pullbackAwayιIso_inv_snd_assoc, flopContrPiece, flopContrPiece]
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  rw [← Spec.map_comp, ← Spec.map_comp]
  refine Proj.specMap_awayι_eq (flopBaseGrading k) (flopContrT_mem k c) (flopContrT_mem k c')
    ((awayMap (flopGrading k) (flopContrS_mem k c') hx).comp
      (Away.map (flopContrHom k (flopContrShift c)) (flopContrT k c)))
    ((awayMap (flopGrading k) (flopContrS_mem k c) (hx.trans (mul_comm _ _))).comp
      (Away.map (flopContrHom k (flopContrShift c')) (flopContrT k c'))) (fun n a ha => ?_)
  have key := flopContrHom_mul_pow k (flopContrShift c) (flopContrShift c')
    (flopBaseGen (flopContrBase c')) (flopBaseDeg_gen _) n a (by simpa using ha)
  simp only [RingHom.comp_apply, Away.map_mk, awayMap_mk]
  apply val_injective
  simp only [val_mul, val_pow, Away.val_mk, Localization.mk_pow, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, OneMemClass.coe_one, one_mul]
  linear_combination (flopContrS k c * flopContrS k c') ^ (2 * n) * key

/-! ## The contraction `f : X ⟶ Z` -/

/-- The contraction `f : X ⟶ Z` of the curve `C` to the vertex of the cone, glued from its pieces on the six charts of `X`. -/
def flopContraction : FlopX k ⟶ FlopZ k :=
  (flopContrCover k).openCover.glueMorphisms (flopContrPiece k) (flopContrPiece_compat k)

/-- On the chart `c` of `X`, the contraction is the piece `c`. -/
theorem awayι_comp_flopContraction (c : Fin 6) :
    Proj.awayι (flopGrading k) (flopContrS k c) (flopContrS_mem k c) one_pos ≫ flopContraction k =
      flopContrPiece k c :=
  (flopContrCover k).openCover.ι_glueMorphisms (flopContrPiece k) (flopContrPiece_compat k) c

/-- The contraction is a morphism over `k`. -/
theorem flopContraction_comp_FlopZStr : flopContraction k ≫ FlopZStr k = FlopXStr k := by
  refine (flopContrCover k).openCover.hom_ext _ _ fun c => ?_
  change Proj.awayι (flopGrading k) (flopContrS k c) (flopContrS_mem k c) one_pos ≫
      flopContraction k ≫ FlopZStr k =
    Proj.awayι (flopGrading k) (flopContrS k c) (flopContrS_mem k c) one_pos ≫ FlopXStr k
  rw [reassoc_of% awayι_comp_flopContraction, flopContrPiece, FlopZStr, FlopXStr,
    Category.assoc, Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  apply val_injective
  simp [Away.map, fromZeroRingHom, map_mk, flopBaseGradingZeroEquiv, flopGradingZeroEquiv,
    gradingZeroEquiv, flopContrHom_single]

/-- The contraction is proper, because `X` is proper and `Z` is separated over `k`. -/
instance : IsProper (flopContraction k) := by
  have : IsProper (flopContraction k ≫ FlopZStr k) := by
    rw [flopContraction_comp_FlopZStr]
    infer_instance
  exact IsProper.of_comp (flopContraction k) (FlopZStr k)

/-- The contraction is proper, as a morphism of the varieties `X ⟶ Z`. -/
theorem isProper_flopContraction : IsProper (flopContraction k) :=
  inferInstance

end MinimalModel
