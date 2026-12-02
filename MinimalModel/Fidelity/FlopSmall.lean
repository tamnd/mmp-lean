/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.FlopContraction
import MinimalModel.Fidelity.FlopSpaceCurve
import MinimalModel.Fidelity.FlopBaseTorus
import MinimalModel.Fidelity.BlowDownContraction

/-!
# The contraction of the small resolution is small and extremal

Let `f : X ⟶ Z` be the contraction of the small resolution `X` to the projective cone `Z` of `MinimalModel/Fidelity/FlopContraction.lean`. This file shows that `f` is a small birational morphism and an extremal contraction of the curve `C = D₂ ∩ D₄` of `MinimalModel/Fidelity/FlopSpaceCurve.lean`. This is for the check (2) of the statement S20 (`Termination`).

* A graded map of monoid algebras that matches the coordinates of two affine charts is a bijection of the rings of the charts (`MinimalModel.bijective_awayMap_of_awayChart`). So on the charts `0`, `1`, `2` and `3` of `X`, the piece of `f` is an open immersion onto the chart of `Z` at the base vertex under it (`MinimalModel.opensRange_flopContrPiece`).
* The preimage of the chart `U_c` of `Z` at a base vertex `c` is the chart `U_c` of `X` (`MinimalModel.flopContraction_preimage_flopBaseOpen`). So `f` is an isomorphism over `U_c` (`MinimalModel.isIso_flopContraction_restrict`), and `f` is birational (`MinimalModel.isBirationalHom_flopContraction`).
* Each prime divisor of `X` is in one of these four charts, because the torus divisors through the vertices `0`, `1` and `2` have no common point of codimension one. So `f` is small (`MinimalModel.isSmallHom_flopContraction`).
* The four charts of `Z` at the base vertices miss one point only, the vertex of the cone, which is closed (`MinimalModel.isClosed_singleton_of_notMem_flopBaseOpen`). The curve `C` is off the four charts of `X`, so `f` contracts it (`MinimalModel.isContracted_flopContraction_flopCurve`).
* A contracted curve is off the four charts of `X`, because `f` is injective on them. So it is in the charts `4` and `5`, where it is an axis of the chart, the axis of `C` (`MinimalModel.eq_flopCurve_of_isContracted`). So `f` is an extremal contraction (`MinimalModel.isExtremalContraction_flopContraction`).
-/

universe u

open AlgebraicGeometry CategoryTheory Limits Order HomogeneousLocalization AddMonoidAlgebra

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## Graded maps that match two charts -/

section AwayMap

/-- The ring of the chart at `s` is the ring of the chart at `t` when `s = t`. -/
def awayCongr {M : Type*} [AddCommMonoid M] (deg : M →+ ℕ) {s t : AddMonoidAlgebra k M}
    (h : s = t) : Away (gradeBy k deg) s ≃+* Away (gradeBy k deg) t := by
  subst h
  exact RingEquiv.refl _

theorem awayCongr_mk {M : Type*} [AddCommMonoid M] (deg : M →+ ℕ) {s t : AddMonoidAlgebra k M}
    (e : s = t) (hs : s ∈ gradeBy k deg 1) (ht : t ∈ gradeBy k deg 1) (n : ℕ)
    (a : AddMonoidAlgebra k M) (ha : a ∈ gradeBy k deg (n • 1)) :
    awayCongr deg e (Away.mk (gradeBy k deg) hs n a ha) = Away.mk (gradeBy k deg) ht n a ha := by
  subst e
  rfl

/-- Let `φ : M → N` keep the degree and match the coordinates of a chart `A` of `Proj k[M]` with the coordinates of a chart `B` of `Proj k[N]`. Then the graded map of `φ` is a bijection of the rings of the charts. Both rings are the polynomial ring, and the map is the identity on it. -/
theorem bijective_awayMap_of_awayChart {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {degM : M →+ ℕ} {degN : N →+ ℕ} (A : AwayChart degM (Fin 3)) (B : AwayChart degN (Fin 3))
    (φ : M →+ N) (hφ : ∀ m, degN (φ m) = degM m) (hu : ∀ l m, B.u l (φ m) = A.u l m)
    {t : AddMonoidAlgebra k M} (ht : single A.s (1 : k) = t) :
    Function.Bijective (Away.map (gradedMapDomain (k := k) φ hφ) t) := by
  subst ht
  have hs : φ A.s = B.s :=
    B.inj _ _ (by rw [hφ, A.deg_s, B.deg_s]) fun l => by rw [hu, A.u_s, B.u_s]
  have e : gradedMapDomain (k := k) φ hφ (single A.s (1 : k)) = single B.s 1 := by
    rw [gradedMapDomain_single, hs]
  have hd : ∀ a, B.dehomogenize (gradedMapDomain (k := k) φ hφ a) = A.dehomogenize a := by
    intro a
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | single m a =>
      rw [gradedMapDomain_single, AwayChart.dehomogenize_single, AwayChart.dehomogenize_single,
        show B.expMap (φ m) = A.expMap m from Finsupp.ext fun i => by
          rw [AwayChart.expMap_apply, AwayChart.expMap_apply, hu]]
  have key : ∀ x, B.awayToMv (awayCongr degN e
      (Away.map (gradedMapDomain (k := k) φ hφ) (single A.s 1) x)) = A.awayToMv x := by
    intro x
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (gradeBy k degM) A.single_s_mem x
    rw [Away.map_mk, awayCongr_mk degN e _ B.single_s_mem, AwayChart.awayToMv_mk,
      AwayChart.awayToMv_mk, hd]
  refine ⟨fun x y hxy => A.awayToMv_injective (by rw [← key x, ← key y, hxy]), fun y => ?_⟩
  refine ⟨A.awayEquiv (B.awayToMv (awayCongr degN e y)),
    (awayCongr degN e).injective (B.awayToMv_injective ?_)⟩
  rw [key, ← A.awayEquiv_symm_apply, RingEquiv.symm_apply_apply]

end AwayMap

/-! ## The pieces of `f` on the charts `0`, `1`, `2` and `3` of `X` -/

section Pieces

/-- The charts `0`, `1`, `2` and `3` of `X`, at the vertices `(0, 0, 0)`, `(2, 0, 0)`, `(0, 1, 0)` and `(2, 1, 0)` over the base vertices of `Q`. -/
def flopLift : Fin 4 → Fin 6 :=
  ![0, 1, 2, 3]

theorem flopContrT_flopLift (c : Fin 4) :
    flopContrT k (flopLift c) = single (flopBaseGen c.castSucc) (1 : k) := by
  fin_cases c <;> rfl

/-- The coordinates of the chart `c` of `X` match the coordinates of the base chart `c` of `Z` under the shift of the chart. -/
theorem flopAwayChart_u_flopShift (c : Fin 4) (l : Fin 3) (m : flopBaseMonoid) :
    (flopAwayChart (flopLift c)).u l (flopShift (flopContrShift (flopLift c)) m) =
      (flopBaseAwayChart c).u l m := by
  have h1 : flopIdx (flopLift c) l = flopBaseIdx c l := by
    fin_cases c <;> fin_cases l <;> rfl
  have h2 : flopIdx (flopLift c) l ≠ flopShiftIdx (flopContrShift (flopLift c)) := by
    fin_cases c <;> fin_cases l <;> decide
  change _ = m.1 (flopBaseIdx c l)
  rw [flopAwayChart_u, flopShift_apply, if_neg h2, add_zero, h1]

theorem bijective_flopContrPiece_map (c : Fin 4) :
    Function.Bijective (Away.map (flopContrHom k (flopContrShift (flopLift c)))
      (flopContrT k (flopLift c))) :=
  bijective_awayMap_of_awayChart (flopBaseAwayChart c) (flopAwayChart (flopLift c)) _ _
    (flopAwayChart_u_flopShift c) (flopContrT_flopLift c).symm

instance (c : Fin 4) : IsIso (CommRingCat.ofHom (Away.map
    (flopContrHom k (flopContrShift (flopLift c))) (flopContrT k (flopLift c)))) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_flopContrPiece_map c)

instance (c : Fin 4) : IsOpenImmersion (flopContrPiece k (flopLift c)) := by
  unfold flopContrPiece
  infer_instance

end Pieces

/-! ## The preimages of the charts of `Z` -/

section Preimage

theorem mem_range_awayι_flopContrS (c : Fin 6) (x : FlopX k) :
    x ∈ Set.range (Proj.awayι (flopGrading k) (flopContrS k c) (flopContrS_mem k c) one_pos) ↔
      x ∈ flopOpen k (flopVertex c) := by
  change x ∈ ((Proj.awayι (flopGrading k) (flopContrS k c) (flopContrS_mem k c)
    one_pos).opensRange : Set (FlopX k)) ↔ _
  rw [Proj.opensRange_awayι, flopContrS_eq]; rfl

theorem flopContraction_awayι_apply (c : Fin 6)
    (y : Spec (CommRingCat.of (Away (flopGrading k) (flopContrS k c)))) :
    flopContraction k (Proj.awayι (flopGrading k) (flopContrS k c) (flopContrS_mem k c) one_pos y) =
      flopContrPiece k c y := by
  rw [← Scheme.Hom.comp_apply, awayι_comp_flopContraction]

/-- On the chart `c` of `X`, the contraction maps a point into `D₊(t)` exactly when the point is in `D₊(ι t)`, for the shift `ι` of the chart. -/
theorem flopContraction_awayι_mem_iff (c : Fin 6) {t : FlopBaseRing k}
    (ht : t ∈ flopBaseGrading k 1)
    (y : Spec (CommRingCat.of (Away (flopGrading k) (flopContrS k c)))) :
    flopContraction k (Proj.awayι (flopGrading k) (flopContrS k c) (flopContrS_mem k c) one_pos y) ∈
        Proj.basicOpen (flopBaseGrading k) t ↔
      Proj.awayι (flopGrading k) (flopContrS k c) (flopContrS_mem k c) one_pos y ∈
        Proj.basicOpen (flopGrading k) (flopContrHom k (flopContrShift c) t) := by
  have h : Proj.awayι (flopGrading k) (flopContrS k c) (flopContrS_mem k c) one_pos ⁻¹ᵁ
        (flopContraction k ⁻¹ᵁ Proj.basicOpen (flopBaseGrading k) t) =
      Proj.awayι (flopGrading k) (flopContrS k c) (flopContrS_mem k c) one_pos ⁻¹ᵁ
        Proj.basicOpen (flopGrading k) (flopContrHom k (flopContrShift c) t) := by
    rw [← Scheme.Hom.comp_preimage, awayι_comp_flopContraction, flopContrPiece,
      Scheme.Hom.comp_preimage,
      Proj.awayι_preimage_basicOpen (flopBaseGrading k) (flopContrT_mem k c) one_pos ht one_pos,
      Proj.awayι_preimage_basicOpen (flopGrading k) (flopContrS_mem k c) one_pos
        (show flopContrHom k (flopContrShift c) t ∈ flopGrading k 1 from
          (flopContrHom k (flopContrShift c)).map_mem ht) one_pos,
      SpecMap_preimage_basicOpen]
    congr 1
    apply val_injective
    simp only [CommRingCat.hom_ofHom, Away.isLocalizationElem, Away.map_mk, Away.val_mk,
      map_pow] <;> rfl
  exact SetLike.ext_iff.mp h y

theorem flopBaseOpen_eq_basicOpen_flopContrT (c : Fin 4) :
    flopBaseOpen k c.castSucc = Proj.basicOpen (flopBaseGrading k) (flopContrT k (flopLift c)) := by
  rw [flopBaseOpen, flopContrT_flopLift]

/-- The images of the five generators of `k[S_Z]` under the two shifts, as indices of the generators of `k[S]`. -/
def flopShiftGen : Fin 2 → Fin 5 → Fin 8 :=
  ![![0, 6, 2, 7, 4], ![6, 1, 7, 3, 5]]

theorem flopShift_flopBaseGen_eq (e : Fin 2) (i : Fin 5) :
    flopShift e (flopBaseGen i) = flopGen (flopShiftGen e i) :=
  Subtype.ext (funext fun j => by fin_cases e <;> fin_cases i <;> fin_cases j <;> rfl)

/-- The image of the base vertex `c` under a shift is the vertex `c` of `P` or a lattice point on an edge through it. -/
theorem flopOpen_shiftGen_le (e : Fin 2) (c : Fin 4) :
    flopOpen k (flopShiftGen e c.castSucc) ≤ flopOpen k (flopVertex (flopLift c)) := by
  fin_cases e <;> fin_cases c <;>
    first
    | exact le_rfl
    | exact basicOpen_flopGen_le_of_two_nsmul k (b := 0) (by decide)
    | exact basicOpen_flopGen_le_of_two_nsmul k (b := 1) (by decide)
    | exact basicOpen_flopGen_le_of_two_nsmul k (b := 2) (by decide)
    | exact basicOpen_flopGen_le_of_two_nsmul k (b := 3) (by decide)

/-- The preimage of the chart `U_c` of `Z` at a base vertex is the chart `U_c` of `X` at the vertex over it. -/
theorem flopContraction_preimage_flopBaseOpen (c : Fin 4) :
    flopContraction k ⁻¹ᵁ flopBaseOpen k c.castSucc = flopOpen k (flopVertex (flopLift c)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨c', hc'⟩ := exists_mem_flopOpen x
    obtain ⟨y, rfl⟩ := (mem_range_awayι_flopContrS c' x).mpr hc'
    have h := (flopContraction_awayι_mem_iff c' (single_flopBaseGen_mem k c.castSucc) y).mp hx
    rw [flopContrHom_single, flopShift_flopBaseGen_eq] at h
    exact flopOpen_shiftGen_le (flopContrShift c') c h
  · intro hx
    obtain ⟨y, rfl⟩ := (mem_range_awayι_flopContrS (flopLift c) x).mpr hx
    show flopContraction k (Proj.awayι (flopGrading k) (flopContrS k (flopLift c))
      (flopContrS_mem k _) one_pos y) ∈ flopBaseOpen k c.castSucc
    rw [flopContraction_awayι_apply, flopBaseOpen_eq_basicOpen_flopContrT, flopContrPiece,
      Scheme.Hom.comp_apply,
      ← Proj.opensRange_awayι (flopBaseGrading k) _ (flopContrT_mem k (flopLift c)) one_pos]
    exact ⟨_, rfl⟩

theorem opensRange_flopContrPiece (c : Fin 4) :
    (flopContrPiece k (flopLift c)).opensRange = flopBaseOpen k c.castSucc := by
  have h := Scheme.Hom.opensRange_comp_of_isIso (Spec.map (CommRingCat.ofHom (Away.map
    (flopContrHom k (flopContrShift (flopLift c))) (flopContrT k (flopLift c)))))
    (Proj.awayι (flopBaseGrading k) (flopContrT k (flopLift c)) (flopContrT_mem k _) one_pos)
  rw [Proj.opensRange_awayι] at h
  rw [flopBaseOpen_eq_basicOpen_flopContrT, ← h]
  rfl

/-- The contraction is an isomorphism over the chart `U_c` of `Z` at a base vertex. -/
theorem isIso_flopContraction_restrict (c : Fin 4) :
    IsIso (flopContraction k ∣_ (flopContrPiece k (flopLift c)).opensRange) :=
  isIso_morphismRestrict_of_comp_eq _
    (Proj.awayι (flopGrading k) (flopContrS k (flopLift c)) (flopContrS_mem k _) one_pos) _
    (awayι_comp_flopContraction k (flopLift c))
    (by
      rw [opensRange_flopContrPiece, flopContraction_preimage_flopBaseOpen, Proj.opensRange_awayι,
        flopContrS_eq]; rfl)

/-- The contraction is birational: it is an isomorphism over the chart of `Z` at the base vertex `(0, 0, 0)`. -/
theorem isBirationalHom_flopContraction : IsBirationalHom (flopContraction k) := by
  refine ⟨(flopContrPiece k (flopLift 0)).opensRange, ⟨flopBaseChart k 0 (spaceOrigin k), ?_⟩,
    isIso_flopContraction_restrict 0⟩
  rw [SetLike.mem_coe, opensRange_flopContrPiece]
  exact (mem_range_flopBaseChart_iff 0 _).mp ⟨spaceOrigin k, rfl⟩

end Preimage

/-! ## The contraction is small -/

section Small

/-- A prime divisor of `X` off the open set `Uᵢ` is a torus divisor `Dₓ` with a positive exponent at `x` of the lattice point `i`. -/
theorem exists_eq_flopTorusPrime_of_notMem {P : PrimeDivisor (flopSpace k)} {i : Fin 8}
    (h : P.1 ∉ flopOpen k i) : ∃ x, flopGenVec i x ≠ 0 ∧ P = flopTorusPrime k x := by
  obtain ⟨c, hc⟩ := exists_mem_range_flopChart k P.1
  obtain ⟨l, hl, hsp⟩ := exists_specializes_flopTorusPrime hc h
  exact ⟨_, hl, (PrimeDivisor.eq_of_specializes hsp).symm⟩

/-- Each prime divisor of `X` is in one of the charts `0`, `1`, `2` and `3`: no torus divisor passes through the vertices `0`, `1` and `2`. -/
theorem exists_mem_flopOpen_flopLift (P : PrimeDivisor (flopSpace k)) :
    ∃ c : Fin 4, P.1 ∈ flopOpen k (flopVertex (flopLift c)) := by
  by_contra hP
  have hP' : ∀ c : Fin 4, P.1 ∉ flopOpen k (flopVertex (flopLift c)) := fun c hc => hP ⟨c, hc⟩
  obtain ⟨x, hx, rfl⟩ := exists_eq_flopTorusPrime_of_notMem (hP' 0)
  have h1 := hP' 1
  have h2 := hP' 2
  rw [flopTorusPrime_mem_iff] at h1 h2
  clear hP hP'
  revert hx h1 h2
  fin_cases x <;> decide

/-- The contraction is small: it is birational, and an isomorphism near the generic point of each prime divisor of `X`. -/
theorem isSmallHom_flopContraction :
    IsSmallHom (Y := flopSpace k) (Z := flopBase k) (flopContraction k) := by
  refine ⟨isBirationalHom_flopContraction, fun P => ?_⟩
  obtain ⟨c, hc⟩ := exists_mem_flopOpen_flopLift P
  refine ⟨(flopContrPiece k (flopLift c)).opensRange, ?_, isIso_flopContraction_restrict c⟩
  rw [opensRange_flopContrPiece]
  exact (flopContraction_preimage_flopBaseOpen c).ge hc

end Small

/-! ## The vertex of the cone -/

section Apex

/-- Each element `f` of `k[N]` is a constant `a` modulo each ideal that contains the four generators. -/
theorem conifold_exists_sub_single_zero_mem (f : ConifoldRing k) :
    ∃ a : k, ∀ Q : Ideal (ConifoldRing k),
      (∀ c : Fin 4, single (flopBaseApexπ (flopBaseGen c.castSucc)) (1 : k) ∈ Q) →
        f - single 0 a ∈ Q := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero =>
    exact ⟨0, fun Q _ => by rw [AddMonoidAlgebra.single_zero, sub_zero]; exact Q.zero_mem⟩
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    refine ⟨a + b, fun Q hQ => ?_⟩
    have e : f + g - single 0 (a + b) = (f - single 0 a) + (g - single 0 b) := by
      rw [AddMonoidAlgebra.single_add]
      abel
    rw [e]
    exact Q.add_mem (ha Q hQ) (hb Q hQ)
  | single v b =>
    by_cases hv : v = 0
    · subst hv
      exact ⟨b, fun Q _ => by rw [sub_self]; exact Q.zero_mem⟩
    · refine ⟨0, fun Q hQ => ?_⟩
      rw [AddMonoidAlgebra.single_zero, sub_zero]
      obtain ⟨j, hj⟩ : ∃ j, v.1 j ≠ 0 := by
        by_contra h
        exact hv (Subtype.ext (funext fun j => Classical.byContradiction fun hj => h ⟨j, hj⟩))
      have e : single v b = single 0 b * single v (1 : k) := by
        rw [single_mul_single, zero_add, mul_one]
      rw [e]
      exact Q.mul_mem_left _ (ker_conifoldFace_le hQ j ((single_mem_ker_conifoldFace_iff j v).mpr hj))

/-- Let `Q` be a prime ideal and `f - a ∈ Q` for a constant `a`. Then `f ∈ Q` exactly when `a = 0`. -/
theorem conifold_mem_iff_of_gens_mem {Q : Ideal (ConifoldRing k)} [Q.IsPrime] (f : ConifoldRing k)
    (a : k) (ha : f - single 0 a ∈ Q) : f ∈ Q ↔ a = 0 := by
  constructor
  · intro hf
    by_contra ha0
    have h1 : single 0 a ∈ Q := by
      have := Q.sub_mem hf ha
      rwa [sub_sub_cancel] at this
    have hu : IsUnit (single 0 a : ConifoldRing k) :=
      IsUnit.of_mul_eq_one (single 0 a⁻¹) (by
        rw [single_mul_single, add_zero, mul_inv_cancel₀ ha0, ← AddMonoidAlgebra.one_def])
    exact Ideal.IsPrime.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem _ h1 hu)
  · rintro rfl
    rwa [AddMonoidAlgebra.single_zero, sub_zero] at ha

/-- There is one prime ideal of `k[N]` that contains the four generators, the ideal of the vertex. -/
theorem conifold_prime_eq_of_gens_mem {q q' : PrimeSpectrum (ConifoldRing k)}
    (hq : ∀ c : Fin 4, single (flopBaseApexπ (flopBaseGen c.castSucc)) (1 : k) ∈ q.asIdeal)
    (hq' : ∀ c : Fin 4, single (flopBaseApexπ (flopBaseGen c.castSucc)) (1 : k) ∈ q'.asIdeal) :
    q.asIdeal = q'.asIdeal := by
  ext f
  obtain ⟨a, ha⟩ := conifold_exists_sub_single_zero_mem f
  rw [conifold_mem_iff_of_gens_mem f a (ha _ hq), conifold_mem_iff_of_gens_mem f a (ha _ hq')]

/-- A point of `Z` off the four charts at the base vertices is in the chart at the apex, at a prime ideal that contains the four generators. -/
theorem exists_eq_flopBaseApexChart_of_notMem {z : FlopZ k}
    (h : ∀ c : Fin 4, z ∉ flopBaseOpen k c.castSucc) :
    ∃ q, z = flopBaseApexChart k q ∧
      ∀ c : Fin 4, single (flopBaseApexπ (flopBaseGen c.castSucc)) (1 : k) ∈
        (toConifoldPrime q).asIdeal := by
  rcases exists_mem_range_flopBaseChart k z with ⟨c, hc⟩ | ⟨q, rfl⟩
  · exact absurd ((mem_range_flopBaseChart_iff c z).mp hc) (h c)
  · refine ⟨q, rfl, fun c => ?_⟩
    have := h c
    rwa [flopBaseApexChart_mem_iff, not_not] at this

/-- There is one point of `Z` off the four charts at the base vertices, the vertex of the cone. -/
theorem eq_of_notMem_flopBaseOpen {z z' : FlopZ k} (h : ∀ c : Fin 4, z ∉ flopBaseOpen k c.castSucc)
    (h' : ∀ c : Fin 4, z' ∉ flopBaseOpen k c.castSucc) : z = z' := by
  obtain ⟨q, rfl, hq⟩ := exists_eq_flopBaseApexChart_of_notMem h
  obtain ⟨q', rfl, hq'⟩ := exists_eq_flopBaseApexChart_of_notMem h'
  have e : toConifoldPrime q = toConifoldPrime q' :=
    PrimeSpectrum.ext (conifold_prime_eq_of_gens_mem hq hq')
  exact congrArg (flopBaseApexChart k) e

/-- The vertex of the cone is a closed point: it is the complement of the four charts at the base vertices. -/
theorem isClosed_singleton_of_notMem_flopBaseOpen {z : FlopZ k}
    (h : ∀ c : Fin 4, z ∉ flopBaseOpen k c.castSucc) : IsClosed ({z} : Set (FlopZ k)) := by
  have e : ({z} : Set (FlopZ k)) =
      ((⨆ c : Fin 4, flopBaseOpen k c.castSucc : (FlopZ k).Opens) : Set (FlopZ k))ᶜ := by
    ext z'
    simp only [Set.mem_singleton_iff, Set.mem_compl_iff, SetLike.mem_coe,
      TopologicalSpace.Opens.mem_iSup, not_exists]
    exact ⟨fun hz => by rw [hz]; exact h, fun hz' => eq_of_notMem_flopBaseOpen hz' h⟩
  rw [e]
  exact (TopologicalSpace.Opens.isOpen _).isClosed_compl

end Apex

/-! ## The contracted curves -/

section Contracted

/-- The curve `C` is off the charts `0`, `1`, `2` and `3` of `X`. -/
theorem flopCurve_notMem_flopOpen (c : Fin 4) :
    (flopCurve k).1 ∉ flopOpen k (flopVertex (flopLift c)) := by
  rw [flopCurve_mem_flopOpen_iff]
  fin_cases c <;> decide

theorem flopContraction_flopCurve_notMem (c : Fin 4) :
    (flopContraction k).base (flopCurve k).1 ∉ flopBaseOpen k c.castSucc := fun h =>
  flopCurve_notMem_flopOpen c ((flopContraction_preimage_flopBaseOpen c).le
    (show (flopCurve k).1 ∈ flopContraction k ⁻¹ᵁ flopBaseOpen k c.castSucc from h))

/-- The contraction contracts the curve `C` to the vertex of the cone. -/
theorem isContracted_flopContraction_flopCurve :
    IsContracted (X := flopSpace k) (flopContraction k) (flopCurve k) :=
  isClosed_singleton_of_notMem_flopBaseOpen flopContraction_flopCurve_notMem

/-- The contraction is injective on the chart `U_c` of `X`, for `c` a vertex over a base vertex. -/
theorem injOn_flopContraction (c : Fin 4) {x x' : FlopX k}
    (hx : x ∈ flopOpen k (flopVertex (flopLift c))) (hx' : x' ∈ flopOpen k (flopVertex (flopLift c)))
    (h : flopContraction k x = flopContraction k x') : x = x' := by
  obtain ⟨y, rfl⟩ := (mem_range_awayι_flopContrS (flopLift c) x).mpr hx
  obtain ⟨y', rfl⟩ := (mem_range_awayι_flopContrS (flopLift c) x').mpr hx'
  rw [flopContraction_awayι_apply, flopContraction_awayι_apply] at h
  rw [(flopContrPiece k (flopLift c)).isOpenEmbedding.injective h]

/-- A contracted curve is off the charts `0`, `1`, `2` and `3` of `X`: there, the contraction is injective, so it does not map a curve and a point under it to the same point. -/
theorem notMem_flopOpen_of_isContracted {C : Curve (flopSpace k)}
    (hC : IsContracted (X := flopSpace k) (flopContraction k) C) (c : Fin 4) :
    C.1 ∉ flopOpen k (flopVertex (flopLift c)) := by
  intro hm
  have hne : ¬IsMin C.1 := fun h => by
    have := height_eq_zero.mpr h
    rw [C.2] at this
    exact one_ne_zero this
  obtain ⟨y, hy⟩ := not_isMin_iff.mp hne
  have hsp : C.1 ⤳ y := Scheme.le_iff_specializes.mp hy.le
  have hfy : flopContraction k y = flopContraction k C.1 := by
    have := specializes_iff_mem_closure.mp (hsp.map (flopContraction k).continuous)
    have hcl : closure ({flopContraction k C.1} : Set (FlopZ k)) = {flopContraction k C.1} :=
      hC.closure_eq
    rwa [hcl, Set.mem_singleton_iff] at this
  have hy' : y ∈ flopOpen k (flopVertex (flopLift c)) := by
    rw [← flopContraction_preimage_flopBaseOpen]
    show flopContraction k y ∈ flopBaseOpen k c.castSucc
    rw [hfy]
    exact (flopContraction_preimage_flopBaseOpen c).ge hm
  exact hy.ne (injOn_flopContraction c hy' hm hfy)

/-- Two points of height one, one a specialization of the other, are equal. -/
theorem eq_of_specializes_of_height_eq {X : Scheme} {a b : X} (h : a ⤳ b) (ha : height a = 1)
    (hb : height b = 1) : a = b := by
  by_contra hne
  have hlt : b < a := (Scheme.le_iff_specializes.mpr h).lt_of_not_ge fun hge =>
    hne (h.antisymm (Scheme.le_iff_specializes.mp hge)).eq
  have := height_strictMono hlt (by rw [hb]; exact ENat.one_lt_top)
  rw [ha, hb] at this
  exact lt_irrefl _ this

variable (k) in
/-- The retraction of `k[T₀, T₁, T₂]` onto `k[Tₗ]`, which kills the other two coordinates. -/
def axisRetract (l : Fin 3) : SpaceRing k 3 →ₐ[k] SpaceRing k 3 :=
  (Polynomial.aeval (MvPolynomial.X l)).comp (SpaceChart.axisMap k 3 l)

theorem axisRetract_X (l m : Fin 3) :
    axisRetract k l (MvPolynomial.X m) = if m = l then MvPolynomial.X l else 0 := by
  rw [axisRetract, AlgHom.comp_apply, SpaceChart.axisMap_X]
  split_ifs
  · rw [Polynomial.aeval_X]
  · rw [map_zero]

/-- An ideal of `k[T₀, T₁, T₂]` that contains the coordinates other than `Tₗ` contains the ideal of the axis `l`. -/
theorem ker_axisMap_le {I : Ideal (SpaceRing k 3)} {l : Fin 3}
    (h : ∀ m, m ≠ l → MvPolynomial.X m ∈ I) : RingHom.ker (SpaceChart.axisMap k 3 l) ≤ I := by
  have hsub : ∀ f, f - axisRetract k l f ∈ I := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, sub_self]
      exact I.zero_mem
    | add p q hp hq =>
      rw [map_add, add_sub_add_comm]
      exact I.add_mem hp hq
    | mul_X p m hp =>
      by_cases hm : m = l
      · rw [map_mul, axisRetract_X, if_pos hm, hm, ← sub_mul]
        exact I.mul_mem_right _ hp
      · rw [map_mul, axisRetract_X, if_neg hm, mul_zero, sub_zero]
        exact I.mul_mem_left _ (h m hm)
  intro f hf
  rw [RingHom.mem_ker] at hf
  have h0 : axisRetract k l f = 0 := by
    rw [axisRetract, AlgHom.comp_apply, hf, map_zero]
  have := hsub f
  rwa [h0, sub_zero] at this

/-- Let `y` be a point of the chart `c` off `Uᵢ`, where the lattice point `i` is the coordinate `Tₗ` of the chart. Then `Tₗ` vanishes at `y`. -/
theorem X_mem_of_flopChart_notMem {c : Fin 6} {i : Fin 8} {y : (affineSpace k 3).toScheme}
    (l : Fin 3) (hy : flopChart k c y ∉ flopOpen k i)
    (hm : flopMono k c (flopGenVec i) = MvPolynomial.X l) :
    MvPolynomial.X l ∈ (AffSpace.toPrime y).asIdeal := by
  rw [flopChart_mem_iff, not_not, monomial_expMap_eq_flopMono, flopGen_val, hm] at hy
  exact hy

/-- A point of height one of the chart `c`, where the coordinates other than `Tₗ` vanish, is the axis `l`. -/
theorem flopChart_eq_axisPoint {c : Fin 6} {l : Fin 3} {y : (affineSpace k 3).toScheme}
    (hX : ∀ m, m ≠ l → MvPolynomial.X m ∈ (AffSpace.toPrime y).asIdeal)
    (hh : height (flopChart k c y) = 1) : y = SpaceChart.axisPoint k 3 l := by
  have hle : (AffSpace.toPrime (SpaceChart.axisPoint k 3 l)).asIdeal ≤
      (AffSpace.toPrime y).asIdeal := by
    rw [SpaceChart.toPrime_axisPoint]
    exact ker_axisMap_le hX
  have h1 : height (flopChart k c (SpaceChart.axisPoint k 3 l)) = 1 :=
    (flopSpaceChart k c).height_hom_axisPoint (height_genericPoint_flopSpace k) l
  have e := eq_of_specializes_of_height_eq
    (((PrimeSpectrum.le_iff_specializes _ _).mp hle).map (flopChart k c).continuous) h1 hh
  exact ((flopChart k c).isOpenEmbedding.injective e).symm

/-- The axis of the charts `4` and `5` that is the curve `C`. -/
def flopAxis : Fin 6 → Fin 3 :=
  ![0, 0, 0, 0, 0, 1]

/-- A point off the charts `0`, `1`, `2` and `3` of `X` is in the charts `4` and `5` only. -/
theorem flopChart_index_of_notMem {x : FlopX k} {c : Fin 6}
    (hn : ∀ c' : Fin 4, x ∉ flopOpen k (flopVertex (flopLift c')))
    (hc : x ∈ Set.range (flopChart k c)) : c = 4 ∨ c = 5 := by
  have hm := (mem_range_flopChart_iff c x).mp hc
  fin_cases c
  · exact (hn 0 hm).elim
  · exact (hn 1 hm).elim
  · exact (hn 2 hm).elim
  · exact (hn 3 hm).elim
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A point of height one off the charts `0`, `1`, `2` and `3` of `X` is the axis of `C` in its chart. -/
theorem eq_flopChart_axisPoint {x : (flopSpace k).toScheme} {c : Fin 6} (hx : height x = 1)
    (hn : ∀ c' : Fin 4, x ∉ flopOpen k (flopVertex (flopLift c')))
    (hc : x ∈ Set.range (flopChart k c)) :
    x = flopChart k c (SpaceChart.axisPoint k 3 (flopAxis c)) := by
  have h4 := flopChart_index_of_notMem hn hc
  obtain ⟨y, rfl⟩ := hc
  suffices y = SpaceChart.axisPoint k 3 (flopAxis c) by rw [this]
  refine flopChart_eq_axisPoint (fun m hm => ?_) hx
  rcases h4 with rfl | rfl <;> fin_cases m
  · exact (hm rfl).elim
  · refine X_mem_of_flopChart_notMem 1 (hn 2) ?_
    change (MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ 0 : SpaceRing k 3) =
      MvPolynomial.X 1
    simp only [pow_zero, pow_one, one_mul, mul_one]
  · refine X_mem_of_flopChart_notMem 2 (hn 0) ?_
    change (MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 1 : SpaceRing k 3) =
      MvPolynomial.X 2
    simp only [pow_zero, pow_one, one_mul]
  · refine X_mem_of_flopChart_notMem 0 (hn 3) ?_
    change (MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 0 : SpaceRing k 3) =
      MvPolynomial.X 0
    simp only [pow_zero, pow_one, mul_one]
  · exact (hm rfl).elim
  · refine X_mem_of_flopChart_notMem 2 (hn 1) ?_
    change (MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 1 : SpaceRing k 3) =
      MvPolynomial.X 2
    simp only [pow_zero, pow_one, one_mul]

/-- The contraction contracts only the curve `C`. -/
theorem eq_flopCurve_of_isContracted {C : Curve (flopSpace k)}
    (hC : IsContracted (X := flopSpace k) (flopContraction k) C) : C = flopCurve k := by
  have hn := notMem_flopOpen_of_isContracted hC
  obtain ⟨c, hc⟩ := exists_mem_range_flopChart k C.1
  have h4 := flopChart_index_of_notMem hn hc
  have hc' := (flopCurve_mem_range_flopChart_iff (k := k) c).mpr h4
  refine Subtype.ext ?_
  rw [eq_flopChart_axisPoint C.2 hn hc,
    eq_flopChart_axisPoint (flopCurve k).2 flopCurve_notMem_flopOpen hc']

/-- The contraction is an extremal contraction: it contracts the curve `C` only. -/
theorem isExtremalContraction_flopContraction (I : IntersectionData (flopSpace k)) :
    IsExtremalContraction I (X := flopSpace k) (flopContraction k) :=
  ⟨flopCurve k, isContracted_flopContraction_flopCurve, fun C hC =>
    ⟨1, one_pos, by rw [eq_flopCurve_of_isContracted hC, one_smul]⟩⟩

end Contracted

end MinimalModel
