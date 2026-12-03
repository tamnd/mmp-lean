/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import MinimalModel.ForMathlib.Gordan
import MinimalModel.ForMathlib.MonoidAlgebraAway
import MinimalModel.Toric.RayPrime

/-!
# The section ring of an integral divisor on a toric variety

Step B3a of milestone S6. Let `Σ` be a fan in `N_ℝ = ℝⁿ` and `D = Σ a_ρ D_ρ` an integral torus-invariant divisor. The section ring of `D` is the monoid algebra `k[S_D]` of the monoid

`S_D = {(m, d) ∈ M × ℤ : d ≥ 0 and ⟨m, u_ρ⟩ + d a_ρ ≥ 0 for each ray ρ}`,

graded by `d` (`MinimalModel.Toric.Fan.sectionMonoid`, `MinimalModel.Toric.Fan.sectionGrading`). The part of degree `d` has the basis of the lattice points `m` of the polyhedron `d P_D`, where `P_D = {m : ⟨m, u_ρ⟩ ≥ -a_ρ}`. So it is the space of the global sections of `𝒪(dD)` (Cox, Little and Schenck, Proposition 4.3.3 and Section 7.1).

* The monoid `S_D` is cut out of `ℤⁿ × ℤ` by finitely many integral inequalities. So it is finitely generated, by Gordan's lemma (`MinimalModel.Toric.Fan.fg_sectionMonoid`).
* For a complete fan, `0` is the only element of `S_D` of degree zero (`MinimalModel.Toric.Fan.eq_zero_of_sectionDeg_eq_zero`). A lattice point `m` with `⟨m, u_ρ⟩ ≥ 0` for each ray is nonnegative on each cone, so on all of `N_ℝ`, and so `m = 0`. Thus the part of degree zero of `k[S_D]` is `k`.
* A monoid algebra `k[M]` with `M` finitely generated is of finite type over the part of degree zero, for each grading by a degree `M → ℕ` (`AddMonoidAlgebra.finiteType_gradeBy_zero`).
* So `Proj k[S_D] → Spec k` is proper, for a complete fan (`MinimalModel.Toric.Fan.isProper_sectionProjStr`). This is the properness of `Proj` of a graded ring of finite type over its part of degree zero (Hartshorne, Proposition II.4.9, and `Proj.toSpecZero` in Mathlib).

For a strictly convex `D`, the next steps B3b, B4a and B4b identify `Proj k[S_D]` with `X_Σ` (Cox, Little and Schenck, Theorem 7.1.13).
-/

universe u

open CategoryTheory AlgebraicGeometry AddMonoidAlgebra

noncomputable section

/-! ## Monoid algebras of finite type over the part of degree zero -/

namespace AddMonoidAlgebra

variable {k : Type u} [Field k] {M : Type*} [AddCommMonoid M] (deg : M →+ ℕ)

/-- Let `T` generate the monoid `M`, and grade `k[M]` by a degree `M → ℕ`. Then the monomials `χ^t`, `t ∈ T`, generate `k[M]` as an algebra over its part of degree zero. -/
theorem adjoin_gradeBy_zero_eq_top {T : Set M} (hT : AddSubmonoid.closure T = ⊤) :
    Algebra.adjoin (gradeBy k deg 0) ((fun m => (single m 1 : AddMonoidAlgebra k M)) '' T) = ⊤ := by
  set B := Algebra.adjoin (gradeBy k deg 0) ((fun m => (single m 1 : AddMonoidAlgebra k M)) '' T)
  have hmon : ∀ m : M, (single m 1 : AddMonoidAlgebra k M) ∈ B := by
    intro m
    have hm : m ∈ AddSubmonoid.closure T := by
      rw [hT]
      trivial
    induction hm using AddSubmonoid.closure_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | zero => exact one_mem B
    | add x y _ _ hx hy =>
      rw [← mul_one (1 : k), ← single_mul_single]
      exact mul_mem hx hy
  refine Algebra.eq_top_iff.mpr fun a => ?_
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => exact zero_mem B
  | add a b ha hb => exact add_mem ha hb
  | single m c =>
    have h : (single m c : AddMonoidAlgebra k M) =
        algebraMap (gradeBy k deg 0) (AddMonoidAlgebra k M)
          ⟨single 0 c, single_mem_gradeBy_of_eq _ (map_zero _) c⟩ * single m 1 := by
      rw [SetLike.GradeZero.algebraMap_apply, single_mul_single, zero_add, mul_one]
    rw [h]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) (hmon m)

/-- Let `M` be a finitely generated monoid, and grade `k[M]` by a degree `M → ℕ`. Then `k[M]` is of finite type over its part of degree zero. -/
theorem finiteType_gradeBy_zero [AddMonoid.FG M] :
    Algebra.FiniteType (gradeBy k deg 0) (AddMonoidAlgebra k M) := by
  obtain ⟨T, hT, hfin⟩ := AddMonoid.fg_iff.mp ‹AddMonoid.FG M›
  exact ⟨Subalgebra.fg_def.mpr ⟨_, hfin.image _, adjoin_gradeBy_zero_eq_top deg hT⟩⟩

end AddMonoidAlgebra

namespace MinimalModel.Toric.Fan

variable {n : ℕ}

/-- **A complete fan has no nonzero lattice point that is nonnegative on all rays.** Let `m` be a lattice point with `⟨m, u_ρ⟩ ≥ 0` for each ray `ρ`. Then `m` is nonnegative on each cone of the fan, since each cone is spanned by its rays. The cones cover `N_ℝ`, so `⟨m, -m⟩ ≥ 0`, and thus `m = 0`. -/
theorem IsComplete.eq_zero_of_forall_generator_nonneg {F : Fan n} (hF : F.IsComplete)
    {m : Fin n → ℤ} (hm : ∀ ρ : F.Ray, 0 ≤ m ⬝ᵥ F.generator ρ) : m = 0 := by
  have hmem : toNR (-m) ∈ F.support := by
    rw [hF]
    exact Set.mem_univ _
  obtain ⟨σ, hσ, hv⟩ := F.mem_support.mp hmem
  have hdual := (F.mem_dualMonoid_iff_generator hσ m).mpr fun ρ _ => hm ρ
  have h := hdual _ hv
  rw [toNR_dotProduct_toNR, Int.cast_nonneg_iff, dotProduct_neg, neg_nonneg] at h
  have h' : 0 ≤ m ⬝ᵥ m := Finset.sum_nonneg fun i _ => mul_self_nonneg (m i)
  exact dotProduct_self_eq_zero.mp (le_antisymm h h')

variable (F : Fan n)

/-! ## The section monoid -/

/-- The linear forms that cut out the section monoid `S_D` of an integral divisor `D = Σ a_ρ D_ρ` in `ℤⁿ × ℤ`: the degree `(m, d) ↦ d`, and `(m, d) ↦ ⟨m, u_ρ⟩ + d a_ρ` for each ray `ρ`. -/
def sectionForm (D : F.TDivisor ℤ) : Option F.Ray → ((Fin n → ℤ) × ℤ) →+ ℤ
  | none => AddMonoidHom.snd (Fin n → ℤ) ℤ
  | some ρ => AddMonoidHom.mk' (fun x => x.1 ⬝ᵥ F.generator ρ + D ρ * x.2) fun a b => by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, mul_add]
      ring

/-- **The section monoid** `S_D` of an integral divisor `D = Σ a_ρ D_ρ`: the pairs `(m, d)` in `ℤⁿ × ℤ` with `d ≥ 0` and `⟨m, u_ρ⟩ + d a_ρ ≥ 0` for each ray `ρ`. The pairs of degree `d` are the lattice points of `d P_D`, the characters `χ^m` of the global sections of `𝒪(dD)` (Cox, Little and Schenck, Proposition 4.3.3). -/
def sectionMonoid (D : F.TDivisor ℤ) : AddSubmonoid ((Fin n → ℤ) × ℤ) :=
  AddSubmonoid.nonnegLocus (F.sectionForm D)

theorem mem_sectionMonoid {D : F.TDivisor ℤ} {x : (Fin n → ℤ) × ℤ} :
    x ∈ F.sectionMonoid D ↔ 0 ≤ x.2 ∧ ∀ ρ : F.Ray, 0 ≤ x.1 ⬝ᵥ F.generator ρ + D ρ * x.2 := by
  rw [sectionMonoid, AddSubmonoid.mem_nonnegLocus, Option.forall]
  rfl

/-- The additive isomorphism `ℤ^{Option (Fin n)} ≅ ℤⁿ × ℤ`, with the coordinate `none` as the last factor. -/
def optionPiEquiv : (Option (Fin n) → ℤ) ≃+ (Fin n → ℤ) × ℤ where
  toFun x := (fun i => x (some i), x none)
  invFun p o := o.elim p.2 p.1
  left_inv x := by
    funext o
    cases o <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- **Gordan's lemma for the section monoid.** The monoid `S_D` is finitely generated, since it is cut out of `ℤⁿ × ℤ` by finitely many integral inequalities (Cox, Little and Schenck, Proposition 1.2.17). -/
theorem fg_sectionMonoid (D : F.TDivisor ℤ) : (F.sectionMonoid D).FG := by
  set e := (optionPiEquiv (n := n)).toAddMonoidHom
  have h := AddSubmonoid.fg_nonnegLocus fun i => (F.sectionForm D i).comp e
  have he : (AddSubmonoid.nonnegLocus fun i => (F.sectionForm D i).comp e).map e =
      F.sectionMonoid D := by
    ext x
    rw [AddSubmonoid.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact AddSubmonoid.mem_nonnegLocus.mpr fun i => AddSubmonoid.mem_nonnegLocus.mp hy i
    · intro hx
      refine ⟨optionPiEquiv.symm x, AddSubmonoid.mem_nonnegLocus.mpr fun i => ?_, ?_⟩
      · change 0 ≤ F.sectionForm D i (optionPiEquiv (optionPiEquiv.symm x))
        rw [AddEquiv.apply_symm_apply]
        exact AddSubmonoid.mem_nonnegLocus.mp hx i
      · exact AddEquiv.apply_symm_apply _ x
  rw [← he]
  exact h.map e

instance (D : F.TDivisor ℤ) : AddMonoid.FG (F.sectionMonoid D) :=
  (AddMonoid.fg_iff_addSubmonoid_fg _).mpr (F.fg_sectionMonoid D)

/-- The degree `(m, d) ↦ d` on the section monoid `S_D`. -/
def sectionDeg (D : F.TDivisor ℤ) : F.sectionMonoid D →+ ℕ where
  toFun x := (x : (Fin n → ℤ) × ℤ).2.toNat
  map_zero' := rfl
  map_add' x y := by
    have hx := (F.mem_sectionMonoid.mp x.2).1
    have hy := (F.mem_sectionMonoid.mp y.2).1
    show (((x + y : F.sectionMonoid D) : (Fin n → ℤ) × ℤ).2).toNat = _
    rw [AddSubmonoid.coe_add, Prod.snd_add]
    omega

theorem sectionDeg_apply (D : F.TDivisor ℤ) (x : F.sectionMonoid D) :
    F.sectionDeg D x = (x : (Fin n → ℤ) × ℤ).2.toNat :=
  rfl

/-- For a complete fan, `0` is the only element of `S_D` of degree zero. An element `(m, 0)` has `⟨m, u_ρ⟩ ≥ 0` for each ray `ρ`, so `m = 0` (`MinimalModel.Toric.Fan.IsComplete.eq_zero_of_forall_generator_nonneg`). -/
theorem eq_zero_of_sectionDeg_eq_zero (hF : F.IsComplete) (D : F.TDivisor ℤ)
    (x : F.sectionMonoid D) (hx : F.sectionDeg D x = 0) : x = 0 := by
  obtain ⟨⟨m, d⟩, hm⟩ := x
  rw [mem_sectionMonoid] at hm
  rw [sectionDeg_apply] at hx
  change d.toNat = 0 at hx
  have hd : d = 0 := by
    have := hm.1
    change 0 ≤ d at this
    omega
  subst hd
  have hm0 : ∀ ρ : F.Ray, 0 ≤ m ⬝ᵥ F.generator ρ := fun ρ => by
    simpa using hm.2 ρ
  obtain rfl := hF.eq_zero_of_forall_generator_nonneg hm0
  exact Subtype.ext rfl

/-! ## The section ring and its `Proj` -/

variable (k : Type u) [Field k]

/-- **The section ring** `k[S_D] = ⊕_{d ≥ 0} H⁰(X_Σ, 𝒪(dD))` of an integral divisor `D` (Cox, Little and Schenck, Section 7.1). -/
abbrev SectionRing (D : F.TDivisor ℤ) : Type u :=
  AddMonoidAlgebra k (F.sectionMonoid D)

/-- The grading of the section ring `k[S_D]` by the degree `(m, d) ↦ d`. -/
abbrev sectionGrading (D : F.TDivisor ℤ) : ℕ → Submodule k (F.SectionRing k D) :=
  gradeBy k (F.sectionDeg D)

/-- The section ring `k[S_D]` is of finite type over its part of degree zero, because `S_D` is finitely generated. -/
instance (D : F.TDivisor ℤ) :
    Algebra.FiniteType (F.sectionGrading k D 0) (F.SectionRing k D) :=
  finiteType_gradeBy_zero _

/-- For a complete fan, the part of degree zero of the section ring `k[S_D]` is `k`. -/
def sectionGradingZeroEquiv (hF : F.IsComplete) (D : F.TDivisor ℤ) :
    k ≃+* F.sectionGrading k D 0 :=
  gradingZeroEquiv (F.eq_zero_of_sectionDeg_eq_zero hF D)

/-- The scheme `Proj k[S_D]`. -/
abbrev sectionProj (D : F.TDivisor ℤ) : Scheme.{u} :=
  Proj (F.sectionGrading k D)

/-- The structure morphism `Proj k[S_D] → Spec k`, for a complete fan. It is the morphism to the spectrum of the part of degree zero, which is `k`. -/
def sectionProjStr (hF : F.IsComplete) (D : F.TDivisor ℤ) :
    F.sectionProj k D ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (F.sectionGrading k D) ≫
    Spec.map (F.sectionGradingZeroEquiv k hF D).toCommRingCatIso.hom

/-- **`Proj k[S_D]` is proper over `k`.** Let `Σ` be a complete fan and `D` an integral torus-invariant divisor. Then the structure morphism `Proj k[S_D] → Spec k` is proper. The section ring is of finite type over its part of degree zero, which is `k`, and `Proj` of such a graded ring is proper over the part of degree zero (Hartshorne, Proposition II.4.9). -/
theorem isProper_sectionProjStr (hF : F.IsComplete) (D : F.TDivisor ℤ) :
    IsProper (F.sectionProjStr k hF D) := by
  unfold sectionProjStr
  infer_instance

end MinimalModel.Toric.Fan
