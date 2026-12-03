/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.Ample
import MinimalModel.Toric.Program
import MinimalModel.Toric.Separation

/-!
# An integral ample divisor from a projective fan

Step B2 of milestone S6. A projective fan (`Fan.IsProjectiveFan`) has an ample torus-invariant divisor `D = Σ a_ρ D_ρ` with real coefficients: its support function `φ` is strictly convex at each maximal cone (`Fan.IsAmple`). This file shows that the fan then also has a torus-invariant divisor with integer coefficients that satisfies the integral strict convexity condition `Fan.IsStrictlyConvex` of step C4. By step C4 (`Fan.isRelAmple_toDivisor`), its Weil divisor is ample on `X_Σ`.

The proof is linear algebra. The unknowns are the coefficients `a_ρ` and the linear forms `m_σ` of the maximal cones `σ`. The conditions are the equations `a_ρ + ⟨m_σ, u_ρ⟩ = 0` for the rays `ρ` of `σ` and the strict inequalities `a_ρ + ⟨m_σ, u_ρ⟩ > 0` for the other rays. These conditions have integer coefficients, and the ample divisor gives a real solution. The set of real solutions is a nonempty open subset of a subspace defined over `ℚ`, so it contains a rational point, and a positive multiple of it is integral (`exists_int_of_real`, from step A2). This is the remark of Cox, Little and Schenck after Theorem 6.1.14 and Section 7.2 that a projective toric variety has an ample Cartier divisor with integer coefficients.

## Main results

* `exists_int_of_real_fintype`: the form of `exists_int_of_real` for a finite set of unknowns.
* `Fan.IsAmple.exists_isStrictlyConvex`: a fan with an ample real divisor has an integral divisor that satisfies the integral strict convexity condition.
* `Fan.IsProjectiveFan.exists_isRelAmple`: the toric variety of a projective fan has an integral torus-invariant divisor that is ample relative to `X_Σ → Spec k`.
-/

noncomputable section

universe u

namespace MinimalModel.Toric

variable {n : ℕ}

/-- **Rational points of a real solution set, for a finite set of unknowns.** Let `ι` be a finite
type, and let `c ∈ ℝ^ι` satisfy `Σ cᵢ zᵢ = 0` for `z` in a finite set `Z` of lattice points and
`Σ cᵢ pᵢ > 0` for `p` in a finite set `P` of lattice points. Then a lattice point `m` satisfies the
same equations and inequalities. This is `exists_int_of_real` after a numbering of `ι`. -/
theorem exists_int_of_real_fintype {ι : Type*} [Fintype ι] (c : ι → ℝ) (Z P : Finset (ι → ℤ))
    (hZ : ∀ z ∈ Z, ∑ i, c i * z i = 0) (hP : ∀ p ∈ P, 0 < ∑ i, c i * p i) :
    ∃ m : ι → ℤ, (∀ z ∈ Z, ∑ i, m i * z i = 0) ∧ ∀ p ∈ P, 0 < ∑ i, m i * p i := by
  classical
  let e := Fintype.equivFin ι
  obtain ⟨m, hmZ, hmP⟩ := exists_int_of_real (fun j => c (e.symm j))
    (Z.image fun z j => z (e.symm j)) (P.image fun p j => p (e.symm j))
    (fun z hz => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz
      exact (e.symm.sum_comp fun i => c i * (z i : ℝ)).trans (hZ z hz))
    (fun p hp => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp
      exact (hP p hp).trans_eq (e.symm.sum_comp fun i => c i * (p i : ℝ)).symm)
  refine ⟨fun i => m (e i), fun z hz => ?_, fun p hp => ?_⟩
  · have h := hmZ _ (Finset.mem_image_of_mem (fun z j => z (e.symm j)) hz)
    have h2 := e.sum_comp fun j => m j * z (e.symm j)
    simp only [Equiv.symm_apply_apply] at h2
    rw [h2]
    exact h
  · have h := hmP _ (Finset.mem_image_of_mem (fun p j => p (e.symm j)) hp)
    have h2 := e.sum_comp fun j => m j * p (e.symm j)
    simp only [Equiv.symm_apply_apply] at h2
    rw [h2]
    exact h

namespace Fan

variable (F : Fan n)

/-- The maximal cones of the fan, as a type. -/
abbrev MaximalCone := {σ : PointedCone ℝ (NR n) // F.IsMaximalCone σ}

instance : Finite F.MaximalCone := by
  have hmax : {σ | F.IsMaximalCone σ}.Finite := F.finite.subset fun _ hσ => Maximal.prop hσ
  exact hmax.to_subtype

noncomputable instance : Fintype F.MaximalCone := Fintype.ofFinite _

/-- **The integer vector of a convexity condition.** The unknowns are the coefficients `a_ρ` of a
divisor and the coordinates of the linear forms `m_σ` of the maximal cones. For a maximal cone `σ`
and a ray `ρ`, this vector gives the linear expression `a_ρ + ⟨m_σ, u_ρ⟩` in the unknowns. -/
def convexityVec [DecidableEq F.Ray] [DecidableEq F.MaximalCone] (σ : F.MaximalCone)
    (ρ : F.Ray) : F.Ray ⊕ (F.MaximalCone × Fin n) → ℤ :=
  Sum.elim (fun ρ' => if ρ' = ρ then 1 else 0) fun p => if p.1 = σ then F.generator ρ p.2 else 0

/-- The value of the linear expression `a_ρ + ⟨m_σ, u_ρ⟩` at a vector `x` of unknowns. -/
theorem sum_mul_convexityVec [DecidableEq F.Ray] [DecidableEq F.MaximalCone] {R : Type*}
    [CommRing R] (x : F.Ray ⊕ (F.MaximalCone × Fin n) → R) (σ : F.MaximalCone) (ρ : F.Ray) :
    ∑ j, x j * (F.convexityVec σ ρ j : R) =
      x (Sum.inl ρ) + ∑ i, x (Sum.inr (σ, i)) * (F.generator ρ i : R) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [convexityVec, Sum.elim_inl, Sum.elim_inr, Int.cast_ite, Int.cast_one, Int.cast_zero,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The value of the linear expression `a_ρ + ⟨m_σ, u_ρ⟩` at an integral vector of unknowns. -/
theorem sum_mul_convexityVec_int [DecidableEq F.Ray] [DecidableEq F.MaximalCone]
    (x : F.Ray ⊕ (F.MaximalCone × Fin n) → ℤ) (σ : F.MaximalCone) (ρ : F.Ray) :
    ∑ j, x j * F.convexityVec σ ρ j = x (Sum.inl ρ) + ∑ i, x (Sum.inr (σ, i)) * F.generator ρ i := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [convexityVec, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

variable {F}

/-- **A fan with an ample real divisor has an integral strictly convex divisor** (Cox, Little and
Schenck, Section 6.1 and Section 7.2). Let `D` be a torus-invariant divisor with real coefficients
whose support function is strictly convex at each maximal cone. Then there is a torus-invariant
divisor `E = Σ e_ρ D_ρ` with integer coefficients and, for each maximal cone `σ`, a point
`m_σ ∈ M` with `⟨m_σ, u_ρ⟩ = -e_ρ` for the rays of `σ` and `⟨m_σ, u_ρ⟩ > -e_ρ` for the other rays.
The real data of `D` solve this system of equations and strict inequalities, and the system has
integer coefficients, so it also has an integral solution (`exists_int_of_real_fintype`). -/
theorem IsAmple.exists_isStrictlyConvex {D : F.TDivisor ℝ} (hD : F.IsAmple D) :
    ∃ E : F.TDivisor ℤ, F.IsStrictlyConvex E := by
  classical
  obtain ⟨φ, ⟨-, hφ⟩, hstrict⟩ := hD
  -- the linear forms `m_σ` of the support function on the maximal cones
  have hm : ∀ σ : F.MaximalCone, ∃ m : NR n →ₗ[ℝ] ℝ,
      (∀ x ∈ σ.1, φ x = m x) ∧ ∀ x : NR n, x ∉ σ.1 → φ x < m x := fun σ => by
    obtain ⟨m, h1, h2⟩ := hstrict ⊤ (Set.mem_singleton _) σ.1 σ.2 le_top
    exact ⟨m, h1, fun x hx => h2 x Submodule.mem_top hx⟩
  choose m hm₁ hm₂ using hm
  -- the generator of a ray is in a cone exactly when the ray is
  have hkey : ∀ (σ : F.MaximalCone) (ρ : F.Ray), toNR (F.generator ρ) ∈ σ.1 ↔ ρ.1 ≤ σ.1 :=
    fun σ ρ => ⟨fun h => by
      rw [← F.latticeCone_generator ρ]
      exact latticeCone_singleton_le.mpr h, fun h => h (F.toNR_generator_mem ρ)⟩
  -- the real solution: the coefficients `a_ρ` and the coordinates of the `m_σ`
  obtain ⟨c, hc⟩ : ∃ c : F.Ray ⊕ (F.MaximalCone × Fin n) → ℝ, ∀ σ ρ,
      ∑ j, c j * (F.convexityVec σ ρ j : ℝ) = D ρ + m σ (toNR (F.generator ρ)) := by
    refine ⟨Sum.elim (fun ρ => D ρ) fun p => m p.1 fun j => if p.2 = j then 1 else 0,
      fun σ ρ => ?_⟩
    rw [sum_mul_convexityVec, LinearMap.pi_apply_eq_sum_univ (m σ) (toNR (F.generator ρ))]
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [toNR_apply, smul_eq_mul]
    exact mul_comm _ _
  -- an integral solution
  obtain ⟨e, heZ, heP⟩ := exists_int_of_real_fintype c
    ((Finset.univ.filter fun q : F.MaximalCone × F.Ray => q.2.1 ≤ q.1.1).image
      fun q => F.convexityVec q.1 q.2)
    ((Finset.univ.filter fun q : F.MaximalCone × F.Ray => ¬q.2.1 ≤ q.1.1).image
      fun q => F.convexityVec q.1 q.2)
    (fun z hz => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
      have hle : q.2.1 ≤ q.1.1 := (Finset.mem_filter.mp hq).2
      have h := hm₁ q.1 _ ((hkey q.1 q.2).mpr hle)
      rw [hφ] at h
      show ∑ j, c j * (F.convexityVec q.1 q.2 j : ℝ) = 0
      rw [hc, ← h]
      ring)
    (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hle : ¬q.2.1 ≤ q.1.1 := (Finset.mem_filter.mp hq).2
      have h := hm₂ q.1 _ (mt (hkey q.1 q.2).mp hle)
      rw [hφ] at h
      show 0 < ∑ j, c j * (F.convexityVec q.1 q.2 j : ℝ)
      rw [hc]
      linarith)
  -- the integral divisor `E` and the integral linear forms
  have hsum : ∀ (σ : F.MaximalCone) (ρ : F.Ray), ∑ j, e j * F.convexityVec σ ρ j =
      e (Sum.inl ρ) + ∑ i, e (Sum.inr (σ, i)) * F.generator ρ i :=
    fun σ ρ => F.sum_mul_convexityVec_int e σ ρ
  refine ⟨Finsupp.equivFunOnFinite.symm fun ρ => e (Sum.inl ρ), fun σ hσ =>
    ⟨fun i => e (Sum.inr (⟨σ, hσ⟩, i)), fun ρ hρ => ?_, fun ρ hρ => ?_⟩⟩
  · have h := heZ (F.convexityVec ⟨σ, hσ⟩ ρ)
      (Finset.mem_image.mpr ⟨(⟨σ, hσ⟩, ρ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩, rfl⟩)
    rw [hsum] at h
    show ∑ i, e (Sum.inr (⟨σ, hσ⟩, i)) * F.generator ρ i = -e (Sum.inl ρ)
    linarith
  · have h := heP (F.convexityVec ⟨σ, hσ⟩ ρ)
      (Finset.mem_image.mpr ⟨(⟨σ, hσ⟩, ρ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩, rfl⟩)
    rw [hsum] at h
    show -e (Sum.inl ρ) < ∑ i, e (Sum.inr (⟨σ, hσ⟩, i)) * F.generator ρ i
    linarith

/-- **A projective fan has an integral strictly convex divisor.** A projective fan has an ample
divisor with real coefficients (`Fan.IsProjectiveFan`), so it has a torus-invariant divisor with
integer coefficients that satisfies the integral strict convexity condition. -/
theorem IsProjectiveFan.exists_isStrictlyConvex (h : F.IsProjectiveFan) :
    ∃ E : F.TDivisor ℤ, F.IsStrictlyConvex E := by
  obtain ⟨-, D, -, hD⟩ := h
  exact hD.exists_isStrictlyConvex

/-- **The toric variety of a projective fan has an integral ample divisor** (Cox, Little and
Schenck, Theorem 6.1.14 and Section 7.2). Let `k` be a field and `Σ` a projective fan with a cone.
Then there is a torus-invariant divisor `E` with integer coefficients that satisfies the integral
strict convexity condition, and the Weil divisor of `E` on `X_Σ` is ample relative to the structure
morphism `X_Σ → Spec k` (step C4, `Fan.isRelAmple_toDivisor`). -/
theorem IsProjectiveFan.exists_isRelAmple (k : Type u) [Field k] (hF : F.cones.Nonempty)
    (h : F.IsProjectiveFan) :
    ∃ E : F.TDivisor ℤ, F.IsStrictlyConvex E ∧
      IsRelAmple (F.toDivisor k hF E) (F.toNormalVariety k hF).str := by
  obtain ⟨E, hE⟩ := h.exists_isStrictlyConvex
  exact ⟨E, hE, F.isRelAmple_toDivisor k hF hE⟩

end Fan

end MinimalModel.Toric
