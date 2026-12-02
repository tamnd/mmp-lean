/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.Divisor

/-!
# Torus-invariant divisors on a simplicial fan are `ℚ`-Cartier

The second part of step C3 of milestone S6. On a simplicial fan every torus-invariant divisor
`D = Σ a_ρ D_ρ` is `ℚ`-Cartier (Cox, Little and Schenck, Proposition 4.2.7). For a cone `σ` the
primitive generators `u_ρ` of the rays of `σ` are linearly independent, so there is `m_σ ∈ M_ℚ`
with `⟨m_σ, u_ρ⟩ = -a_ρ` for each ray `ρ` of `σ`. This is the criterion `Fan.isQCartier_iff`.

## Main results

* `exists_sum_mul_eq_of_linearIndependent`: a linear form on `ℚⁿ` takes any prescribed values on a
  linearly independent family.
* `Fan.linearIndependent_generator`: the primitive generators of the rays of a simplicial cone of the
  fan are linearly independent.
* `Fan.isQCartier_of_isSimplicialFan`: on a simplicial fan every torus-invariant divisor is
  `ℚ`-Cartier.
-/

namespace MinimalModel.Toric

variable {n : ℕ}

/-- **A linear form with prescribed values on a linearly independent family.** If the vectors
`v i` of `ℚⁿ` are linearly independent, then for any values `c i` there is `m ∈ ℚⁿ` with
`Σ_j m_j (v i)_j = c i` for each `i`. -/
theorem exists_sum_mul_eq_of_linearIndependent {ι : Type*} {v : ι → Fin n → ℚ}
    (hv : LinearIndependent ℚ v) (c : ι → ℚ) : ∃ m : Fin n → ℚ, ∀ i, ∑ j, m j * v i j = c i := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (Finsupp.linearCombination ℚ c ∘ₗ hv.repr)
  refine ⟨fun j => g (Pi.single j 1), fun i => ?_⟩
  have h1 : g (v i) = c i := by
    have h := congrArg (fun f => f ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩) hg
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h
    rw [h, hv.repr_eq_single i _ rfl, Finsupp.linearCombination_single, one_smul]
  calc ∑ j, g (Pi.single j 1) * v i j = g (∑ j, v i j • Pi.single (M := fun _ => ℚ) j 1) := by
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = g (v i) := by rw [← pi_eq_sum_univ' (v i)]
    _ = c i := h1

namespace Fan

variable (F : Fan n)

/-- **The generators of the rays of a simplicial cone are linearly independent.** Let `σ` be a
simplicial cone of the fan, the cone of a linearly independent set `S`. A ray `ρ` of `σ` is a face
of `σ`, so it is the cone of a nonempty subset of `S`, and `u_ρ` is the primitive part of a point
`s_ρ` of `S`. Distinct rays give distinct points `s_ρ`, and `u_ρ` is a positive multiple of
`s_ρ`. -/
theorem linearIndependent_generator {σ : PointedCone ℝ (NR n)} (hσ : σ ∈ F.cones)
    (hs : IsSimplicial σ) :
    LinearIndependent ℝ fun ρ : {ρ : F.Ray // ρ.1 ≤ σ} => toNR (F.generator ρ.1) := by
  obtain ⟨S, rfl, hS⟩ := hs
  have key : ∀ ρ : {ρ : F.Ray // ρ.1 ≤ latticeCone S},
      ∃ s ∈ S, s ≠ 0 ∧ toNR s ∈ ρ.1.1 := by
    rintro ⟨ρ, hρ⟩
    obtain ⟨T, hTS, hT⟩ := exists_subset_of_isFaceOf_latticeCone (F.isFaceOf_of_le hσ ρ hρ)
    obtain ⟨t, ht⟩ : T.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact (F.isRay ρ).ne_bot (hT.trans latticeCone_empty)
    refine ⟨t, hTS ht, ?_, hT ▸ toNR_mem_latticeCone ht⟩
    rintro rfl
    exact hS.ne_zero ⟨0, hTS ht⟩ toNR_zero
  choose s hsS hs0 hsρ using key
  have hgen : ∀ ρ, F.generator ρ.1 = primitivePart (s ρ) := fun ρ => by
    refine (F.eq_generator ρ.1 (isPrimitive_primitivePart (hs0 ρ)) ?_).symm
    rw [← latticeCone_singleton_le, latticeCone_primitivePart (hs0 ρ), latticeCone_singleton_le]
    exact hsρ ρ
  have hinj : Function.Injective fun ρ => (⟨s ρ, hsS ρ⟩ : (S : Set (Fin n → ℤ))) := by
    intro ρ ρ' h
    have h' : s ρ = s ρ' := congrArg Subtype.val h
    have e : ρ.1.1 = ρ'.1.1 := by
      rw [← F.latticeCone_generator ρ.1, ← F.latticeCone_generator ρ'.1, hgen, hgen, h']
    exact Subtype.ext (Subtype.ext e)
  have hc : ∀ ρ, (content (s ρ) : ℝ) ≠ 0 := fun ρ => by
    exact_mod_cast (content_pos (hs0 ρ)).ne'
  convert (hS.comp _ hinj).units_smul fun ρ => Units.mk0 ((content (s ρ) : ℝ)⁻¹)
    (inv_ne_zero (hc ρ)) using 1
  funext ρ
  rw [Pi.smul_apply', Function.comp_apply, Units.smul_mk0, hgen]
  have e : toNR (s ρ) = (content (s ρ) : ℝ) • toNR (primitivePart (s ρ)) := by
    rw [← toNR_smul, content_smul_primitivePart]
  change _ = (content (s ρ) : ℝ)⁻¹ • toNR (s ρ)
  rw [e, smul_smul, inv_mul_cancel₀ (hc ρ), one_smul]

/-- **On a simplicial fan every torus-invariant divisor is `ℚ`-Cartier** (Cox, Little and Schenck,
Proposition 4.2.7). The generators of the rays of each cone are linearly independent over `ℚ`, so
there is `m_σ ∈ M_ℚ` with `⟨m_σ, u_ρ⟩ = -a_ρ` for each ray `ρ` of `σ`. -/
theorem isQCartier_of_isSimplicialFan (h : F.IsSimplicialFan) (D : F.TDivisor ℤ) :
    F.IsQCartier D := by
  refine isQCartier_iff.mpr fun σ hσ => ?_
  have hq : LinearIndependent ℚ
      fun ρ : {ρ : F.Ray // ρ.1 ≤ σ} => fun j => (F.generator ρ.1 j : ℚ) := by
    refine LinearIndependent.of_comp ((Algebra.linearMap ℚ ℝ).compLeft (Fin n)) ?_
    convert (F.linearIndependent_generator hσ (h σ hσ)).restrict_scalars' ℚ using 1
    funext ρ j
    simp
  obtain ⟨m, hm⟩ := exists_sum_mul_eq_of_linearIndependent hq fun ρ => -(D ρ.1 : ℚ)
  exact ⟨m, fun ρ hρ => hm ⟨ρ, hρ⟩⟩

end Fan

end MinimalModel.Toric
