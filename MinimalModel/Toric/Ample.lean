/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.CartierDivisor
import MinimalModel.Toric.ClassGroup
import MinimalModel.Toric.RayPrime

/-!
# A strictly convex Cartier divisor is ample

Step C4a of milestone S6. Let `D = Σ a_ρ D_ρ` be a torus-invariant divisor with integer
coefficients. For each maximal cone `σ` of the fan, let `m_σ ∈ M` satisfy `⟨m_σ, u_ρ⟩ = -a_ρ` for
the rays `ρ` of `σ` and `⟨m_σ, u_ρ⟩ > -a_ρ` for the other rays. This is the integral form of the
statement that the support function of `D` is strictly convex (Cox, Little and Schenck, Section
6.1). Then the Weil divisor `Σ a_ρ D_ρ` of `X_Σ` is ample relative to the structure morphism
`X_Σ → Spec k`, in the sense of `Statements/Basic.lean`.

The proof uses the section `χ^{m_σ}` of `D`. Its divisor of zeros is
`E = D + div χ^{m_σ} = Σ (a_ρ + ⟨m_σ, u_ρ⟩) D_ρ`. The coefficient of `E` is zero at the rays of `σ`
and positive at the other rays. So `E` vanishes nowhere exactly on the affine chart `U_σ`. For the
inclusion of this locus in `U_σ`, let `y` be a point of the chart `U_τ` outside `U_σ`. The
separation lemma gives `m ∈ S_τ` with `U_{σ ∩ τ} = D(χ^m)` in `U_τ`. A minimal prime over `χ^m`
below `y` has height one, so it is the prime `I_ρ` of a ray `ρ` of `τ` that is not a ray of `σ`.
So `D_ρ` contains `y`.

## Main results

* `Fan.IsStrictlyConvex`: the integral strict convexity condition on a torus-invariant divisor.
* `Fan.exists_ray_specializes_of_notMem`: a point outside the chart `U_σ` lies on `D_ρ` for a ray
  `ρ` that is not a ray of `σ`.
* `Fan.nonvanishing_toDivisor_eq`: an effective torus-invariant divisor whose support is the union
  of the `D_ρ` for the rays `ρ` outside `σ` vanishes nowhere exactly on `U_σ`.
* `Fan.isRelAmple_toDivisor`: a strictly convex torus-invariant divisor is ample relative to
  `X_Σ → Spec k`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AddMonoidAlgebra

namespace MinimalModel.Toric.Fan

variable {n : ℕ} (k : Type u) [Field k] (F : Fan n)

/-- **The integral strict convexity condition.** For each maximal cone `σ` of the fan there is
`m_σ ∈ M` with `⟨m_σ, u_ρ⟩ = -a_ρ` for the rays `ρ` of `σ` and `⟨m_σ, u_ρ⟩ > -a_ρ` for the other
rays. The linear forms `m_σ` give a support function of `D`, and the condition says that this
support function is strictly convex at each maximal cone (Cox, Little and Schenck, Section 6.1). -/
def IsStrictlyConvex (D : F.TDivisor ℤ) : Prop :=
  ∀ σ, F.IsMaximalCone σ → ∃ m : Fin n → ℤ,
    (∀ ρ : F.Ray, ρ.1 ≤ σ → m ⬝ᵥ F.generator ρ = -D ρ) ∧
      ∀ ρ : F.Ray, ¬ρ.1 ≤ σ → -D ρ < m ⬝ᵥ F.generator ρ

variable {F} in
/-- A strictly convex torus-invariant divisor is Cartier on the fan. Each cone lies in a maximal
cone `σ`, and `m_σ` gives the linear form on the cone. -/
theorem IsStrictlyConvex.isCartier {D : F.TDivisor ℤ} (h : F.IsStrictlyConvex D) :
    F.IsCartier D := by
  intro τ hτ
  obtain ⟨σ, hle, hmax⟩ := F.finite.exists_le_maximal hτ
  obtain ⟨m, hm, -⟩ := h σ hmax
  exact ⟨m, fun ρ hρ => hm ρ (hρ.trans hle)⟩

/-- **A point outside a chart lies on a divisor `D_ρ` of a ray outside the cone.** Let `σ` be a
cone of the fan and `y` a point of `X_Σ` outside the chart `U_σ`. Then there is a ray `ρ` of the fan
that is not a ray of `σ`, such that `y` lies in the closure of the generic point of `D_ρ`. -/
theorem exists_ray_specializes_of_notMem (σ : F.Cone) (y : F.toricVariety k)
    (hy : y ∉ Set.range (F.toricChart k σ)) :
    ∃ ρ : F.Ray, ¬ρ.1 ≤ σ.1 ∧ F.rayPoint k ρ ⤳ y := by
  obtain ⟨τ, z, rfl⟩ := F.exists_toricChart_eq k y
  obtain ⟨m, hmτ, -, hc, -⟩ := F.exists_separating τ.2 σ.2
  have hle : τ.1 ⊓ σ.1 ≤ τ.1 := inf_le_left
  set f := single (⟨m, hmτ⟩ : dualMonoid τ.1) (1 : k) with hf
  have hz : f ∈ z.asIdeal := by
    by_contra hnot
    have hmem : z ∈ Set.range (affineToricMap k hle) := by
      rw [opensRange_affineToricMap k (F.rational τ.1 τ.2) hmτ hc hle]
      exact hnot
    obtain ⟨w, rfl⟩ := hmem
    apply hy
    refine ⟨affineToricMap k (inf_le_right : τ.1 ⊓ σ.1 ≤ σ.1) w, ?_⟩
    have e₁ : F.toricChart k σ (affineToricMap k (inf_le_right : τ.1 ⊓ σ.1 ≤ σ.1) w) =
        F.toricChart k (Cone.inf τ σ) w := by
      rw [← F.affineToricMap_toricChart k (τ := Cone.inf τ σ) (σ := σ) inf_le_right,
        Scheme.Hom.comp_apply]
    have e₂ : F.toricChart k τ (affineToricMap k hle w) = F.toricChart k (Cone.inf τ σ) w := by
      rw [← F.affineToricMap_toricChart k (τ := Cone.inf τ σ) (σ := τ) inf_le_left,
        Scheme.Hom.comp_apply]
    exact e₁.trans e₂.symm
  have := (F.rational τ.1 τ.2).finiteType_dualMonoid k
  have : IsNoetherianRing (AddMonoidAlgebra k (dualMonoid τ.1)) :=
    Algebra.FiniteType.isNoetherianRing k _
  have := PrimeSpectrum.isPrime (R := AddMonoidAlgebra k (dualMonoid τ.1)) z
  obtain ⟨q, hq, hqz⟩ := Ideal.exists_minimalPrimes_le
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz) : Ideal.span {f} ≤ z.asIdeal)
  have : q.IsPrime := hq.1.1
  have hfq : f ∈ q := hq.1.2 (Ideal.subset_span (Set.mem_singleton f))
  have : (Ideal.span {f}).IsPrincipal := ⟨⟨f, rfl⟩⟩
  have hq1 : q.height = 1 := by
    refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hq) ?_
    rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    intro hbot
    rw [hbot, Ideal.mem_bot, hf, single_eq_zero] at hfq
    exact one_ne_zero hfq
  obtain ⟨ρ, hρτ, rfl⟩ := F.exists_ray_eq_orbitIdeal k τ.2 q hq1 hfq
  refine ⟨ρ, fun hρσ => ?_, ?_⟩
  · rw [hf, single_mem_orbitIdeal_iff] at hfq
    rcases hfq with h1 | hperp
    · exact one_ne_zero h1
    refine hperp fun v hv => ?_
    rw [← pairing_eq_dotProduct]
    exact ((hc v).mp ⟨hρτ hv, hρσ hv⟩).2
  · have hsp : (orbitPoint k hρτ : affineToric k τ.1) ⤳ z :=
      (PrimeSpectrum.le_iff_specializes (R := AddMonoidAlgebra k (dualMonoid τ.1))
        (orbitPoint k hρτ) z).mp hqz
    rw [← F.toricChart_orbitPoint_ray k ρ hρτ]
    exact hsp.map (F.toricChart k τ).continuous

variable (hF : F.cones.Nonempty)

/-- **The locus where a torus-invariant divisor vanishes nowhere.** Let `σ` be a cone of the fan
and `E = Σ e_ρ D_ρ` with `e_ρ = 0` for the rays of `σ` and `e_ρ ≠ 0` for the other rays. Then `E`
vanishes nowhere exactly on the chart `U_σ`. -/
theorem nonvanishing_toDivisor_eq {E : F.TDivisor ℤ} (σ : F.Cone)
    (h0 : ∀ ρ : F.Ray, ρ.1 ≤ σ.1 → E ρ = 0) (hne : ∀ ρ : F.Ray, ¬ρ.1 ≤ σ.1 → E ρ ≠ 0) :
    nonvanishing (F.toDivisor k hF E) Set.univ = Set.range (F.toricChart k σ) := by
  ext y
  constructor
  · rintro ⟨-, hy⟩
    by_contra hy'
    obtain ⟨ρ, hρ, hsp⟩ := F.exists_ray_specializes_of_notMem k σ y hy'
    apply hne ρ hρ
    have h := hy (F.rayDivisor k hF ρ) (by rw [rayDivisor_coe]; exact hsp)
    rwa [toDivisor_rayDivisor] at h
  · rintro ⟨z, rfl⟩
    refine ⟨Set.mem_univ _, fun P hP => ?_⟩
    rcases F.exists_torusPoint_or_eq_rayDivisor k hF P with ⟨w, hw⟩ | ⟨ρ, rfl⟩
    · exact F.toDivisor_of_forall_ne k hF _ P fun ρ hρ =>
        F.torusPoint_ne_rayDivisor k hF ρ w (hw.trans (congrArg Subtype.val hρ))
    · rw [toDivisor_rayDivisor]
      refine h0 ρ ((F.rayPoint_mem_range_toricChart_iff k ρ σ).mp ?_)
      rw [rayDivisor_coe] at hP
      exact hP.mem_open (F.toricChart k σ).isOpenEmbedding.isOpen_range ⟨z, rfl⟩

/-- **A strictly convex torus-invariant divisor is ample** (Cox, Little and Schenck, Section 6.1).
Let `D = Σ a_ρ D_ρ` satisfy the integral strict convexity condition. Then the Weil divisor
`Σ a_ρ D_ρ` of `X_Σ` is ample relative to the structure morphism `X_Σ → Spec k`. A point `x` of
`X_Σ` lies in a chart `U_σ` of a maximal cone `σ`. The divisor `E = D + div χ^{m_σ}` is effective,
and it vanishes nowhere exactly on the affine chart `U_σ`. -/
theorem isRelAmple_toDivisor {D : F.TDivisor ℤ} (h : F.IsStrictlyConvex D) :
    IsRelAmple (F.toDivisor k hF D) (F.toNormalVariety k hF).str := by
  have hC := F.isCartier_toDivisor k hF h.isCartier
  refine ⟨hC, fun V _ => ⟨hC, fun x hx => ?_⟩⟩
  have hW : (((F.toNormalVariety k hF).str ⁻¹ᵁ V : (F.toNormalVariety k hF).toScheme.Opens) :
      Set (F.toNormalVariety k hF).toScheme) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    have e : (F.toNormalVariety k hF).str y = (F.toNormalVariety k hF).str x :=
      Subsingleton.elim _ _
    rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, e]
    exact hx
  obtain ⟨τ, z, rfl⟩ := F.exists_toricChart_eq k x
  obtain ⟨σ, hτσ, hmax⟩ := F.finite.exists_le_maximal τ.2
  obtain ⟨m, hm, hm'⟩ := h σ hmax
  let σc : F.Cone := ⟨σ, hmax.1⟩
  have hE0 : ∀ ρ : F.Ray, ρ.1 ≤ σc.1 → (D + F.charDivisor m) ρ = 0 := fun ρ hρ => by
    rw [Finsupp.add_apply, charDivisor_apply, hm ρ hρ, add_neg_cancel]
  have hEpos : ∀ ρ : F.Ray, ¬ρ.1 ≤ σc.1 → 0 < (D + F.charDivisor m) ρ := fun ρ hρ => by
    rw [Finsupp.add_apply, charDivisor_apply]
    linarith [hm' ρ hρ]
  have hnv := F.nonvanishing_toDivisor_eq k hF σc hE0 fun ρ hρ => (hEpos ρ hρ).ne'
  refine ⟨1, one_pos, F.character k hF m, F.toDivisor k hF (D + F.charDivisor m), ?_, ?_, ?_, ?_⟩
  · have hd := F.isDivOn_character k hF m
    have e : F.toDivisor k hF (D + F.charDivisor m) - ((1 : ℕ) : ℤ) • F.toDivisor k hF D =
        F.toDivisor k hF (F.charDivisor m) := by
      rw [Nat.cast_one, one_smul, toDivisor_add, add_sub_cancel_left]
    rw [e]
    exact ⟨hd.1, fun P _ => hd.2 P (Set.mem_univ _)⟩
  · intro P _
    rcases F.exists_torusPoint_or_eq_rayDivisor k hF P with ⟨w, hw⟩ | ⟨ρ, rfl⟩
    · rw [F.toDivisor_of_forall_ne k hF _ P fun ρ hρ =>
        F.torusPoint_ne_rayDivisor k hF ρ w (hw.trans (congrArg Subtype.val hρ))]
    · rw [toDivisor_rayDivisor]
      by_cases hρ : ρ.1 ≤ σc.1
      · rw [hE0 ρ hρ]
      · exact (hEpos ρ hρ).le
  · rw [hW, hnv]
    refine ⟨affineToricMap k hτσ z, ?_⟩
    rw [← Scheme.Hom.comp_apply, F.affineToricMap_toricChart k (τ := τ) (σ := σc) hτσ]
  · have : IsAffine (affineToric k σc.1) :=
      inferInstanceAs (IsAffine (Spec (CommRingCat.of (AddMonoidAlgebra k (dualMonoid σ)))))
    refine ⟨(F.toricChart k σc).opensRange, @isAffineOpen_opensRange _ _ this
      (F.toricChart k σc) (F.isOpenImmersion_toricChart k σc), ?_⟩
    rw [hW, hnv]
    rfl

end MinimalModel.Toric.Fan
