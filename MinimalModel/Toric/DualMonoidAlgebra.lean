/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.DualMonoid
import MinimalModel.Toric.ConeClosed
import MinimalModel.ForMathlib.MonoidAlgebraLaurent

/-!
# The algebra of the dual monoid of a cone

Step A3 of the toric variety of a fan: the ring `k[S_σ]` of the affine toric variety `U_σ`, the monoid algebra of the dual monoid `S_σ = σ^∨ ∩ M` of a cone `σ` (Cox, Little and Schenck, Section 1.2). It maps to the ring `k[M]` of Laurent polynomials, by the inclusion of `S_σ` in `M = ℤⁿ`.

## Main results

* `IsStronglyConvex.exists_dotProduct_pos`: a strongly convex cone of lattice points has an integral form that is positive on its nonzero generators.
* `IsRationalPolyhedral.exists_add_nsmul_mem_dualMonoid`, `IsRationalPolyhedral.closure_dualMonoid`: for a strongly convex rational polyhedral cone, each `m` of `M` becomes an element of `S_σ` after adding a multiple of one element `m₀` of `S_σ`. So `S_σ` generates `M` as a group (Cox, Little and Schenck, Proposition 1.2.12).
* `isDomain_dualMonoid`: the ring `k[S_σ]` is a domain.
* `IsRationalPolyhedral.isLocalization_away`, `IsRationalPolyhedral.isFractionRing`: for a strongly convex rational polyhedral cone, `k[M]` is the localization of `k[S_σ]` at a monomial, and the fraction field of `k[M]` is the fraction field of `k[S_σ]`.
* `IsRationalPolyhedral.isIntegrallyClosed`: the ring `k[S_σ]` of a rational polyhedral cone is integrally closed (Cox, Little and Schenck, Theorem 1.3.5). The map `m ↦ ((⟨m, u⟩)_u, m)` embeds `S_σ` into `ℕ^S × ℤⁿ`, with image the pairs `(b, m)` with `b u = ⟨m, u⟩` for the generators `u` in `S`.
-/

noncomputable section

namespace MinimalModel.Toric

open scoped Matrix
open AddMonoidAlgebra

variable {n : ℕ}

/-! ## An integral form positive on a strongly convex cone -/

/-- A strongly convex cone of lattice points has an integral form `m₀` with `⟨m₀, u⟩ > 0` for each nonzero generator `u`. -/
theorem IsStronglyConvex.exists_dotProduct_pos {S : Finset (Fin n → ℤ)}
    (h : IsStronglyConvex (latticeCone S)) : ∃ m₀ : Fin n → ℤ, ∀ u ∈ S, u ≠ 0 → 0 < m₀ ⬝ᵥ u := by
  have hf : ∀ u ∈ S, u ≠ 0 → ∃ f : NR n →ₗ[ℝ] ℝ, (∀ v ∈ S, 0 ≤ f (toNR v)) ∧ 0 < f (toNR u) := by
    intro u hu hu0
    have hfin : (toNR '' (S : Set (Fin n → ℤ))).Finite := S.finite_toSet.image _
    have hx : -toNR u ∉ PointedCone.hull ℝ (toNR '' (S : Set (Fin n → ℤ))) := by
      rw [← latticeCone_eq_hull]
      exact fun hmem => toNR_ne_zero hu0 (h _ (toNR_mem_latticeCone hu) hmem)
    obtain ⟨f, hf, hfx⟩ := exists_linearMap_of_notMem_hull hfin hx
    refine ⟨f, fun v hv => hf _ (Set.mem_image_of_mem _ (Finset.mem_coe.2 hv)), ?_⟩
    rw [map_neg] at hfx
    linarith
  choose! f hf0 hfpos using hf
  let F : NR n →ₗ[ℝ] ℝ := ∑ u ∈ S.filter (· ≠ 0), f u
  have hF : ∀ u ∈ S.filter (· ≠ 0), 0 < F (toNR u) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    simp only [F, LinearMap.coeFn_sum, Finset.sum_apply]
    exact Finset.sum_pos' (fun v hv => hf0 v (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv).2
      u hu.1) ⟨u, Finset.mem_filter.2 hu, hfpos u hu.1 hu.2⟩
  let c : Fin n → ℝ := fun i => F (fun j => if i = j then 1 else 0)
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ u ∈ S.filter (· ≠ 0), ∑ i, |(u i : ℝ)| < N * F (toNR u) := by
    rw [Filter.eventually_all_finset]
    intro u hu
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const (hF u hu)).eventually_gt_atTop _
  obtain ⟨N, hN⟩ := hev.exists
  refine ⟨fun i => ⌊(N : ℝ) * c i⌋, fun u hu hu0 => ?_⟩
  have hu' := hN u (Finset.mem_filter.2 ⟨hu, hu0⟩)
  have hFu : F (toNR u) = ∑ i, (u i : ℝ) * c i := by
    rw [LinearMap.pi_apply_eq_sum_univ F (toNR u)]
    simp [c]
  have hterm : ∀ i ∈ Finset.univ,
      ((N : ℝ) * c i - ⌊(N : ℝ) * c i⌋) * u i ≤ |(u i : ℝ)| := by
    intro i _
    have h0 : 0 ≤ (N : ℝ) * c i - ⌊(N : ℝ) * c i⌋ := sub_nonneg.2 (Int.floor_le _)
    have h1 : (N : ℝ) * c i - ⌊(N : ℝ) * c i⌋ ≤ 1 := by linarith [Int.lt_floor_add_one ((N : ℝ) * c i)]
    calc _ ≤ ((N : ℝ) * c i - ⌊(N : ℝ) * c i⌋) * |(u i : ℝ)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) h0
      _ ≤ 1 * |(u i : ℝ)| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = _ := one_mul _
  have hsum := Finset.sum_le_sum hterm
  simp only [sub_mul, Finset.sum_sub_distrib] at hsum
  rw [hFu, Finset.mul_sum] at hu'
  have he : ∑ i, (N : ℝ) * c i * u i = ∑ i, (N : ℝ) * ((u i : ℝ) * c i) :=
    Finset.sum_congr rfl fun i _ => by ring
  have hpos : (0 : ℝ) < (((fun i => ⌊(N : ℝ) * c i⌋) ⬝ᵥ u : ℤ) : ℝ) := by
    simp only [dotProduct, Int.cast_sum, Int.cast_mul]
    linarith
  exact_mod_cast hpos

/-- For a strongly convex rational polyhedral cone `σ`, there is an element `m₀` of `S_σ` such that each `m` of `M` becomes an element of `S_σ` after adding a multiple of `m₀`. -/
theorem IsRationalPolyhedral.exists_add_nsmul_mem_dualMonoid {σ : PointedCone ℝ (NR n)}
    (hσ : IsRationalPolyhedral σ) (h : IsStronglyConvex σ) :
    ∃ m₀ ∈ dualMonoid σ, ∀ m : Fin n → ℤ, ∃ j : ℕ, m + j • m₀ ∈ dualMonoid σ := by
  obtain ⟨S, rfl⟩ := hσ
  obtain ⟨m₀, hm₀⟩ := h.exists_dotProduct_pos
  refine ⟨m₀, mem_dualMonoid_latticeCone.2 fun u hu => ?_, fun m =>
    ⟨∑ u ∈ S, (m ⬝ᵥ u).natAbs, mem_dualMonoid_latticeCone.2 fun u hu => ?_⟩⟩
  · by_cases hu0 : u = 0
    · simp [hu0]
    · exact (hm₀ u hu hu0).le
  · rw [add_dotProduct, smul_dotProduct, nsmul_eq_mul]
    by_cases hu0 : u = 0
    · simp [hu0]
    · have h1 : 1 ≤ m₀ ⬝ᵥ u := hm₀ u hu hu0
      have h2 : ((m ⬝ᵥ u).natAbs : ℤ) ≤ ((∑ v ∈ S, (m ⬝ᵥ v).natAbs : ℕ) : ℤ) := by
        exact_mod_cast Finset.single_le_sum (f := fun v => (m ⬝ᵥ v).natAbs)
          (fun _ _ => Nat.zero_le _) hu
      have h3 : -(m ⬝ᵥ u) ≤ ((m ⬝ᵥ u).natAbs : ℤ) := by
        rw [Int.natCast_natAbs]
        exact neg_le_abs _
      have h4 := mul_le_mul_of_nonneg_left h1
        (Nat.cast_nonneg (α := ℤ) (∑ v ∈ S, (m ⬝ᵥ v).natAbs))
      linarith

/-- The dual monoid of a strongly convex rational polyhedral cone generates `M` as a group (Cox, Little and Schenck, Proposition 1.2.12). -/
theorem IsRationalPolyhedral.closure_dualMonoid {σ : PointedCone ℝ (NR n)}
    (hσ : IsRationalPolyhedral σ) (h : IsStronglyConvex σ) :
    AddSubgroup.closure (dualMonoid σ : Set (Fin n → ℤ)) = ⊤ := by
  obtain ⟨m₀, hm₀, hm⟩ := hσ.exists_add_nsmul_mem_dualMonoid h
  refine eq_top_iff.2 fun m _ => ?_
  obtain ⟨j, hj⟩ := hm m
  rw [← add_sub_cancel_right m (j • m₀)]
  exact sub_mem (AddSubgroup.subset_closure hj) (nsmul_mem (AddSubgroup.subset_closure hm₀) j)

/-! ## The ring `k[S_σ]` -/

variable (k : Type*)

/-- The ring `k[M]` is a `k[S_σ]`-algebra, by the inclusion of `S_σ` in `M`. -/
instance [CommSemiring k] (σ : PointedCone ℝ (NR n)) :
    Algebra (AddMonoidAlgebra k (dualMonoid σ)) (AddMonoidAlgebra k (Fin n → ℤ)) :=
  (mapDomainRingHom k (dualMonoid σ).subtype).toAlgebra

section CommSemiring

variable [CommSemiring k] (σ : PointedCone ℝ (NR n))

theorem algebraMap_dualMonoid :
    algebraMap (AddMonoidAlgebra k (dualMonoid σ)) (AddMonoidAlgebra k (Fin n → ℤ)) =
      mapDomainRingHom k (dualMonoid σ).subtype :=
  rfl

@[simp]
theorem algebraMap_dualMonoid_single (m : dualMonoid σ) (a : k) :
    algebraMap (AddMonoidAlgebra k (dualMonoid σ)) (AddMonoidAlgebra k (Fin n → ℤ)) (single m a) =
      single (m : Fin n → ℤ) a := by
  simp [algebraMap_dualMonoid, mapDomain_single]

theorem algebraMap_dualMonoid_injective :
    Function.Injective
      (algebraMap (AddMonoidAlgebra k (dualMonoid σ)) (AddMonoidAlgebra k (Fin n → ℤ))) :=
  mapDomain_injective Subtype.val_injective

/-- For a strongly convex rational polyhedral cone `σ`, the ring `k[M]` is the localization of `k[S_σ]` at a monomial `χ^m₀`. -/
theorem IsRationalPolyhedral.isLocalization_away {σ : PointedCone ℝ (NR n)}
    (hσ : IsRationalPolyhedral σ) (h : IsStronglyConvex σ) :
    ∃ m₀ : dualMonoid σ, IsLocalization.Away (single m₀ (1 : k)) (AddMonoidAlgebra k (Fin n → ℤ)) := by
  obtain ⟨m₀, hm₀, hm⟩ := hσ.exists_add_nsmul_mem_dualMonoid h
  refine ⟨⟨m₀, hm₀⟩, isLocalization_away_of_mapDomain (dualMonoid σ).subtype
    Subtype.val_injective rfl _ (AddGroup.isAddUnit _) fun g => ?_⟩
  obtain ⟨j, hj⟩ := hm g
  exact ⟨j, ⟨_, hj⟩, rfl⟩

end CommSemiring

/-- The ring `k[S_σ]` is a domain. -/
instance isDomain_dualMonoid [CommRing k] [IsDomain k] (σ : PointedCone ℝ (NR n)) :
    IsDomain (AddMonoidAlgebra k (dualMonoid σ)) :=
  Function.Injective.isDomain _ (algebraMap_dualMonoid_injective k σ)

/-- For a strongly convex rational polyhedral cone `σ`, the fraction field of `k[M]` is a fraction field of `k[S_σ]`. -/
theorem IsRationalPolyhedral.isFractionRing [CommRing k] [IsDomain k] {σ : PointedCone ℝ (NR n)}
    (hσ : IsRationalPolyhedral σ) (h : IsStronglyConvex σ) :
    IsFractionRing (AddMonoidAlgebra k (dualMonoid σ))
      (FractionRing (AddMonoidAlgebra k (Fin n → ℤ))) := by
  obtain ⟨m₀, hloc⟩ := hσ.isLocalization_away k h
  have h0 : single m₀ (1 : k) ≠ 0 := single_ne_zero.mpr one_ne_zero
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  exact IsFractionRing.of_isLocalization_of_le (R := AddMonoidAlgebra k (dualMonoid σ))
    (S := AddMonoidAlgebra k (Fin n → ℤ)) _ hle

/-- For a cone `σ` of a fan, the fraction field of `k[M]` is a fraction field of `k[S_σ]`. -/
theorem Fan.isFractionRing [CommRing k] [IsDomain k] (F : Fan n) {σ : PointedCone ℝ (NR n)}
    (hσ : σ ∈ F.cones) :
    IsFractionRing (AddMonoidAlgebra k (dualMonoid σ))
      (FractionRing (AddMonoidAlgebra k (Fin n → ℤ))) :=
  (F.rational σ hσ).isFractionRing k (F.stronglyConvex σ hσ)

/-! ## Normality -/

section Normal

variable [Field k]

/-- The ring `k[S_σ]` of the cone of a finite set `S` of lattice points is integrally closed. The map `m ↦ ((⟨m, u⟩)_u, m)` embeds `S_σ` into `ℕ^S × ℤⁿ`, with image the pairs `(b, m)` with `b u = ⟨m, u⟩` for `u` in `S`. -/
theorem isIntegrallyClosed_dualMonoid_latticeCone (S : Finset (Fin n → ℤ)) :
    IsIntegrallyClosed (AddMonoidAlgebra k (dualMonoid (latticeCone S))) := by
  have hnn : ∀ (m : dualMonoid (latticeCone S)) (u : S), 0 ≤ (m : Fin n → ℤ) ⬝ᵥ u :=
    fun m u => mem_dualMonoid_latticeCone.1 m.2 u u.2
  let ι : dualMonoid (latticeCone S) →+ (S → ℕ) × (Fin n → ℤ) :=
    { toFun := fun m => (fun u => ((m : Fin n → ℤ) ⬝ᵥ u).toNat, m)
      map_zero' := by
        ext u
        · simp
        · rfl
      map_add' := fun a b => by
        ext u
        · simp only [AddSubmonoid.coe_add, add_dotProduct, Prod.fst_add, Pi.add_apply]
          exact Int.toNat_add (hnn a u) (hnn b u)
        · rfl }
  have hι : Function.Injective ι := fun a b hab => Subtype.ext (congrArg Prod.snd hab)
  let φ : (S → ℕ) × (Fin n → ℤ) →+ (S → ℤ) :=
    (AddMonoidHom.compLeft (Nat.castAddMonoidHom ℤ) S).comp (AddMonoidHom.fst _ _)
  let ψ : (S → ℕ) × (Fin n → ℤ) →+ (S → ℤ) :=
    (AddMonoidHom.pi fun u : S => pairingHom u.1).comp (AddMonoidHom.snd _ _)
  have : IsIntegrallyClosed (AddMonoidAlgebra k ((S → ℕ) × (Fin n → ℤ))) :=
    isIntegrallyClosed_pi_prod_pi k S (Fin n)
  refine isIntegrallyClosed_of_eqLocus_of_isIntegrallyClosed ι hι φ ψ (fun m => ?_) fun g hg => ?_
  · funext u
    simp [φ, ψ, ι, pairingHom_apply, Int.toNat_of_nonneg (hnn m u)]
  · obtain ⟨b, m⟩ := g
    have hb : ∀ u : S, (b u : ℤ) = m ⬝ᵥ u := fun u => congrFun hg u
    refine ⟨⟨m, mem_dualMonoid_latticeCone.2 fun u hu => ?_⟩, ?_⟩
    · exact (Nat.cast_nonneg _).trans_eq (hb ⟨u, hu⟩)
    · ext u
      · simp [ι, ← hb u]
      · rfl

/-- **Normality of affine toric varieties** (Cox, Little and Schenck, Theorem 1.3.5): the ring `k[S_σ]` of a rational polyhedral cone `σ` is integrally closed. -/
theorem IsRationalPolyhedral.isIntegrallyClosed {σ : PointedCone ℝ (NR n)}
    (h : IsRationalPolyhedral σ) : IsIntegrallyClosed (AddMonoidAlgebra k (dualMonoid σ)) := by
  obtain ⟨S, rfl⟩ := h
  exact isIntegrallyClosed_dualMonoid_latticeCone k S

/-- The ring `k[S_σ]` of a cone `σ` of a fan is integrally closed. -/
theorem Fan.isIntegrallyClosed (F : Fan n) {σ : PointedCone ℝ (NR n)} (hσ : σ ∈ F.cones) :
    IsIntegrallyClosed (AddMonoidAlgebra k (dualMonoid σ)) :=
  (F.rational σ hσ).isIntegrallyClosed k

end Normal

end MinimalModel.Toric
