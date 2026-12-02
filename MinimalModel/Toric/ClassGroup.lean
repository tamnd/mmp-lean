/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.CharacterDivisor
import MinimalModel.Toric.ToricVarietyDimension
import MinimalModel.Surface.Sections

/-!
# Each Weil divisor of `X_Σ` is linearly equivalent to a torus-invariant divisor

The fourth part of step C2 of milestone S6. The ring `k[M]` of the torus is a localization of the
polynomial ring `k[ℕ^n]`, so it is a unique factorization domain, and its primes of height one are
principal. Let `P` be a prime divisor of `X_Σ` that meets the torus, with prime `𝔭 = (f)` of `k[M]`.
Then `f` has order one along `P`, order zero along the other prime divisors that meet the torus,
so `div f - P` is a torus-invariant divisor. The prime divisors that do not meet the torus are the
`D_ρ`. So each Weil divisor of `X_Σ` differs from a torus-invariant divisor by a principal divisor:
the map `Div_T(X_Σ) → Cl(X_Σ)` is onto (Cox, Little and Schenck, Theorem 4.1.3).

## Main results

* `uniqueFactorizationMonoid_dualMonoid_bot`: the ring `k[M]` of the torus is a unique
  factorization domain.
* `Fan.torusFun_eq_algebraMap`, `Fan.isLocalization_torusStalkHom`: an element of `k[M]` as a
  rational function on `X_Σ`, and the stalk of `X_Σ` at a point of the torus as a localization of
  `k[M]`.
* `Fan.exists_ordAt_eq_one`: a prime divisor `P` that meets the torus has a rational function of
  order one along `P` and order zero along the other prime divisors that meet the torus.
* `Fan.exists_isPrincipal_sub_toDivisor`: each Weil divisor of `X_Σ` is a torus-invariant divisor
  plus a principal divisor.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AddMonoidAlgebra

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

/-- The zero divisor is principal: it is the divisor of `1`. -/
theorem isPrincipal_zero : IsPrincipal (0 : Divisor ℤ X) :=
  ⟨1, one_ne_zero, fun P _ => by
    rw [Finsupp.coe_zero, Pi.zero_apply, ← map_one (algebraMap k (FF X)), ordAt_algebraMap]⟩

/-- The sum of two principal divisors is principal: `div φ + div ψ = div (φ ψ)`. -/
theorem IsPrincipal.add {A B : Divisor ℤ X} (hA : IsPrincipal A) (hB : IsPrincipal B) :
    IsPrincipal (A + B) := by
  obtain ⟨φ, hφ, hA⟩ := hA
  obtain ⟨ψ, hψ, hB⟩ := hB
  exact ⟨φ * ψ, mul_ne_zero hφ hψ, fun P hP => by
    rw [Finsupp.add_apply, hA P hP, hB P hP, ordAt_mul_of_ne_zero hφ hψ]⟩

/-- The negative of a principal divisor is principal: `-div φ = div φ⁻¹`. -/
theorem IsPrincipal.neg {A : Divisor ℤ X} (hA : IsPrincipal A) : IsPrincipal (-A) := by
  obtain ⟨φ, hφ, hA⟩ := hA
  exact ⟨φ⁻¹, inv_ne_zero hφ, fun P hP => by rw [Finsupp.neg_apply, hA P hP, ordAt_inv hφ]⟩

end MinimalModel

namespace MinimalModel.Toric

variable {n : ℕ} (k : Type u) [Field k]

/-- **The ring `k[M]` of the torus is a unique factorization domain.** It is the localization of
the polynomial ring `k[ℕ^n]` at the product of the variables. -/
theorem uniqueFactorizationMonoid_dualMonoid_bot :
    UniqueFactorizationMonoid
      (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))) := by
  let A := AddMonoidAlgebra k (Fin n →₀ ℕ)
  have : UniqueFactorizationMonoid A :=
    inferInstanceAs (UniqueFactorizationMonoid (MvPolynomial (Fin n) k))
  let _ : Algebra A (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))) :=
    (AddMonoidAlgebra.mapDomainRingHom k natToDualMonoidBot).toAlgebra
  have := isLocalization_away_natToDualMonoidBot (n := n) k rfl
  exact UniqueFactorizationMonoid.of_isLocalization (M := A)
    (Submonoid.powers (single (Finsupp.equivFunOnFinite.symm fun _ => 1 : Fin n →₀ ℕ) (1 : k)))
    (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))))

namespace Fan

variable (F : Fan n) (hF : F.cones.Nonempty)

/-- The map `k[M] → k(X_Σ)`: an element of the ring of the torus as a rational function on
`X_Σ`. -/
def torusFun :
    AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))) →+* FF (F.toNormalVariety k hF) :=
  haveI := F.isIntegral_toricVariety k hF
  (functionFieldEquivOfIsOpenImmersion (F.toricChart k (F.torusCone hF))).symm.toRingHom.comp
    (torusFF k)

/-- The image of `χ^m` under `k[M] → k(X_Σ)` is the character `χ^m`. -/
theorem torusFun_single (m : Fin n → ℤ) :
    F.torusFun k hF (single ⟨m, mem_dualMonoid_bot m⟩ 1) = F.character k hF m :=
  rfl

/-- The map `k[M] → k(X_Σ)` is injective. -/
theorem torusFun_injective : Function.Injective (F.torusFun k hF) := by
  have := F.isIntegral_toricVariety k hF
  exact (functionFieldEquivOfIsOpenImmersion (F.toricChart k (F.torusCone hF))).symm.injective.comp
    (torusFF_injective k)

/-- The map from `k[M]` to the stalk of `X_Σ` at the image of a point `y` of the torus. -/
def torusStalkHom (y : affineToric k (⊥ : PointedCone ℝ (NR n))) :
    AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))) →+*
      (F.toNormalVariety k hF).toScheme.presheaf.stalk (F.torusPoint k hF y) :=
  (stalkRingEquivOfIsOpenImmersion (F.toricChart k (F.torusCone hF)) y).symm.toRingHom.comp
    (((affineToric k (⊥ : PointedCone ℝ (NR n))).presheaf.germ ⊤ y _root_.trivial).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of
        (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))))).inv.hom)

/-- **An element of `k[M]` is the image of its germ at a point of the torus.** -/
theorem torusFun_eq_algebraMap (y : affineToric k (⊥ : PointedCone ℝ (NR n)))
    (a : AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))) :
    F.torusFun k hF a = algebraMap ((F.toNormalVariety k hF).toScheme.presheaf.stalk
      (F.torusPoint k hF y)) (FF (F.toNormalVariety k hF)) (F.torusStalkHom k hF y a) := by
  have := F.isIntegral_toricVariety k hF
  have : Nonempty (⊤ : (affineToric k (⊥ : PointedCone ℝ (NR n))).Opens) :=
    ⟨⟨y, _root_.trivial⟩⟩
  apply (functionFieldEquivOfIsOpenImmersion (F.toricChart k (F.torusCone hF))).injective
  refine (RingEquiv.apply_symm_apply _ _).trans ?_
  refine Eq.trans ?_ (functionFieldEquivOfIsOpenImmersion_algebraMap
    (F.toricChart k (F.torusCone hF)) y (F.torusStalkHom k hF y a)).symm
  refine Eq.trans ?_ (congrArg (algebraMap _ _) (RingEquiv.apply_symm_apply _ _).symm)
  exact (Scheme.algebraMap_germ_eq_germToFunctionField _ (U := ⊤) _root_.trivial _).symm

/-- **The stalk of `X_Σ` at a point `y` of the torus is the localization of `k[M]` at the prime
of `y`.** -/
theorem isLocalization_torusStalkHom (y : affineToric k (⊥ : PointedCone ℝ (NR n))) :
    haveI := PrimeSpectrum.isPrime
      (R := AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))) y
    letI := (F.torusStalkHom k hF y).toAlgebra
    IsLocalization.AtPrime ((F.toNormalVariety k hF).toScheme.presheaf.stalk
      (F.torusPoint k hF y)) y.asIdeal := by
  have := PrimeSpectrum.isPrime (R := AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))) y
  let : Algebra (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))))
      ((affineToric k (⊥ : PointedCone ℝ (NR n))).presheaf.stalk y) :=
    (((affineToric k (⊥ : PointedCone ℝ (NR n))).presheaf.germ ⊤ y _root_.trivial).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of
        (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))))).inv.hom).toAlgebra
  have h : IsLocalization.AtPrime ((affineToric k (⊥ : PointedCone ℝ (NR n))).presheaf.stalk y)
      y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk
      (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))) y
  exact (IsLocalization.isLocalization_iff_of_ringEquiv _
    (stalkRingEquivOfIsOpenImmersion (F.toricChart k (F.torusCone hF)) y).symm).mp h

/-- The prime of a point of the torus whose image is a prime divisor has height one. -/
theorem height_asIdeal_of_torusPoint (y : affineToric k (⊥ : PointedCone ℝ (NR n)))
    (hy : Order.coheight (F.torusPoint k hF y) = 1) : y.asIdeal.height = 1 := by
  have hcoh : Order.coheight y = 1 := by
    rw [← coheight_isOpenImmersion (F.toricChart k (F.torusCone hF)) y]
    exact hy
  exact (idealHeight_eq_coheight (CommRingCat.of
    (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))))) y).trans hcoh

/-- **A prime divisor that meets the torus is a zero of order one of a function of `k[M]`.** Let
`P` be a prime divisor of `X_Σ` whose generic point is the image of a point `y` of the torus. The
prime of `y` has height one, so it is generated by an element `f` of the unique factorization
domain `k[M]`. Then `f` has order one along `P`. Along another prime divisor `Q` that meets the
torus, at a point `y'`, the element `f` is not in the prime of `y'`, as this prime also has height
one. So `f` is a unit of the stalk at `Q`, of order zero along `Q`. -/
theorem exists_ordAt_eq_one (P : PrimeDivisor (F.toNormalVariety k hF))
    (y : affineToric k (⊥ : PointedCone ℝ (NR n))) (hy : F.torusPoint k hF y = P.1) :
    ∃ φ : FF (F.toNormalVariety k hF), φ ≠ 0 ∧ ordAt φ P = 1 ∧
      ∀ Q : PrimeDivisor (F.toNormalVariety k hF), Q ≠ P →
        ∀ y', F.torusPoint k hF y' = Q.1 → ordAt φ Q = 0 := by
  have := uniqueFactorizationMonoid_dualMonoid_bot (n := n) k
  have := PrimeSpectrum.isPrime (R := AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))) y
  obtain ⟨x, hx⟩ := P
  change F.torusPoint k hF y = x at hy
  subst hy
  have hp : y.asIdeal.height = 1 := F.height_asIdeal_of_torusPoint k hF y hx
  obtain ⟨⟨f, hf⟩⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hp
  have hf' : y.asIdeal = Ideal.span {f} := hf
  have : IsDiscreteValuationRing
      ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.torusPoint k hF y)) :=
    isDiscreteValuationRing_stalk_primeDivisor ⟨_, hx⟩
  let : Algebra (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))))
      ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.torusPoint k hF y)) :=
    (F.torusStalkHom k hF y).toAlgebra
  have : IsLocalization.AtPrime
      ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.torusPoint k hF y)) y.asIdeal :=
    F.isLocalization_torusStalkHom k hF y
  have hirr : Irreducible (algebraMap (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))))
      ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.torusPoint k hF y)) f) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal y.asIdeal
        ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.torusPoint k hF y)),
      hf', Ideal.map_span, Set.image_singleton]
  have hf0 : f ≠ 0 := fun h => hirr.ne_zero (by rw [h, map_zero])
  have hne : F.torusFun k hF f ≠ 0 :=
    (map_ne_zero_iff _ (F.torusFun_injective k hF)).mpr hf0
  refine ⟨F.torusFun k hF f, hne, ?_, fun Q hQ y' hy' => ?_⟩
  · show Scheme.ord _ _ = 1
    rw [Scheme.ord_eq_iff hx hne, F.torusFun_eq_algebraMap k hF y f]
    change Ring.ordFrac ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.torusPoint k hF y))
      (algebraMap ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.torusPoint k hF y))
        (FF (F.toNormalVariety k hF)) (algebraMap
          (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))))
          ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.torusPoint k hF y)) f)) = _
    rw [Ring.ordFrac_irreducible hirr]
    rfl
  · obtain ⟨x', hx'⟩ := Q
    change F.torusPoint k hF y' = x' at hy'
    subst hy'
    have := PrimeSpectrum.isPrime
      (R := AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))) y'
    have hp' : y'.asIdeal.height = 1 := F.height_asIdeal_of_torusPoint k hF y' hx'
    have hnot : f ∉ y'.asIdeal := by
      intro hmem
      have hle : y.asIdeal ≤ y'.asIdeal := by
        rw [hf', Ideal.span_le, Set.singleton_subset_iff]
        exact hmem
      rcases hle.lt_or_eq with hlt | heq
      · have : y'.asIdeal.FiniteHeight := ⟨Or.inr (by rw [hp']; exact ENat.one_ne_top)⟩
        have := Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
        rw [hp, hp'] at this
        exact lt_irrefl _ this
      · refine hQ (Subtype.ext ?_)
        show F.torusPoint k hF y' = F.torusPoint k hF y
        rw [PrimeSpectrum.ext heq]
    let : Algebra (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))))
        ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.torusPoint k hF y')) :=
      (F.torusStalkHom k hF y').toAlgebra
    have : IsLocalization.AtPrime
        ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.torusPoint k hF y')) y'.asIdeal :=
      F.isLocalization_torusStalkHom k hF y'
    have hunit : IsUnit (F.torusStalkHom k hF y' f) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff
        ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.torusPoint k hF y')) y'.asIdeal
        f).mpr hnot
    show Scheme.ord _ _ = 0
    rw [F.torusFun_eq_algebraMap k hF y' f]
    exact Scheme.ord_algebraMap_of_isUnit (X := (F.toNormalVariety k hF).toScheme) hunit

/-- The Weil divisor of a torus-invariant divisor is additive. -/
theorem toDivisor_add (D D' : F.TDivisor ℤ) :
    F.toDivisor k hF (D + D') = F.toDivisor k hF D + F.toDivisor k hF D' :=
  Finsupp.mapDomain_add

/-- The Weil divisor of `-D` is minus the Weil divisor of `D`. -/
theorem toDivisor_neg (D : F.TDivisor ℤ) : F.toDivisor k hF (-D) = -F.toDivisor k hF D := by
  change Finsupp.mapDomain _ (-D) = -Finsupp.mapDomain _ D
  rw [neg_eq_zero_sub, Finsupp.mapDomain_sub, Finsupp.mapDomain_zero, zero_sub]

/-- The Weil divisor of the torus-invariant divisor `D_ρ` is the prime divisor `D_ρ`. -/
theorem toDivisor_single (ρ : F.Ray) :
    F.toDivisor k hF (Finsupp.single ρ 1) = Finsupp.single (F.rayDivisor k hF ρ) 1 :=
  Finsupp.mapDomain_single

/-- **A prime divisor that meets the torus is a torus-invariant divisor plus a principal divisor.**
With `f` as in `exists_ordAt_eq_one`, the divisor `P + Σ ord_{D_ρ}(f) D_ρ` is `div f`. -/
theorem exists_isPrincipal_single_add_toDivisor (P : PrimeDivisor (F.toNormalVariety k hF))
    (y : affineToric k (⊥ : PointedCone ℝ (NR n))) (hy : F.torusPoint k hF y = P.1) :
    ∃ D : F.TDivisor ℤ, IsPrincipal (Finsupp.single P 1 + F.toDivisor k hF D) := by
  obtain ⟨φ, hφ, h1, h0⟩ := F.exists_ordAt_eq_one k hF P y hy
  refine ⟨Finsupp.equivFunOnFinite.symm fun ρ => ordAt φ (F.rayDivisor k hF ρ), φ, hφ,
    fun Q _ => ?_⟩
  rw [Finsupp.add_apply]
  rcases F.exists_torusPoint_or_eq_rayDivisor k hF Q with ⟨y', hy'⟩ | ⟨ρ, rfl⟩
  · rw [F.toDivisor_of_forall_ne k hF _ Q fun ρ hρ =>
      F.torusPoint_ne_rayDivisor k hF ρ y' (hy'.trans (congrArg Subtype.val hρ)), add_zero]
    by_cases hQP : Q = P
    · subst hQP
      rw [Finsupp.single_eq_same, h1]
    · rw [Finsupp.single_eq_of_ne hQP, h0 Q hQP y' hy']
  · have hP : F.rayDivisor k hF ρ ≠ P := fun h =>
      F.torusPoint_ne_rayDivisor k hF ρ y (hy.trans (congrArg Subtype.val h.symm))
    rw [Finsupp.single_eq_of_ne hP, zero_add, toDivisor_rayDivisor]
    rfl

/-- **Each Weil divisor of `X_Σ` is a torus-invariant divisor plus a principal divisor** (Cox,
Little and Schenck, Theorem 4.1.3): the map `Div_T(X_Σ) → Cl(X_Σ)` is onto. The Weil divisors
with this property form a subgroup. It contains each prime divisor: a `D_ρ` is torus-invariant, and
a prime divisor that meets the torus is handled by `exists_isPrincipal_single_add_toDivisor`. -/
theorem exists_isPrincipal_sub_toDivisor (E : Divisor ℤ (F.toNormalVariety k hF)) :
    ∃ D : F.TDivisor ℤ, IsPrincipal (E - F.toDivisor k hF D) := by
  let H : AddSubgroup (Divisor ℤ (F.toNormalVariety k hF)) :=
    { carrier := {E | ∃ D : F.TDivisor ℤ, IsPrincipal (E - F.toDivisor k hF D)}
      zero_mem' := ⟨0, by
        rw [show F.toDivisor k hF 0 = 0 from Finsupp.mapDomain_zero, sub_zero]
        exact isPrincipal_zero⟩
      add_mem' := by
        rintro E E' ⟨D, hD⟩ ⟨D', hD'⟩
        refine ⟨D + D', ?_⟩
        have e : E + E' - F.toDivisor k hF (D + D') =
            (E - F.toDivisor k hF D) + (E' - F.toDivisor k hF D') := by
          rw [toDivisor_add]
          abel
        rw [e]
        exact hD.add hD'
      neg_mem' := by
        rintro E ⟨D, hD⟩
        refine ⟨-D, ?_⟩
        have e : -E - F.toDivisor k hF (-D) = -(E - F.toDivisor k hF D) := by
          rw [toDivisor_neg]
          abel
        rw [e]
        exact hD.neg }
  have hH : ∀ P, Finsupp.single P 1 ∈ H := by
    intro P
    rcases F.exists_torusPoint_or_eq_rayDivisor k hF P with ⟨y, hy⟩ | ⟨ρ, rfl⟩
    · obtain ⟨D, hD⟩ := F.exists_isPrincipal_single_add_toDivisor k hF P y hy
      refine ⟨-D, ?_⟩
      rwa [toDivisor_neg, sub_neg_eq_add]
    · refine ⟨Finsupp.single ρ 1, ?_⟩
      rw [toDivisor_single, sub_self]
      exact isPrincipal_zero
  have hE : E ∈ H := by
    induction E using Finsupp.induction_linear with
    | zero => exact H.zero_mem
    | add E E' hE hE' => exact H.add_mem hE hE'
    | single P a =>
      have h := H.zsmul_mem (hH P) a
      convert h using 1
      ext Q
      simp
  exact hE

end Fan

end MinimalModel.Toric
