/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.MonoidAlgebraLaurent
import MinimalModel.ForMathlib.TopologicalKrullDim
import MinimalModel.ForMathlib.TrdegKrullDim
import MinimalModel.Toric.InterTensor
import MinimalModel.Toric.ToricVarietyIntegral

/-!
# The toric variety of a fan has dimension `n`

The second part of step A8 of the toric variety of a fan. Over a field `k`, let `k(M)` be the fraction field of the ring `k[M]` of the torus, the ring of the dual monoid of the zero cone.

* The ring `k[M]` is the localization of the polynomial ring `k[ℕ^n]` at the product of the variables. So the transcendence degree of `k(M)` over `k` is the Krull dimension `n` of `k[ℕ^n]`.
* For a strongly convex rational polyhedral cone `σ`, the zero cone is a face of `σ`, so `k[M]` is a localization of `k[S_σ]` (step A4). So the Krull dimension of `k[S_σ]` is also the transcendence degree of `k(M)`, which is `n`.
* The charts `U_σ = Spec k[S_σ]` of a fan are open and cover `X_Σ`, so a fan with a cone gives a toric variety of dimension `n` (Cox, Little and Schenck, Section 3.1).

## Main results

* `trdeg_fractionRing_dualMonoid_bot`: the transcendence degree of `k(M)` over `k` is `n`.
* `ringKrullDim_dualMonoid`: the ring `k[S_σ]` of a strongly convex rational polyhedral cone has Krull dimension `n`.
* `topologicalKrullDim_affineToric`: so the affine toric variety `U_σ` has dimension `n`.
* `Fan.topologicalKrullDim_toricVariety`: the toric variety `X_Σ` of a fan with a cone has dimension `n`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

open scoped nonZeroDivisors

namespace MinimalModel.Toric

variable {n : ℕ}

/-- The exponents `ℕ^n` of the monomials of the polynomial ring in `n` variables, as elements of the dual monoid `M` of the zero cone. -/
def natToDualMonoidBot : (Fin n →₀ ℕ) →+ dualMonoid (⊥ : PointedCone ℝ (NR n)) where
  toFun x := ⟨fun i => (x i : ℤ), by simp⟩
  map_zero' := Subtype.ext (funext fun i => by simp)
  map_add' x y := Subtype.ext (funext fun i => by simp)

theorem natToDualMonoidBot_injective : Function.Injective (natToDualMonoidBot (n := n)) := by
  intro x y h
  ext i
  exact Nat.cast_injective (congrFun (congrArg Subtype.val h) i)

variable (k : Type u) [Field k]

/-- The ring `k[M]` of the torus is the localization of the polynomial ring `k[ℕ^n]` at the product of the variables. -/
theorem isLocalization_away_natToDualMonoidBot
    [Algebra (AddMonoidAlgebra k (Fin n →₀ ℕ))
      (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))))]
    (halg : algebraMap (AddMonoidAlgebra k (Fin n →₀ ℕ))
      (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))) =
        AddMonoidAlgebra.mapDomainRingHom k natToDualMonoidBot) :
    IsLocalization.Away
      (AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm fun _ => 1 : Fin n →₀ ℕ) (1 : k))
      (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))) := by
  have hm₀ : IsAddUnit
      (natToDualMonoidBot (Finsupp.equivFunOnFinite.symm fun _ => 1 : Fin n →₀ ℕ)) :=
    ⟨⟨natToDualMonoidBot (Finsupp.equivFunOnFinite.symm fun _ => 1), ⟨fun _ => -1, by simp⟩,
      Subtype.ext (funext fun i => by simp [natToDualMonoidBot, Finsupp.coe_equivFunOnFinite_symm]),
      Subtype.ext (funext fun i => by simp [natToDualMonoidBot, Finsupp.coe_equivFunOnFinite_symm])⟩, rfl⟩
  refine AddMonoidAlgebra.isLocalization_away_of_mapDomain _ natToDualMonoidBot_injective halg _
    hm₀ fun g => ?_
  obtain ⟨m, -⟩ := g
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ i, -m i ≤ (J : ℤ) := by
    refine ⟨∑ i, (m i).natAbs, fun i => (neg_le_abs (m i)).trans ?_⟩
    rw [← Int.natCast_natAbs]
    exact_mod_cast Finset.single_le_sum (f := fun j => (m j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨J, Finsupp.equivFunOnFinite.symm fun i => (m i + J).toNat,
    Subtype.ext (funext fun i => ?_)⟩
  have := hJ i
  simp [natToDualMonoidBot, Finsupp.coe_equivFunOnFinite_symm]
  omega

/-- **The torus has dimension `n`**: the transcendence degree of the fraction field `k(M)` of `k[M]` over `k` is `n`, as `k[M]` is a localization of the polynomial ring `k[ℕ^n]`. -/
theorem trdeg_fractionRing_dualMonoid_bot :
    Algebra.trdeg k
      (FractionRing (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))))) = n := by
  let A := AddMonoidAlgebra k (Fin n →₀ ℕ)
  let B := AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))
  have : IsDomain A := inferInstanceAs (IsDomain (MvPolynomial (Fin n) k))
  have : Algebra.FiniteType k A := inferInstanceAs (Algebra.FiniteType k (MvPolynomial (Fin n) k))
  let _ : Algebra A B := (AddMonoidAlgebra.mapDomainRingHom k natToDualMonoidBot).toAlgebra
  have := isLocalization_away_natToDualMonoidBot (n := n) k rfl
  have h0 : (AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm fun _ => 1 : Fin n →₀ ℕ)
      (1 : k) : A) ≠ 0 := AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero
  obtain ⟨s, hs, hd⟩ := Algebra.exists_trdeg_eq_and_ringKrullDim_eq_of_isLocalization (B := B)
    (Submonoid.powers (AddMonoidAlgebra.single
      (Finsupp.equivFunOnFinite.symm fun _ => 1 : Fin n →₀ ℕ) (1 : k) : A))
    (powers_le_nonZeroDivisors_of_noZeroDivisors h0)
    ((IsScalarTower.toAlgHom k B (FractionRing B)).comp
      (AddMonoidAlgebra.mapDomainAlgHom k k natToDualMonoidBot)) fun _ => rfl
  have hd' : ringKrullDim (MvPolynomial (Fin n) k) = s := hd
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at hd'
  have h : s = n := by exact_mod_cast hd'.symm
  exact hs.trans (by rw [h])

/-- **The ring `k[S_σ]` of a strongly convex rational polyhedral cone has Krull dimension `n`**: the ring `k[M]` of the torus is a localization of `k[S_σ]`, so the Krull dimension of `k[S_σ]` is the transcendence degree of `k(M)`. -/
theorem ringKrullDim_dualMonoid {σ : PointedCone ℝ (NR n)} (hσ : IsRationalPolyhedral σ)
    (hsc : IsStronglyConvex σ) : ringKrullDim (AddMonoidAlgebra k (dualMonoid σ)) = n := by
  let B := AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))
  have hle : (⊥ : PointedCone ℝ (NR n)) ≤ σ := bot_le
  let _ : Algebra (AddMonoidAlgebra k (dualMonoid σ)) B := (dualMonoidMap k hle).toAlgebra
  obtain ⟨m, -, hm⟩ :=
    IsRationalPolyhedral.exists_isLocalization_away_of_isFaceOf k hσ (bot_isFaceOf hsc) rfl
  have := hσ.finiteType_dualMonoid k
  have h0 : AddMonoidAlgebra.single m (1 : k) ≠ 0 :=
    AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero
  obtain ⟨s, hs, hd⟩ := Algebra.exists_trdeg_eq_and_ringKrullDim_eq_of_isLocalization (B := B)
    (Submonoid.powers (AddMonoidAlgebra.single m (1 : k)))
    (powers_le_nonZeroDivisors_of_noZeroDivisors h0)
    ((IsScalarTower.toAlgHom k B (FractionRing B)).comp (dualMonoidAlgHom k hle)) fun _ => rfl
  have h : s = n := by exact_mod_cast hs.symm.trans (trdeg_fractionRing_dualMonoid_bot k)
  exact hd.trans (by rw [h])

/-- **The affine toric variety `U_σ` of a strongly convex rational polyhedral cone has dimension `n`.** -/
theorem topologicalKrullDim_affineToric {σ : PointedCone ℝ (NR n)} (hσ : IsRationalPolyhedral σ)
    (hsc : IsStronglyConvex σ) : topologicalKrullDim (affineToric k σ) = n :=
  (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim
    (AddMonoidAlgebra k (dualMonoid σ))).trans (ringKrullDim_dualMonoid k hσ hsc)

namespace Fan

/-- **The toric variety of a fan with a cone has dimension `n`**: the charts `U_σ` are open, they cover `X_Σ`, and each has dimension `n`. -/
theorem topologicalKrullDim_toricVariety (F : Fan n) (hF : F.cones.Nonempty) :
    topologicalKrullDim (F.toricVariety k) = n := by
  have : Nonempty F.Cone := ⟨F.torusCone hF⟩
  refine topologicalKrullDim_eq_of_isOpenEmbedding_cover (fun σ : F.Cone => F.toricChart k σ)
    (fun σ => (F.toricChart k σ).isOpenEmbedding) (fun x => ?_)
    fun σ => topologicalKrullDim_affineToric k (F.rational σ.1 σ.2) (F.stronglyConvex σ.1 σ.2)
  obtain ⟨σ, y, rfl⟩ := F.exists_toricChart_eq k x
  exact ⟨σ, y, rfl⟩

end Fan

end MinimalModel.Toric
