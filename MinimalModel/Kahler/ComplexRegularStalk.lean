/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.AnalyticStalkNoetherian
import MinimalModel.ForMathlib.ConvergentUFD
import MinimalModel.ForMathlib.GermCover
import MinimalModel.ForMathlib.NoetherNormalization
import MinimalModel.Kahler.ComplexSpacePoints

/-!
# The local rings of an open set of `ℂⁿ` and of a regular point

The local ring at a point `a` of a local model is a quotient of the ring `ℂ{z₁, …, zₙ}` of convergent power series, by `analyticRestrictionSheafCommRing.ofConvergent`. For an open set `V` of `ℂⁿ` the quotient is trivial: a series whose sum vanishes near `a` on `V` vanishes near `a` on `ℂⁿ`, since `V` is open, so it is zero. So the local ring is `ℂ{z₁, …, zₙ}`. The same holds at a regular point of a reduced complex space, through the local isomorphisms. This is step P1 of the plan in `docs/fidelity/S59-instance.md` for the check F2 of S59 `KahlerThreefoldMMP` (Höring-Peternell). This file does not state S59.

* `analyticRestrictionSheafCommRing.ofConvergent_injective`, `analyticRestrictionSheafCommRing.ofConvergentEquiv`: on an open set `A` of `𝕜^σ`, the map from the convergent power series to the stalk at `x` is bijective, so it is a ring isomorphism.
* `ComplexLocalModel.stalkEquiv`: for an open set `V` of `ℂⁿ`, the local ring of `ofOpen V` at each point is `ℂ{z₁, …, zₙ}`. So it is a domain and a UFD, hence integrally closed. So `ofOpen V` is normal (`ComplexLocalModel.ofOpen_isNormal`), and it has dimension `n` at each point (`ComplexLocalModel.ofOpen_dimAt`).
* `ReducedComplexSpace.stalkEquivOfIso`: when an open neighbourhood of `x` is isomorphic to an open set of `ℂⁿ`, the local ring at `x` is `ℂ{z₁, …, zₙ}`. So `x` has dimension `n` (`ReducedComplexSpace.dimAt_eq_of_iso`) and is normal (`ReducedComplexSpace.isNormalAt_of_iso`), and so is each regular point (`ReducedComplexSpace.IsRegularAt.isNormalAt`). The local ring at a regular point is a UFD (`ReducedComplexSpace.IsRegularAt.uniqueFactorizationMonoid`).

The open sets of `ℂⁿ` have terminal singularities (`ComplexLocalModel.ofOpen_isTerminal` in `MinimalModel/Fidelity/ComplexTerminal.lean`).
-/

open Set Filter Topology TopologicalSpace CategoryTheory AlgebraicGeometry MvPowerSeries

noncomputable section

namespace analyticRestrictionSheafCommRing

universe u

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {σ : Type u} [Fintype σ]
  {A : Set (σ → 𝕜)}

/-- On an open set `A` of `𝕜^σ`, a convergent power series whose germ at `x` is zero is zero: its sum vanishes near `x` on `A`, so near `x` on `𝕜^σ`. -/
theorem ofConvergent_injective (hA : IsOpen A) (x : TopCat.of A) :
    Function.Injective (ofConvergent A x) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  rw [ofConvergent_apply, ← germOfAnalytic_zero] at hf
  unfold germOfAnalytic at hf
  obtain ⟨W, hxW, _hWU, _hWU', hW⟩ := exists_forall_of_germ_eq _ _ _ _ hf
  have hO : Subtype.val '' (W : Set (TopCat.of A)) ∈ 𝓝 x.1 :=
    (hA.isOpenMap_subtype_val _ W.isOpen).mem_nhds ⟨x, hxW, rfl⟩
  have hz : ∀ᶠ z in 𝓝 x.1, sumAt (f : MvPowerSeries σ 𝕜) (z - x.1) = 0 := by
    filter_upwards [hO] with z hz
    obtain ⟨y, hyW, rfl⟩ := hz
    exact hW ⟨y, hyW⟩
  have ht : Tendsto (fun y : σ → 𝕜 => x.1 + y) (𝓝 0) (𝓝 x.1) := by
    simpa using (tendsto_const_nhds (x := x.1)).add (tendsto_id (x := 𝓝 (0 : σ → 𝕜)))
  exact ConvergentPowerSeries.eq_zero_of_eventually_sumAt_eq_zero
    ((ht.eventually hz).mono fun y hy => by simpa using hy)

/-- On an open set `A` of `𝕜^σ`, the stalk at `x` is the ring of convergent power series in `y - x`. -/
def ofConvergentEquiv (hA : IsOpen A) (x : TopCat.of A) :
    ConvergentPowerSeries σ 𝕜 ≃+* (analyticRestrictionPresheafCommRing 𝕜 A).stalk x :=
  RingEquiv.ofBijective (ofConvergent A x) ⟨ofConvergent_injective hA x, ofConvergent_surjective x⟩

theorem ofConvergentEquiv_apply (hA : IsOpen A) (x : TopCat.of A) (f : ConvergentPowerSeries σ 𝕜) :
    ofConvergentEquiv hA x f = ofConvergent A x f :=
  rfl

end analyticRestrictionSheafCommRing

namespace MinimalModel

namespace ComplexLocalModel

variable {n : ℕ} {V : Set (Fin n → ℂ)} (hV : IsOpen V)

/-- The local ring of an open set `V` of `ℂⁿ` at each point is `ℂ{z₁, …, zₙ}`. -/
def stalkEquiv (x : (ofOpen hV).toLocallyRingedSpace) :
    ConvergentPowerSeries (Fin n) ℂ ≃+* (ofOpen hV).toLocallyRingedSpace.presheaf.stalk x :=
  analyticRestrictionSheafCommRing.ofConvergentEquiv (A := (ofOpen hV).A) hV x

/-- The local rings of an open set of `ℂⁿ` are domains. -/
instance isDomain_stalk (x : (ofOpen hV).toLocallyRingedSpace) :
    IsDomain ((ofOpen hV).toLocallyRingedSpace.presheaf.stalk x) :=
  (stalkEquiv hV x).symm.toMulEquiv.isDomain _

/-- The local rings of an open set of `ℂⁿ` are unique factorization domains. -/
instance uniqueFactorizationMonoid_stalk (x : (ofOpen hV).toLocallyRingedSpace) :
    UniqueFactorizationMonoid ((ofOpen hV).toLocallyRingedSpace.presheaf.stalk x) :=
  (stalkEquiv hV x).toMulEquiv.uniqueFactorizationMonoid inferInstance

/-- The local rings of an open set of `ℂⁿ` are integrally closed. -/
instance isIntegrallyClosed_stalk (x : (ofOpen hV).toLocallyRingedSpace) :
    IsIntegrallyClosed ((ofOpen hV).toLocallyRingedSpace.presheaf.stalk x) :=
  IsIntegrallyClosed.of_equiv (stalkEquiv hV x)

/-- An open set of `ℂⁿ` is normal. -/
theorem ofOpen_isNormal : (ofOpen hV).toReducedComplexSpace.IsNormal := fun x =>
  ⟨isDomain_stalk hV x, isIntegrallyClosed_stalk hV x⟩

/-- An open set of `ℂⁿ` has dimension `n` at each point: the Krull dimension of `ℂ{z₁, …, zₙ}` is `n`. -/
theorem ofOpen_dimAt (x : (ofOpen hV).toReducedComplexSpace.toLocallyRingedSpace) :
    (ofOpen hV).toReducedComplexSpace.dimAt x = n := by
  have h := ringKrullDim_eq_of_ringEquiv (stalkEquiv hV x)
  rw [ConvergentPowerSeries.ringKrullDim_eq_card, Fintype.card_fin] at h
  exact h.symm

end ComplexLocalModel

namespace ReducedComplexSpace

variable {X : ReducedComplexSpace} {x : X.toLocallyRingedSpace} {U : Opens X.toLocallyRingedSpace}
  {n : ℕ} {V : Set (Fin n → ℂ)}

/-- When an open neighbourhood `U` of `x` is isomorphic to an open set of `ℂⁿ`, the local ring of `X` at `x` is `ℂ{z₁, …, zₙ}`. -/
def stalkEquivOfIso (hx : x ∈ U) (hV : IsOpen V)
    (e : X.toLocallyRingedSpace.restrict U.isOpenEmbedding ≅
      (ComplexLocalModel.ofOpen hV).toLocallyRingedSpace) :
    ConvergentPowerSeries (Fin n) ℂ ≃+* X.toLocallyRingedSpace.presheaf.stalk x :=
  let y : X.toLocallyRingedSpace.restrict U.isOpenEmbedding := ⟨x, hx⟩
  (ComplexLocalModel.stalkEquiv hV (e.hom.base y)).trans
    ((asIso (e.hom.stalkMap y)).commRingCatIsoToRingEquiv.trans
      (X.toLocallyRingedSpace.restrictStalkIso U.isOpenEmbedding y).commRingCatIsoToRingEquiv)

/-- When an open neighbourhood of `x` is isomorphic to an open set of `ℂⁿ`, `X` has dimension `n` at `x`. -/
theorem dimAt_eq_of_iso (hx : x ∈ U) (hV : IsOpen V)
    (e : X.toLocallyRingedSpace.restrict U.isOpenEmbedding ≅
      (ComplexLocalModel.ofOpen hV).toLocallyRingedSpace) :
    X.dimAt x = n := by
  have h := ringKrullDim_eq_of_ringEquiv (stalkEquivOfIso hx hV e)
  rw [ConvergentPowerSeries.ringKrullDim_eq_card, Fintype.card_fin] at h
  exact h.symm

/-- When an open neighbourhood of `x` is isomorphic to an open set of `ℂⁿ`, the local ring at `x` is a unique factorization domain. -/
theorem uniqueFactorizationMonoid_of_iso (hx : x ∈ U) (hV : IsOpen V)
    (e : X.toLocallyRingedSpace.restrict U.isOpenEmbedding ≅
      (ComplexLocalModel.ofOpen hV).toLocallyRingedSpace) :
    UniqueFactorizationMonoid (X.toLocallyRingedSpace.presheaf.stalk x) :=
  (stalkEquivOfIso hx hV e).toMulEquiv.uniqueFactorizationMonoid inferInstance

/-- When an open neighbourhood of `x` is isomorphic to an open set of `ℂⁿ`, `x` is a normal point. -/
theorem isNormalAt_of_iso (hx : x ∈ U) (hV : IsOpen V)
    (e : X.toLocallyRingedSpace.restrict U.isOpenEmbedding ≅
      (ComplexLocalModel.ofOpen hV).toLocallyRingedSpace) :
    X.IsNormalAt x :=
  ⟨(stalkEquivOfIso hx hV e).symm.toMulEquiv.isDomain _,
    IsIntegrallyClosed.of_equiv (stalkEquivOfIso hx hV e)⟩

/-- The local ring at a regular point is a unique factorization domain. -/
theorem IsRegularAt.uniqueFactorizationMonoid (h : X.IsRegularAt x) :
    UniqueFactorizationMonoid (X.toLocallyRingedSpace.presheaf.stalk x) := by
  obtain ⟨U, hx, n, V, hV, e, -⟩ := h
  exact uniqueFactorizationMonoid_of_iso hx hV e

/-- A regular point is normal. -/
theorem IsRegularAt.isNormalAt (h : X.IsRegularAt x) : X.IsNormalAt x := by
  obtain ⟨U, hx, n, V, hV, e, -⟩ := h
  exact isNormalAt_of_iso hx hV e

/-- A space whose points are all regular is normal. -/
theorem isNormal_of_forall_isRegularAt (h : ∀ x, X.IsRegularAt x) : X.IsNormal := fun x =>
  (h x).isNormalAt

end ReducedComplexSpace

end MinimalModel
