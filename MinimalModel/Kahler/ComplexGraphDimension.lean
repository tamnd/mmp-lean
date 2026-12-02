/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.GermGraph
import MinimalModel.Kahler.ComplexRegularStalk
import MinimalModel.Kahler.ComplexSpaceComponents

/-!
# Points of the right dimension on a zero set at a regular point

Let `x` be a regular point of a reduced complex space `X` and `Z` the common zero set, in an open
set `W`, of finitely many sections `s i` whose germs at `x` generate a prime `p`. Near `x`, each
point of `Z` is a limit of points `y` of `Z` where the dimension of `Z` at `y` is the Krull
dimension of the quotient of the local ring at `x` by `p`
(`ReducedComplexSpace.IsRegularAt.eventually_mem_closure_analyticDimAt`).

* **Local models** (`ComplexLocalModel.eventually_sumAt_stalkEquiv_symm`): on an open set `V` of
  `ℂⁿ`, a section near a point `m` is the sum of the series of its germ at `m`.
* **Transport**: near `x`, `X` is an open set `V` of `ℂⁿ`. The zero set of the `s i` is near each
  point the zero set of the series of the germs of the `s i`, so its dimension there is the germ
  dimension `ConvergentPowerSeries.germDimAt`, and the density of the points of the right germ
  dimension is `ConvergentPowerSeries.eventually_mem_closure_germDimAt_of_eventually`.

This file does not state S59 `KahlerThreefoldMMP` (Höring-Peternell).
-/

open Set Filter Topology TopologicalSpace CategoryTheory AlgebraicGeometry Opposite
open MvPowerSeries (sumAt)

noncomputable section

namespace MinimalModel

namespace ComplexLocalModel

variable {n : ℕ} {V : Set (Fin n → ℂ)} (hV : IsOpen V)

/-- On an open set `V` of `ℂⁿ`, finitely many sections `t i` on `W` are near a point `m` of `W`
the sums of the series of their germs at `m`: for `v` near `0`, the point `m + v` is in `W` and
`t i (m + v)` is the sum at `v` of the series of the germ of `t i`. -/
theorem eventually_sumAt_stalkEquiv_symm {W : Opens (ofOpen hV).toLocallyRingedSpace}
    {m : (ofOpen hV).toLocallyRingedSpace} (hm : m ∈ W) {κ : Type*} [Finite κ]
    (t : κ → (ofOpen hV).toLocallyRingedSpace.presheaf.obj (op W)) :
    ∀ᶠ v in 𝓝 0, ∃ (hv : (m : (ofOpen hV).A).1 + v ∈ V)
      (hvW : (⟨_, hv⟩ : (ofOpen hV).A) ∈ W), ∀ i, (t i).1 ⟨⟨_, hv⟩, hvW⟩ =
        sumAt (((stalkEquiv hV m).symm
          ((ofOpen hV).toLocallyRingedSpace.presheaf.germ W m hm (t i)) :
            ConvergentPowerSeries (Fin n) ℂ) : MvPowerSeries (Fin n) ℂ) v := by
  choose O hO hmO H hH htH using fun i => (t i).2 ⟨m, hm⟩
  choose φ hφ hφH using fun i =>
    analyticRestrictionSheafCommRing.exists_ofConvergent_eq (A := (ofOpen hV).A) m
      (hH i _ (hmO i))
  have hφ' : ∀ i, (stalkEquiv hV m).symm
      ((ofOpen hV).toLocallyRingedSpace.presheaf.germ W m hm (t i)) = φ i := fun i => by
    rw [RingEquiv.symm_apply_eq]
    exact (analyticRestrictionSheafCommRing.germOfAnalytic_eq_germ _ hm (t i) (hO i) (hmO i)
      (htH i)).symm.trans (hφ i).symm
  have hc : Tendsto (fun v : Fin n → ℂ => (m : (ofOpen hV).A).1 + v) (𝓝 0)
      (𝓝 (m : (ofOpen hV).A).1) := by
    simpa using (tendsto_const_nhds (x := (m : (ofOpen hV).A).1)).add
      (tendsto_id (x := 𝓝 (0 : Fin n → ℂ)))
  have hW : ∀ᶠ z in 𝓝 (m : (ofOpen hV).A).1, ∀ a : (ofOpen hV).toLocallyRingedSpace,
      (a : (ofOpen hV).A).1 = z → a ∈ W := by
    have h : ∀ᶠ a in 𝓝 m, a ∈ W := W.isOpen.mem_nhds hm
    have hnhds : 𝓝 m = comap (fun a : (ofOpen hV).toLocallyRingedSpace => (a : (ofOpen hV).A).1)
        (𝓝 (m : (ofOpen hV).A).1) :=
      nhds_subtype _ _
    rwa [hnhds, eventually_comap] at h
  filter_upwards [hc.eventually hW, hc.eventually (hV.mem_nhds (m : (ofOpen hV).A).2),
    hc.eventually (eventually_all.mpr fun i => (hO i).mem_nhds (hmO i)), eventually_all.mpr hφH]
    with v hvW hvV hvO hvφ
  refine ⟨hvV, hvW ⟨_, hvV⟩ rfl, fun i => ?_⟩
  rw [hφ', hvφ]
  exact htH i ⟨⟨_, hvV⟩, hvW ⟨_, hvV⟩ rfl⟩ (hvO i)

end ComplexLocalModel

namespace ReducedComplexSpace

variable {X : ReducedComplexSpace} {x : X.toLocallyRingedSpace}

/-- **Points of the right dimension at a regular point.** Let `x` be a regular point and `Z` the
common zero set, in an open set `W` of `x`, of finitely many sections `s i` whose germs at `x`
generate a prime `p`. Near `x`, each point of `Z` is a limit of points `y` of `Z` where the
dimension of `Z` at `y` is the Krull dimension of the quotient of the local ring at `x` by `p`.
Near `x`, `X` is an open set of `ℂⁿ` and the stalk maps are isomorphisms, so this is
`ConvergentPowerSeries.eventually_mem_closure_germDimAt_of_eventually`. -/
theorem IsRegularAt.eventually_mem_closure_analyticDimAt (hx : X.IsRegularAt x)
    {W : Opens X.toLocallyRingedSpace} (hxW : x ∈ W) {κ : Type*} [Finite κ]
    (s : κ → X.toLocallyRingedSpace.presheaf.obj (op W))
    (hp : (Ideal.span (Set.range fun i =>
      X.toLocallyRingedSpace.presheaf.germ W x hxW (s i))).IsPrime) :
    ∀ᶠ y in 𝓝 x, y ∈ X.zeroSet s → y ∈ closure {y' ∈ X.zeroSet s |
      X.analyticDimAt (X.zeroSet s) y' = ringKrullDim (X.toLocallyRingedSpace.presheaf.stalk x ⧸
        Ideal.span (Set.range fun i => X.toLocallyRingedSpace.presheaf.germ W x hxW (s i)))} := by
  classical
  obtain ⟨U, hxU, n, V, hV, e, -⟩ := hx
  let ψ : (ComplexLocalModel.ofOpen hV).toLocallyRingedSpace ⟶ X.toLocallyRingedSpace :=
    e.inv ≫ X.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding
  have hψ : IsOpenEmbedding ψ.base := by
    let I := Iso.mk e.hom.base e.inv.base (LocallyRingedSpace.iso_hom_base_inv_base e)
      (LocallyRingedSpace.iso_inv_base_hom_base e)
    exact U.isOpenEmbedding.comp (TopCat.homeoOfIso I.symm).isOpenEmbedding
  have hx : ψ.base (e.hom.base ⟨x, hxU⟩) = x :=
    (congrArg (fun p => (X.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding).base p)
      (LocallyRingedSpace.iso_hom_base_inv_base_apply e ⟨x, hxU⟩)).trans rfl
  generalize e.hom.base ⟨x, hxU⟩ = m at hx
  subst hx
  -- The local rings of `X` near `ψ m` are the rings of convergent power series.
  have hiso : ∀ m', IsIso (ψ.stalkMap m') := fun m' => inferInstanceAs
    (IsIso ((e.inv ≫ X.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding).stalkMap m'))
  let τ : ∀ m', X.toLocallyRingedSpace.presheaf.stalk (ψ.base m') ≃+*
      ConvergentPowerSeries (Fin n) ℂ := fun m' =>
    (@asIso _ _ _ _ (ψ.stalkMap m') (hiso m')).commRingCatIsoToRingEquiv.trans
      (ComplexLocalModel.stalkEquiv hV m').symm
  let g : ∀ m', ψ.base m' ∈ W → κ → ConvergentPowerSeries (Fin n) ℂ := fun m' hm' i =>
    τ m' (X.toLocallyRingedSpace.presheaf.germ W (ψ.base m') hm' (s i))
  have hspan : ∀ m' (hm' : ψ.base m' ∈ W), Ideal.span (Set.range (g m' hm')) =
      (Ideal.span (Set.range fun i =>
        X.toLocallyRingedSpace.presheaf.germ W (ψ.base m') hm' (s i))).map
        (τ m' : _ →+* ConvergentPowerSeries (Fin n) ℂ) := fun m' hm' => by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hdim : ∀ m' (hm' : ψ.base m' ∈ W),
      ringKrullDim (X.toLocallyRingedSpace.presheaf.stalk (ψ.base m') ⧸ Ideal.span (Set.range
        fun i => X.toLocallyRingedSpace.presheaf.germ W (ψ.base m') hm' (s i))) =
      ringKrullDim (ConvergentPowerSeries (Fin n) ℂ ⧸ Ideal.span (Set.range (g m' hm'))) :=
    fun m' hm' => ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ (τ m') (hspan m' hm'))
  -- Near each point `m'` over `W`, the zero set is the translate of the zero set of the series.
  let Zs : Set (Fin n → ℂ) := {z | ∃ hz : z ∈ V, ψ.base ⟨z, hz⟩ ∈ X.zeroSet s}
  have hZs : ∀ m' (hm' : ψ.base m' ∈ W), ∀ᶠ v in 𝓝 0,
      (m' : (ComplexLocalModel.ofOpen hV).A).1 + v ∈ Zs ↔
        v ∈ ConvergentPowerSeries.zeroSet (g m' hm') := by
    intro m' hm'
    have hg : ∀ i, g m' hm' i = (ComplexLocalModel.stalkEquiv hV m').symm
        ((ComplexLocalModel.ofOpen hV).toLocallyRingedSpace.presheaf.germ
          ((Opens.map ψ.base).obj W) m' hm' (ψ.c.app (op W) (s i))) := fun i => by
      change (ComplexLocalModel.stalkEquiv hV m').symm (ψ.stalkMap m' _) = _
      rw [LocallyRingedSpace.stalkMap_germ_apply]
    filter_upwards [ComplexLocalModel.eventually_sumAt_stalkEquiv_symm hV
      (W := (Opens.map ψ.base).obj W) hm' fun i => ψ.c.app (op W) (s i)]
      with v ⟨hvV, hvW, hvt⟩
    constructor
    · rintro ⟨hz, hzW, hzs⟩ i
      have h := ((ComplexLocalModel.ofOpen hV).germ_mem_maximalIdeal_iff ψ ⟨_, hz⟩ hzW
        (s i)).mp (hzs i)
      show sumAt (g m' hm' i : MvPowerSeries (Fin n) ℂ) v = 0
      rw [hg i, ← hvt i]
      exact h
    · intro hv0
      refine ⟨hvV, (mem_zeroSet_iff hvW).mpr fun i => ?_⟩
      refine ((ComplexLocalModel.ofOpen hV).germ_mem_maximalIdeal_iff ψ ⟨_, hvV⟩ hvW
        (s i)).mpr ?_
      rw [hvt i, ← hg i]
      exact hv0 i
  -- So the germ dimension of `Zs` at a point is the dimension of the zero set there.
  have hgd : ∀ m', ψ.base m' ∈ X.zeroSet s →
      ConvergentPowerSeries.germDimAt Zs (m' : (ComplexLocalModel.ofOpen hV).A).1 =
        X.analyticDimAt (X.zeroSet s) (ψ.base m') := by
    rintro m' ⟨hm', -⟩
    rw [ConvergentPowerSeries.germDimAt_eq_ringKrullDim (hZs m' hm'), ← hdim m' hm']
    unfold analyticDimAt
    rw [vanishingIdeal_zeroSet hm', ringKrullDim_quotient_radical]
  have hpg : (Ideal.span (Set.range (g m hxW))).IsPrime := by
    have := hp
    rw [hspan]
    exact Ideal.map_isPrime_of_equiv (τ m)
  have hdens :=
    ConvergentPowerSeries.eventually_mem_closure_germDimAt_of_eventually hpg (hZs m hxW)
  rw [← hdim m hxW] at hdens
  -- Transport the density from `ℂⁿ` to `X` along the open embedding `ψ`.
  have hval : ∀ a : (ComplexLocalModel.ofOpen hV).toLocallyRingedSpace, 𝓝 a =
      comap (fun b : (ComplexLocalModel.ofOpen hV).toLocallyRingedSpace =>
        (b : (ComplexLocalModel.ofOpen hV).A).1) (𝓝 (a : (ComplexLocalModel.ofOpen hV).A).1) :=
    fun a => nhds_subtype _ _
  rw [← hψ.map_nhds_eq, eventually_map, hval, eventually_comap]
  filter_upwards [hdens] with z hz a haz ha
  subst haz
  have h1 := hz ⟨a.2, ha⟩
  rw [mem_closure_iff_nhds]
  intro N hN
  have hN' : ∀ᶠ b in 𝓝 a, ψ.base b ∈ N := hψ.continuous.continuousAt.preimage_mem_nhds hN
  rw [hval, eventually_comap] at hN'
  obtain ⟨z', hz'N, ⟨hz'V, hz's⟩, hz'd⟩ := mem_closure_iff_nhds.mp h1 _ hN'
  exact ⟨ψ.base ⟨z', hz'V⟩, hz'N ⟨z', hz'V⟩ rfl, hz's, (hgd ⟨z', hz'V⟩ hz's).symm.trans hz'd⟩

end ReducedComplexSpace

end MinimalModel
