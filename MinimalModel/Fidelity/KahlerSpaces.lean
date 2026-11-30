/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ComplexSpaces
import MinimalModel.Kahler.KahlerSpaceCharts

/-!
# Fidelity: Kähler forms on reduced complex spaces

Checks F2 and F3 of spec 06.3 for the Kähler forms on reduced complex spaces in `MinimalModel/Kahler/KahlerSpace.lean` and `MinimalModel/Kahler/KahlerSpaceCharts.lean`. This vocabulary does not state S59 `KahlerThreefoldMMP`, so these are checks of the vocabulary only.

* F2: the cusp `z₁² = z₀³` in `ℂ²` is Kähler (`cuspComplexSpace_isKahler`). Its potential is the restriction of `‖z‖² = |z₀|² + |z₁|²` (`cuspKahlerPotentials_potential`). The cusp is singular at the origin, so this is a Kähler form on a singular space.
* F2: the complex line is Kähler (`complexLineComplexSpace_isKahler`).
* F2 for compact Kähler spaces: the point `ℂ⁰` is a compact Kähler space (`pointComplexSpace_isCompactKahler`).
* F3: on the complex line, the potential at a point `o` is never the indicator function of `o` (`complexLineComplexSpace_potential_ne_indicator`). A potential is continuous on its domain, and the indicator function is not continuous at `o`. So the condition on the potentials is not vacuous.
* F3: on an open set `s` of `ℂⁿ` with `n > 0`, a potential is not constant on any nonempty open subset of its domain (`ReducedComplexSpace.KahlerPotentials.potential_not_const_ofOpen`). The condition asks for a strictly plurisubharmonic function in some chart, and the chart can embed the space in a larger `ℂᵐ`. The proof moves the condition to the identity chart with `ReducedComplexSpace.KahlerPotentials.toManifold` from `MinimalModel/Kahler/KahlerSpaceCharts.lean`. It uses that the charts of a local model are holomorphic and the chain rule for the Levi form. So on the complex line, a potential is never constant near a point (`complexLineComplexSpace_potential_not_const`).

For a general reduced complex space, the check F3 at a regular point of positive dimension is not done here. It needs that the charts of the space can be moved to the charts of an open set of `ℂⁿ` along the isomorphism at the point.
-/

open Set TopologicalSpace Filter
open scoped Topology Manifold

noncomputable section

namespace MinimalModel

/-- The flat Kähler form on the cusp, with the restriction of `‖z‖²` as the potential. -/
def cuspKahlerPotentials : cuspComplexSpace.KahlerPotentials :=
  cuspLocalModel.flatKahlerPotentials

/-- The potential of the flat Kähler form on the cusp is `|z₀|² + |z₁|²`. -/
theorem cuspKahlerPotentials_potential (p y : cuspComplexSpace.toLocallyRingedSpace) :
    cuspKahlerPotentials.potential p y = ‖(y : cuspLocalModel.A).1 0‖ ^ 2 + ‖(y : cuspLocalModel.A).1 1‖ ^ 2 := by
  change flatPotential 2 _ = _
  rw [flatPotential_eq, Fin.sum_univ_two]

/-- The cusp is Kähler. -/
theorem cuspComplexSpace_isKahler : cuspComplexSpace.IsKahler :=
  ⟨cuspKahlerPotentials⟩

/-- The complex line is Kähler. -/
theorem complexLineComplexSpace_isKahler : complexLineComplexSpace.IsKahler :=
  complexLineLocalModel.isKahler

/-- The point `ℂ⁰`, as a reduced complex space. -/
def pointComplexSpace : ReducedComplexSpace :=
  (ComplexLocalModel.ofOpen (isOpen_univ : IsOpen (univ : Set (Fin 0 → ℂ)))).toReducedComplexSpace

/-- The point `ℂ⁰` is a compact Kähler space. -/
theorem pointComplexSpace_isCompactKahler : pointComplexSpace.IsCompactKahler where
  compactSpace := by
    have : Finite pointComplexSpace.toLocallyRingedSpace :=
      inferInstanceAs (Finite (univ : Set (Fin 0 → ℂ)))
    exact Finite.compactSpace
  isKahler := ComplexLocalModel.isKahler _

/-- On the complex line, the potential at a point `o` is not the indicator function of `o`, because a potential is continuous on its domain. -/
theorem complexLineComplexSpace_potential_ne_indicator
    (K : complexLineComplexSpace.KahlerPotentials) (o : complexLineComplexSpace.toLocallyRingedSpace) :
    K.potential o ≠ ({o} : Set _).indicator 1 := by
  intro h
  have hc := K.continuousOn_potential o
  rw [h] at hc
  have hca := hc.continuousAt ((K.isOpen_domain o).mem_nhds (K.mem_domain o))
  have hmem : {o} ∈ 𝓝 o := by
    have := hca.preimage_mem_nhds (Ioi_mem_nhds (show (1 / 2 : ℝ) < ({o} : Set _).indicator 1 o by
      rw [indicator_of_mem (mem_singleton o)]
      norm_num))
    filter_upwards [this] with y hy
    by_contra hne
    rw [mem_preimage, mem_Ioi, indicator_of_notMem hne] at hy
    norm_num at hy
  let e : complexLineComplexSpace.toLocallyRingedSpace ≃ₜ (Fin 1 → ℂ) := Homeomorph.Set.univ _
  have ho : IsOpen ({e o} : Set (Fin 1 → ℂ)) := by
    rw [← image_singleton]
    exact e.isOpenMap _ (isOpen_iff_mem_nhds.mpr fun a ha => (mem_singleton_iff.mp ha) ▸ hmem)
  exact not_isOpen_singleton _ ho

/-- Let `s` be an open set of `ℂⁿ` with `n > 0`. A potential of a Kähler form on the reduced complex space `s` is not constant on any nonempty open subset of its domain. -/
theorem ReducedComplexSpace.KahlerPotentials.potential_not_const_ofOpen {n : ℕ} (hn : 0 < n)
    {s : Opens (Fin n → ℂ)}
    (K : (ComplexLocalModel.ofOpen s.isOpen).toReducedComplexSpace.KahlerPotentials)
    (p : s) {W : Set s} (hW : IsOpen W) (hWne : W.Nonempty) (hWp : W ⊆ K.domain p) (c : ℝ) :
    ¬ ∀ y ∈ W, K.potential p y = c := by
  intro h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨q, hq⟩ := hWne
  have hK := (K.toManifold.strictPlurisubharmonicOn p q).mono
    (isOpen_extChartAt_opens_inter q hW) (inter_subset_inter_right _ (preimage_mono hWp))
  have hne : ((extChartAt 𝓘(ℂ, Fin n → ℂ) q).target ∩
      (extChartAt 𝓘(ℂ, Fin n → ℂ) q).symm ⁻¹' W).Nonempty := by
    refine ⟨q.1, mem_extChartAt_opens_target s q q, ?_⟩
    rw [mem_preimage, extChartAt_opens_symm_apply]
    exact hq
  exact not_strictPlurisubharmonicOn_const c hne (hK.congr fun z hz => (h _ hz.2).symm)

/-- On the complex line, a potential of a Kähler form is not constant on any nonempty open subset of its domain. -/
theorem complexLineComplexSpace_potential_not_const (K : complexLineComplexSpace.KahlerPotentials)
    (p : complexLineComplexSpace.toLocallyRingedSpace) {W : Set complexLineComplexSpace.toLocallyRingedSpace}
    (hW : IsOpen W) (hWne : W.Nonempty) (hWp : W ⊆ K.domain p) (c : ℝ) :
    ¬ ∀ y ∈ W, K.potential p y = c :=
  ReducedComplexSpace.KahlerPotentials.potential_not_const_ofOpen (s := ⊤) one_pos K p hW hWne hWp c

end MinimalModel
