/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Kahler.ComplexManifold
import MinimalModel.Kahler.ComplexTorus

/-!
# The complex torus as a reduced complex space

This file makes the complex torus `Torus n = ℂⁿ / ℤ[i]ⁿ` of `MinimalModel/Kahler/ComplexTorus.lean` a complex manifold, and so a reduced complex space by `MinimalModel/Kahler/ComplexManifold.lean`. This is step P3c of the plan `docs/fidelity/S59-instance.md`.

* `ComplexTorus.localChart z`: a local inverse of the projection `proj n` near `z`, given by `isLocalHomeomorph_proj`. The charts of the torus are the inverses of these.
* `ComplexTorus.eventually_transition_eq_add`: near each point of its domain, a transition map between two charts is a translation by a vector of the lattice. The lattice is discrete (`eq_zero_of_mem_lattice`), so the difference `t y - y` of a transition map `t`, which is in the lattice and continuous, is locally constant.
* `ComplexTorus.isManifold`: the transition maps are holomorphic, so the torus is a complex manifold.
* `ComplexTorus.complexSpace n`: the torus as a reduced complex space.
* `ComplexTorus.complexSpace_dimAt`, `ComplexTorus.complexSpace_isNormal`: the torus has dimension `n` at each point and is normal, since each point is regular (step P5 of the plan).
-/

open Set Filter Topology

open scoped ContDiff Manifold

noncomputable section

namespace MinimalModel.ComplexTorus

variable {n : ℕ}

/-- A local inverse of the projection near `z`: an open partial homeomorphism from `ℂⁿ` to the torus that agrees with `proj n` and has `z` in its source. -/
def localChart (z : Fin n → ℂ) : OpenPartialHomeomorph (Fin n → ℂ) (Torus n) :=
  Classical.choose (isLocalHomeomorph_proj n z)

theorem mem_localChart_source (z : Fin n → ℂ) : z ∈ (localChart z).source :=
  (Classical.choose_spec (isLocalHomeomorph_proj n z)).1

theorem localChart_apply (z w : Fin n → ℂ) : localChart z w = proj n w :=
  congrFun (Classical.choose_spec (isLocalHomeomorph_proj n z)).2.symm w

/-- A point of `ℂⁿ` over a point of the torus. -/
def lift (p : Torus n) : Fin n → ℂ :=
  Quotient.out p

theorem proj_lift (p : Torus n) : proj n (lift p) = p :=
  Quotient.out_eq p

/-- The torus is a charted space on `ℂⁿ`. The chart at `p` is the inverse of the local inverse of the projection near a point over `p`. -/
instance chartedSpace : ChartedSpace (Fin n → ℂ) (Torus n) where
  atlas := range fun z => (localChart z).symm
  chartAt p := (localChart (lift p)).symm
  mem_chart_source p := by
    have h := (localChart (lift p)).map_source (mem_localChart_source (lift p))
    rw [localChart_apply, proj_lift] at h
    exact h
  chart_mem_atlas p := ⟨lift p, rfl⟩

/-- Near each point of its domain, a transition map between two charts of the torus is a translation by a vector of the lattice. -/
theorem eventually_transition_eq_add (z w : Fin n → ℂ) {x : Fin n → ℂ}
    (hx : x ∈ (localChart z ≫ₕ (localChart w).symm).source) :
    ∃ c : Fin n → ℂ, (localChart z ≫ₕ (localChart w).symm : (Fin n → ℂ) → Fin n → ℂ) =ᶠ[𝓝 x]
      fun y => y + c := by
  set t := localChart z ≫ₕ (localChart w).symm
  have hproj : ∀ y ∈ t.source, -y + t y ∈ lattice n := by
    intro y hy
    have hy' : y ∈ (localChart z).source ∩ localChart z ⁻¹' (localChart w).target := hy
    have h : localChart w (t y) = localChart z y := (localChart w).right_inv hy'.2
    rw [localChart_apply, localChart_apply] at h
    exact proj_eq_proj_iff.1 h.symm
  have hcont : ContinuousAt (fun y => -y + t y) x :=
    continuousAt_id.neg.add (t.continuousAt hx)
  have hnear : ∀ᶠ y in 𝓝 x, ‖(-y + t y) - (-x + t x)‖ < 1 :=
    (hcont.eventually_mem (Metric.ball_mem_nhds _ one_pos)).mono fun y hy => by
      rwa [Metric.mem_ball, dist_eq_norm] at hy
  refine ⟨-x + t x, ?_⟩
  filter_upwards [hnear, t.open_source.mem_nhds hx] with y hy hys
  have hmem : (-y + t y) - (-x + t x) ∈ lattice n :=
    (lattice n).sub_mem (hproj y hys) (hproj x hx)
  have h0 := eq_zero_of_mem_lattice hmem hy
  have : -y + t y = -x + t x := sub_eq_zero.1 h0
  calc t y = y + (-y + t y) := by abel
    _ = y + (-x + t x) := by rw [this]

/-- The transition maps of the torus are holomorphic, so the torus is a complex manifold. -/
instance isManifold : IsManifold 𝓘(ℂ, Fin n → ℂ) ω (Torus n) := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨z, rfl⟩ ⟨w, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, preimage_id,
    inter_univ, Function.id_comp, Function.comp_id, OpenPartialHomeomorph.symm_symm]
  intro x hx
  obtain ⟨c, hc⟩ := eventually_transition_eq_add z w hx
  exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq hc).contDiffWithinAt

variable (n)

/-- The complex torus `ℂⁿ / ℤ[i]ⁿ` as a reduced complex space. -/
def complexSpace : ReducedComplexSpace :=
  ComplexManifold.toReducedComplexSpace (m := n) (Torus n)

/-- The underlying topological space of `complexSpace n` is the torus. -/
theorem complexSpace_carrier : ((complexSpace n).toLocallyRingedSpace : Type) = Torus n :=
  rfl

/-- The underlying space of `complexSpace n` is compact. -/
instance compactSpace_complexSpace : CompactSpace (complexSpace n).toLocallyRingedSpace :=
  inferInstanceAs (CompactSpace (Torus n))

/-- Each point of the torus is a regular point. -/
theorem complexSpace_isRegularAt (x : (complexSpace n).toLocallyRingedSpace) :
    (complexSpace n).IsRegularAt x :=
  ComplexManifold.isRegularAt (m := n) (Torus n) x

/-- The torus `ℂⁿ / ℤ[i]ⁿ` has dimension `n` at each point. -/
theorem complexSpace_dimAt (x : (complexSpace n).toLocallyRingedSpace) :
    (complexSpace n).dimAt x = n :=
  ComplexManifold.dimAt (m := n) (Torus n) x

/-- The torus is normal. -/
theorem complexSpace_isNormal : (complexSpace n).IsNormal :=
  ComplexManifold.isNormal (m := n) (Torus n)

/-- The torus `ℂ³ / ℤ[i]³` has dimension three at each point, a hypothesis of S59 (`KahlerThreefoldMMP`). -/
theorem complexSpace_three_dimAt (x : (complexSpace 3).toLocallyRingedSpace) :
    (complexSpace 3).dimAt x = 3 := by
  exact_mod_cast complexSpace_dimAt 3 x

end MinimalModel.ComplexTorus
