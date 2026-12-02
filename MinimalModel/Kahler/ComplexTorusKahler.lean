/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Kahler.ComplexTorusManifold
import MinimalModel.Kahler.KahlerSpace

/-!
# The complex torus is compact Kähler

This file shows that the complex torus `ℂⁿ / ℤ[i]ⁿ` of `MinimalModel/Kahler/ComplexTorusManifold.lean` is a compact Kähler space in the sense of `MinimalModel/Kahler/KahlerSpace.lean`. This is step P4 of the plan `docs/fidelity/S59-instance.md`.

The potential at a point `p` is `‖φ_p‖²` on the source of the chart `φ_p` at `p`, with the Euclidean norm (`flatPotential`). In a chart it is the flat potential, which is strictly plurisubharmonic. Near a point of the overlap of two charts at `p` and `q`, the change of charts is a translation `w ↦ w + c` by a vector of the lattice. So the difference of the two potentials is `‖w‖² - ‖w + c‖²` in the chart at `p`. The Levi form of `‖w‖²` is the same at each point, so this difference is pluriharmonic.

* `leviForm_comp_add_right`: the Levi form of a translate of `f` is the Levi form of `f` at the translated point.
* `leviForm_norm_sq_comp`: the Levi form of `‖L z‖²` is `4 ‖L v‖²` at each point.
* `pluriharmonicOn_sub_comp_add_right`, `pluriharmonicOn_flatPotential_sub`: if the Levi form of `f` does not depend on the point, then `f - f (· + c)` is pluriharmonic. This holds for the flat potential.
* `ComplexManifold.complexSpaceChart M x`: the chart at `x` of a complex manifold `M` as a chart of the reduced complex space `M`. Its coordinates are the values of the chart (`ComplexManifold.complexSpaceChart_coord`).
* `ComplexManifold.isLocalRestriction_of_chart`: to check `IsLocalRestriction` on an open set inside the source of one chart, it is enough to check it in that chart.
* `ComplexTorus.kahlerPotentials n`: the local potentials of the flat Kähler form of the torus.
* `ComplexTorus.isCompactKahler n`: the torus is compact Kähler.
-/

open Set Filter Topology TopologicalSpace CategoryTheory AlgebraicGeometry

open scoped ContDiff Manifold

noncomputable section

namespace MinimalModel

section Levi

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]

/-- The Levi form of a translate of `f` is the Levi form of `f` at the translated point. -/
theorem leviForm_comp_add_right (f : E → ℝ) (c x v : E) :
    leviForm (fun z => f (z + c)) x v = leviForm f (x + c) v := by
  have h : fderiv ℝ (fun z => f (z + c)) = fun z => fderiv ℝ f (z + c) :=
    funext fun _ => fderiv_comp_add_right c
  unfold leviForm
  rw [h, fderiv_comp_add_right (f := fderiv ℝ f) c]

/-- For a complex linear map `L` into a complex inner product space, the Levi form of `‖L z‖²` is `4 ‖L v‖²` at each point. -/
theorem leviForm_norm_sq_comp (L : E →L[ℂ] F) (x v : E) :
    leviForm (fun z => ‖L z‖ ^ 2) x v = 4 * ‖L v‖ ^ 2 := by
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  rw [leviForm_comp_clm L (f := fun z : F => ‖z‖ ^ 2) ((contDiff_norm_sq ℝ).contDiffAt),
    leviForm_norm_sq]

/-- If the Levi form of a `C^∞` function `f` is the same at each point, then `f - f (· + c)` is pluriharmonic on each open set. -/
theorem pluriharmonicOn_sub_comp_add_right {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hL : ∀ x y v, leviForm f x v = leviForm f y v) (c : E) {U : Set E} (hU : IsOpen U) :
    PluriharmonicOn (fun z => f z - f (z + c)) U := by
  have ht : ContDiff ℝ ∞ (fun z => f (z + c)) := hf.comp (contDiff_id.add contDiff_const)
  refine ⟨hU, (hf.sub ht).contDiffOn, fun x _ v => ?_⟩
  have h := leviForm_sub (f := f) (g := fun z => f (z + c)) (x := x)
    (hf.contDiffAt.of_le (by simp)) (ht.contDiffAt.of_le (by simp)) v
  rw [leviForm_comp_add_right, hL (x + c) x, sub_self] at h
  exact h

end Levi

/-- The flat potential is of class `C^∞`. -/
theorem contDiff_flatPotential (n : ℕ) : ContDiff ℝ ∞ (flatPotential n) :=
  contDiffOn_univ.1 (strictPlurisubharmonicOn_flatPotential n isOpen_univ).2.1

/-- The Levi form of the flat potential is the same at each point. -/
theorem leviForm_flatPotential (n : ℕ) (x y v : Fin n → ℂ) :
    leviForm (flatPotential n) x v = leviForm (flatPotential n) y v :=
  (leviForm_norm_sq_comp (EuclideanSpace.equiv (Fin n) ℂ).symm.toContinuousLinearMap x v).trans
    (leviForm_norm_sq_comp (EuclideanSpace.equiv (Fin n) ℂ).symm.toContinuousLinearMap y v).symm

/-- The difference `‖z‖² - ‖z + c‖²` of the flat potential and its translate is pluriharmonic on each open set. -/
theorem pluriharmonicOn_flatPotential_sub (n : ℕ) (c : Fin n → ℂ) {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) : PluriharmonicOn (fun z => flatPotential n z - flatPotential n (z + c)) U :=
  pluriharmonicOn_sub_comp_add_right (contDiff_flatPotential n) (leviForm_flatPotential n) c hU

namespace ComplexManifold

variable {m : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (Fin m → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin m → ℂ) ω M] [T2Space M]

omit [IsManifold 𝓘(ℂ, Fin m → ℂ) ω M] [T2Space M] in
/-- The isomorphism `contMDiffRestrictIso` sends a point of the open set to itself. -/
theorem contMDiffRestrictIso_hom_base_val (U : Opens M) (y : U) :
    ((contMDiffRestrictIso 𝓘(ℂ, Fin m → ℂ) ω U).hom.base y).1 = y.1 := by
  have h := congrArg (fun f => f.base y)
    (contMDiffRestrictIso_hom_comp (IM := 𝓘(ℂ, Fin m → ℂ)) (n := ω) U)
  exact h

/-- The chart at `x` of the complex manifold `M`, as a chart of the reduced complex space `M`. -/
def complexSpaceChart (x : M) : (toReducedComplexSpace (m := m) M).Chart where
  domain := chartSource (E := Fin m → ℂ) M x
  dim := m
  model := ComplexLocalModel.ofOpen (chartTarget (E := Fin m → ℂ) M x).isOpen
  iso := chartIso M x
  iso_comp := chartIso_hom_comp_structureMap M x

/-- The coordinates of a point in the chart `complexSpaceChart M x` are the values of the chart at `x`. -/
theorem complexSpaceChart_coord (x : M) (y : (complexSpaceChart M x).domain) :
    (complexSpaceChart M x).coord y = chartAt (Fin m → ℂ) x y.1 := by
  have h := contMDiffRestrictIso_hom_base_val (m := m) M (chartSource (E := Fin m → ℂ) M x) y
  change chartAt (Fin m → ℂ) x
    ((contMDiffRestrictIso 𝓘(ℂ, Fin m → ℂ) ω (chartSource (E := Fin m → ℂ) M x)).hom.base y).1 = _
  rw [h]

variable {M} in
/-- Let `W` be a set inside the source of the chart at `p`. To check `IsLocalRestriction` on `W`, it is enough to check it in the chart at `p`. -/
theorem isLocalRestriction_of_chart
    {P : (n : ℕ) → ((Fin n → ℂ) → ℝ) → Set (Fin n → ℂ) → Prop}
    {φ : (toReducedComplexSpace (m := m) M).toLocallyRingedSpace → ℝ}
    {W : Set (toReducedComplexSpace (m := m) M).toLocallyRingedSpace} (p : M)
    (hW : W ⊆ (chartAt (Fin m → ℂ) p).source)
    (h : ∀ x ∈ W, ∃ (V : Set (Fin m → ℂ)) (F : (Fin m → ℂ) → ℝ),
      chartAt (Fin m → ℂ) p x ∈ V ∧ P m F V ∧
        ∀ y ∈ W, chartAt (Fin m → ℂ) p y ∈ V → φ y = F (chartAt (Fin m → ℂ) p y)) :
    (toReducedComplexSpace (m := m) M).IsLocalRestriction P φ W := by
  intro x hx
  obtain ⟨V, F, hxV, hF, hφ⟩ := h x hx
  refine ⟨complexSpaceChart M p, hW hx, V, F, ?_, hF, fun y hy hyV => ?_⟩
  · rw [complexSpaceChart_coord]
    exact hxV
  · rw [complexSpaceChart_coord] at hyV ⊢
    exact hφ y.1 hy hyV

/-- The function `‖φ_p‖²` on the source of the chart `φ_p` at `p` is locally the restriction of a strictly plurisubharmonic function. -/
theorem isLocalRestriction_flatPotential (p : M) :
    (toReducedComplexSpace (m := m) M).IsLocalRestriction (fun _ => StrictPlurisubharmonicOn)
      (fun y => flatPotential m (chartAt (Fin m → ℂ) p y)) (chartAt (Fin m → ℂ) p).source :=
  isLocalRestriction_of_chart p subset_rfl fun _ hx =>
    ⟨(chartAt (Fin m → ℂ) p).target, flatPotential m, (chartAt (Fin m → ℂ) p).map_source hx,
      strictPlurisubharmonicOn_flatPotential m (chartAt (Fin m → ℂ) p).open_target,
      fun _ _ _ => rfl⟩

end ComplexManifold

namespace ComplexTorus

variable (n : ℕ)

/-- Let `p` and `q` be points of the torus. On the overlap of the sources of the charts at `p` and `q`, the difference of the potentials `‖φ_p‖²` and `‖φ_q‖²` is locally the restriction of a pluriharmonic function. Near each point the change of charts is a translation `w ↦ w + c`, so in the chart at `p` the difference is `‖w‖² - ‖w + c‖²`. -/
theorem isLocalRestriction_pluriharmonic (p q : Torus n) :
    (complexSpace n).IsLocalRestriction (fun _ => PluriharmonicOn)
      ((fun y => flatPotential n (chartAt (Fin n → ℂ) p y)) -
        fun y => flatPotential n (chartAt (Fin n → ℂ) q y))
      ((chartAt (Fin n → ℂ) p).source ∩ (chartAt (Fin n → ℂ) q).source) := by
  refine ComplexManifold.isLocalRestriction_of_chart (m := n) p inter_subset_left fun x hx => ?_
  have hx0 : localChart (lift p) (chartAt (Fin n → ℂ) p x) = x :=
    (chartAt (Fin n → ℂ) p).left_inv hx.1
  have hw0 :
      chartAt (Fin n → ℂ) p x ∈ (localChart (lift p) ≫ₕ (localChart (lift q)).symm).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨(chartAt (Fin n → ℂ) p).map_source hx.1, ?_⟩
    rw [mem_preimage, hx0]
    exact hx.2
  obtain ⟨c, hc⟩ := eventually_transition_eq_add (lift p) (lift q) hw0
  obtain ⟨V, hVsub, hVo, hw0V⟩ := mem_nhds_iff.1 hc
  refine ⟨V, fun w => flatPotential n w - flatPotential n (w + c), hw0V,
    pluriharmonicOn_flatPotential_sub n c hVo, fun y hy hyV => ?_⟩
  have key : chartAt (Fin n → ℂ) q y = chartAt (Fin n → ℂ) p y + c := by
    have h1 : (localChart (lift p) ≫ₕ (localChart (lift q)).symm) (chartAt (Fin n → ℂ) p y) =
        chartAt (Fin n → ℂ) p y + c := hVsub hyV
    rw [← h1]
    have h2 : localChart (lift p) (chartAt (Fin n → ℂ) p y) = y :=
      (chartAt (Fin n → ℂ) p).left_inv hy.1
    change _ = (localChart (lift q)).symm (localChart (lift p) (chartAt (Fin n → ℂ) p y))
    rw [h2]
    rfl
  change flatPotential n (chartAt (Fin n → ℂ) p y) - flatPotential n (chartAt (Fin n → ℂ) q y) = _
  rw [key]

/-- The flat Kähler form of the torus. The potential at `p` is `‖φ_p‖²` on the source of the chart `φ_p` at `p`. -/
def kahlerPotentials : (complexSpace n).KahlerPotentials where
  domain p := (chartAt (Fin n → ℂ) (M := Torus n) p).source
  isOpen_domain p := (chartAt (Fin n → ℂ) (M := Torus n) p).open_source
  mem_domain p := mem_chart_source (M := Torus n) (Fin n → ℂ) p
  potential p y := flatPotential n (chartAt (Fin n → ℂ) (M := Torus n) p y)
  strictPlurisubharmonic p := ComplexManifold.isLocalRestriction_flatPotential (m := n) (Torus n) p
  pluriharmonic p q := isLocalRestriction_pluriharmonic n p q

/-- The torus `ℂⁿ / ℤ[i]ⁿ` is Kähler. -/
theorem isKahler : (complexSpace n).IsKahler :=
  ⟨kahlerPotentials n⟩

/-- The torus `ℂⁿ / ℤ[i]ⁿ` is compact Kähler. For `n = 3` this is the hypothesis `IsCompactKahler` of S59 (`KahlerThreefoldMMP`). -/
theorem isCompactKahler : (complexSpace n).IsCompactKahler :=
  ⟨inferInstance, isKahler n⟩

end ComplexTorus

end MinimalModel
