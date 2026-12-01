/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import MinimalModel.Kahler.ComplexSpace
import MinimalModel.Kahler.Basic

/-!
# Kähler forms on reduced complex spaces

This file is the first part of layer 5 (Kähler forms) of the vocabulary of route R9 (the Kähler setting) on singular spaces. It extends the Kähler forms of `MinimalModel/Kahler/Basic.lean` from complex manifolds to the reduced complex spaces of `MinimalModel/Kahler/ComplexSpace.lean`. It does not state S59 `KahlerThreefoldMMP` (Höring-Peternell). The models of S59 are normal compact Kähler spaces of dimension three, so S59 needs this notion.

The definition follows Höring and Peternell, Minimal models for Kähler threefolds, Invent. Math. 203 (2016), Definition 2.2. A Kähler form on a reduced complex space `X` is given by local potentials. Each point has a neighbourhood that is isomorphic to a local model `A ⊆ U ⊆ ℂⁿ`. Near the point, the potential is the restriction to `A` of a strictly plurisubharmonic `C^∞` function on an open set of `ℂⁿ`. On the overlaps, two potentials differ by the restriction of a pluriharmonic function. The form `i ∂∂̄φ` does not depend on the potential, because `∂∂̄` is zero on pluriharmonic functions.

* `ReducedComplexSpace.Chart X`: an open set of `X` with an isomorphism over `ℂ` to a local model. `Chart.coord`: the coordinates in `ℂⁿ` of the points of the open set.
* `ReducedComplexSpace.IsLocalRestriction X P φ W`: near each point of `W`, in some chart, the function `φ` is the restriction of a function `F` on an open set `V` of `ℂⁿ` with the property `P n F V`.
* `ReducedComplexSpace.KahlerPotentials X`: a family of local potentials. The potential at `p` is a function on an open neighbourhood of `p`. It is locally the restriction of a strictly plurisubharmonic `C^∞` function. Two potentials differ by a function that is locally the restriction of a pluriharmonic function. The fields have the same shape as `MinimalModel.KahlerPotentials` for manifolds.
* `ReducedComplexSpace.IsKahler X`: `X` has a Kähler form. `ReducedComplexSpace.IsCompactKahler X`: `X` is compact and has a Kähler form.
* `KahlerPotentials.continuousOn_potential`: each potential is continuous on its domain.
* `flatPotential n`: the function `‖z‖² = ∑ |zᵢ|²` on `ℂⁿ`. In Mathlib the norm of `Fin n → ℂ` is the sup norm, so this file uses the Euclidean norm through `EuclideanSpace`. `strictPlurisubharmonicOn_flatPotential`: the flat potential is strictly plurisubharmonic.
* `ComplexLocalModel.flatKahlerPotentials`, `ComplexLocalModel.isKahler`: each local model `A ⊆ U ⊆ ℂⁿ` is Kähler, with the restriction of `‖z‖²` to `A` as the potential.

The comparison with the manifold version holds on each open set `s` of `ℂⁿ`:

* `isKahler_opens`: the open set `s` is a Kähler manifold in the sense of `MinimalModel.IsKahler`, with the flat potential.
* `KahlerPotentials.toComplexSpace`: a Kähler form on the manifold `s` gives a Kähler form on the reduced complex space `s`, with the same potentials (`KahlerPotentials.toComplexSpace_potential`).
* `isKahler_ofOpen_iff`: the reduced complex space `s` is Kähler if and only if the manifold `s` is Kähler.

The converse map, from the local potentials of the reduced complex space `s` to the potentials of the manifold `s`, is `ReducedComplexSpace.KahlerPotentials.toManifold` in `MinimalModel/Kahler/KahlerSpaceCharts.lean`. A potential of the space is strictly plurisubharmonic in some chart, and this chart can be any local model that is isomorphic to an open set of `s`. That file moves the condition to the identity chart. It shows that the charts of a local model are holomorphic, and it uses the chain rule for the Levi form under holomorphic maps (`leviForm_comp`).

The checks F2 and F3 are in `MinimalModel/Fidelity/KahlerSpaces.lean`.
-/

open Set TopologicalSpace CategoryTheory AlgebraicGeometry Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace MinimalModel

/-- The flat potential `‖z‖² = ∑ |zᵢ|²` on `ℂⁿ`, with the Euclidean norm. -/
def flatPotential (n : ℕ) (z : Fin n → ℂ) : ℝ :=
  ‖(EuclideanSpace.equiv (Fin n) ℂ).symm z‖ ^ 2

/-- The flat potential is the sum of the squares of the moduli of the coordinates. -/
theorem flatPotential_eq (n : ℕ) (z : Fin n → ℂ) : flatPotential n z = ∑ i, ‖z i‖ ^ 2 := by
  rw [flatPotential, EuclideanSpace.norm_sq_eq]
  rfl

/-- The flat potential is strictly plurisubharmonic on each open set of `ℂⁿ`. -/
theorem strictPlurisubharmonicOn_flatPotential (n : ℕ) {U : Set (Fin n → ℂ)} (hU : IsOpen U) :
    StrictPlurisubharmonicOn (flatPotential n) U :=
  strictPlurisubharmonicOn_norm_sq_comp (EuclideanSpace.equiv (Fin n) ℂ).symm.toContinuousLinearMap
    (EuclideanSpace.equiv (Fin n) ℂ).symm.injective hU

namespace ReducedComplexSpace

variable (X : ReducedComplexSpace)

/-- A chart of the reduced complex space `X`: an open set of `X` with an isomorphism over `ℂ` to a local model `A ⊆ U ⊆ ℂⁿ`. -/
structure Chart where
  /-- The open set of `X`. -/
  domain : Opens X.toLocallyRingedSpace
  /-- The dimension `n` of the ambient space `ℂⁿ` of the local model. -/
  dim : ℕ
  /-- The local model. -/
  model : ComplexLocalModel dim
  /-- The isomorphism of locally ringed spaces from the open set to the local model. -/
  iso : X.toLocallyRingedSpace.restrict domain.isOpenEmbedding ≅ model.toLocallyRingedSpace
  /-- The isomorphism is a map over `ℂ`. -/
  iso_comp : iso.hom ≫ model.structureMap =
    X.toLocallyRingedSpace.ofRestrict domain.isOpenEmbedding ≫ X.structureMap

namespace Chart

variable {X} (c : X.Chart)

/-- The coordinates in `ℂⁿ` of a point of the open set of the chart. -/
def coord (y : c.domain) : Fin c.dim → ℂ :=
  (c.iso.hom.base y).1

/-- The coordinates of a chart are continuous. -/
theorem continuous_coord : Continuous c.coord :=
  continuous_subtype_val.comp c.iso.hom.base.hom.continuous

end Chart

/-- Near each point of `W`, in some chart, the function `φ` is the restriction of a function `F` on an open set `V` of `ℂⁿ` with the property `P n F V`. The values are in a type `β`: `ℝ` for the potentials of a Kähler form, and `EReal` for the weights of a singular metric. More precisely, for each `x ∈ W` there is a chart `c` at `x`, a set `V` of `ℂⁿ` that contains the coordinates of `x`, and a function `F` on `ℂⁿ` with `P n F V`. For each point `y` of the chart in `W` with coordinates in `V`, the condition is `φ y = F (c.coord y)`. -/
def IsLocalRestriction {β : Type*} (P : (n : ℕ) → ((Fin n → ℂ) → β) → Set (Fin n → ℂ) → Prop)
    (φ : X.toLocallyRingedSpace → β) (W : Set X.toLocallyRingedSpace) : Prop :=
  ∀ x ∈ W, ∃ (c : X.Chart) (hx : x ∈ c.domain) (V : Set (Fin c.dim → ℂ)) (F : (Fin c.dim → ℂ) → β),
    c.coord ⟨x, hx⟩ ∈ V ∧ P c.dim F V ∧ ∀ y : c.domain, y.1 ∈ W → c.coord y ∈ V → φ y = F (c.coord y)

variable {X} in
/-- Let the property `P` ask for continuous functions on open sets. Then a function that is locally the restriction of such functions is continuous. -/
theorem IsLocalRestriction.continuousOn
    {P : (n : ℕ) → ((Fin n → ℂ) → ℝ) → Set (Fin n → ℂ) → Prop}
    (hP : ∀ n F V, P n F V → IsOpen V ∧ ContinuousOn F V) {φ : X.toLocallyRingedSpace → ℝ}
    {W : Set X.toLocallyRingedSpace} (h : X.IsLocalRestriction P φ W) : ContinuousOn φ W := by
  intro x hxW
  obtain ⟨c, hx, V, F, hxV, hF, hφ⟩ := h x hxW
  obtain ⟨hV, hFc⟩ := hP _ F V hF
  have hg : ContinuousAt (F ∘ c.coord) ⟨x, hx⟩ :=
    (hFc.continuousAt (hV.mem_nhds hxV)).comp c.continuous_coord.continuousAt
  have hN : c.coord ⁻¹' V ∈ 𝓝 (⟨x, hx⟩ : c.domain) := (hV.preimage c.continuous_coord).mem_nhds hxV
  have h1 : Tendsto (φ ∘ Subtype.val) (𝓝[Subtype.val ⁻¹' W] (⟨x, hx⟩ : c.domain)) (𝓝 (φ x)) := by
    rw [show φ x = (F ∘ c.coord) ⟨x, hx⟩ from hφ ⟨x, hx⟩ hxW hxV]
    refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN] with y hyW hyV
    exact (hφ y hyW hyV).symm
  have h2 : map Subtype.val (𝓝[Subtype.val ⁻¹' W] (⟨x, hx⟩ : c.domain)) = 𝓝[W] x := by
    rw [c.domain.isOpenEmbedding'.isInducing.map_nhdsWithin_eq, image_preimage_eq_inter_range,
      Subtype.range_coe]
    exact (nhdsWithin_restrict' _ (c.domain.isOpen.mem_nhds hx)).symm
  rw [ContinuousWithinAt, ← h2]
  exact tendsto_map'_iff.mpr h1

/-- A Kähler form on the reduced complex space `X`, given by local potentials as in Höring-Peternell, Definition 2.2. Each point `p` has an open neighbourhood `domain p` and a potential `potential p` on it. The potential is locally the restriction of a strictly plurisubharmonic `C^∞` function on an open set of `ℂⁿ`. On the overlap of two domains, the difference of the two potentials is locally the restriction of a pluriharmonic function. -/
structure KahlerPotentials where
  /-- The domain of the potential at `p`, an open neighbourhood of `p`. -/
  domain : X.toLocallyRingedSpace → Set X.toLocallyRingedSpace
  isOpen_domain : ∀ p, IsOpen (domain p)
  mem_domain : ∀ p, p ∈ domain p
  /-- The potential at `p`. Only its values on `domain p` matter. -/
  potential : X.toLocallyRingedSpace → X.toLocallyRingedSpace → ℝ
  /-- The potential at `p` is locally the restriction of a strictly plurisubharmonic `C^∞` function. -/
  strictPlurisubharmonic : ∀ p,
    X.IsLocalRestriction (fun _ => StrictPlurisubharmonicOn) (potential p) (domain p)
  /-- On the overlap of two domains, the difference of the two potentials is locally the restriction of a pluriharmonic function. -/
  pluriharmonic : ∀ p q,
    X.IsLocalRestriction (fun _ => PluriharmonicOn) (potential p - potential q) (domain p ∩ domain q)

/-- The reduced complex space `X` is Kähler: it has a Kähler form. -/
def IsKahler : Prop :=
  Nonempty X.KahlerPotentials

namespace KahlerPotentials

variable {X} (K : X.KahlerPotentials)

/-- Each potential of a Kähler form is continuous on its domain. -/
theorem continuousOn_potential (p : X.toLocallyRingedSpace) : ContinuousOn (K.potential p) (K.domain p) :=
  (K.strictPlurisubharmonic p).continuousOn fun _ _ _ hF => ⟨hF.1, hF.2.1.continuousOn⟩

end KahlerPotentials

/-- The reduced complex space `X` is compact Kähler: it is compact and it has a Kähler form. -/
structure IsCompactKahler : Prop where
  /-- The space `X` is compact. -/
  compactSpace : CompactSpace X.toLocallyRingedSpace
  /-- The space `X` has a Kähler form. -/
  isKahler : X.IsKahler

end ReducedComplexSpace

namespace ComplexLocalModel

variable {n : ℕ} (M : ComplexLocalModel n)

/-- The chart of a local model given by the whole model. -/
def topChart : M.toReducedComplexSpace.Chart where
  domain := ⊤
  dim := n
  model := M
  iso := M.toLocallyRingedSpace.restrictTopIso
  iso_comp := rfl

/-- The coordinates of a point in the chart `topChart` are its coordinates in `ℂⁿ`. -/
theorem topChart_coord (y : M.topChart.domain) : M.topChart.coord y = (y.1 : M.A).1 :=
  rfl

/-- To check `IsLocalRestriction` on a local model, it is enough to check it in the chart `topChart`. -/
theorem isLocalRestriction_topChart
    {P : (n : ℕ) → ((Fin n → ℂ) → ℝ) → Set (Fin n → ℂ) → Prop}
    {φ : M.toReducedComplexSpace.toLocallyRingedSpace → ℝ}
    {W : Set M.toReducedComplexSpace.toLocallyRingedSpace}
    (h : ∀ x ∈ W, ∃ (V : Set (Fin n → ℂ)) (F : (Fin n → ℂ) → ℝ),
      (x : M.A).1 ∈ V ∧ P n F V ∧ ∀ y ∈ W, (y : M.A).1 ∈ V → φ y = F (y : M.A).1) :
    M.toReducedComplexSpace.IsLocalRestriction P φ W := by
  intro x hx
  obtain ⟨V, F, hxV, hF, hφ⟩ := h x hx
  exact ⟨M.topChart, trivial, V, F, hxV, hF, fun y hy hyV => hφ y.1 hy hyV⟩

/-- The flat Kähler form on a local model `A ⊆ U ⊆ ℂⁿ`, with the one potential `‖z‖²` on all of `A`. -/
def flatKahlerPotentials : M.toReducedComplexSpace.KahlerPotentials where
  domain _ := univ
  isOpen_domain _ := isOpen_univ
  mem_domain _ := mem_univ _
  potential _ y := flatPotential n (y : M.A).1
  strictPlurisubharmonic _ := M.isLocalRestriction_topChart fun _ _ =>
    ⟨univ, flatPotential n, mem_univ _, strictPlurisubharmonicOn_flatPotential n isOpen_univ,
      fun _ _ _ => rfl⟩
  pluriharmonic _ _ := M.isLocalRestriction_topChart fun _ _ =>
    ⟨univ, fun _ => 0, mem_univ _, pluriharmonicOn_const 0 isOpen_univ, fun _ _ _ => sub_self _⟩

/-- Each local model is Kähler. -/
theorem isKahler : M.toReducedComplexSpace.IsKahler :=
  ⟨M.flatKahlerPotentials⟩

end ComplexLocalModel

section Opens

variable {n : ℕ} (s : Opens (Fin n → ℂ))

/-- On an open set of `ℂⁿ`, the extended chart at each point sends a point to itself. -/
theorem extChartAt_opens_apply (x y : s) : extChartAt 𝓘(ℂ, Fin n → ℂ) x y = y.1 := rfl

/-- On an open set of `ℂⁿ`, the source of the extended chart at each point is the whole set. -/
theorem extChartAt_opens_source (x : s) : (extChartAt 𝓘(ℂ, Fin n → ℂ) x).source = univ := by
  simp [Opens.chartAt_eq]

/-- On an open set of `ℂⁿ`, the inverse of the extended chart sends a point to itself. -/
theorem extChartAt_opens_symm_apply (x y : s) :
    (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm y.1 = y :=
  (extChartAt 𝓘(ℂ, Fin n → ℂ) x).left_inv (by rw [extChartAt_opens_source]; exact mem_univ _)

/-- On an open set of `ℂⁿ`, each point is in the target of the extended chart at each point. -/
theorem mem_extChartAt_opens_target (x y : s) : y.1 ∈ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).target :=
  (extChartAt 𝓘(ℂ, Fin n → ℂ) x).map_source (by rw [extChartAt_opens_source]; exact mem_univ _)

/-- On an open set `s` of `ℂⁿ`, the target of the extended chart at each point is `s`. -/
theorem extChartAt_opens_target (x : s) : (extChartAt 𝓘(ℂ, Fin n → ℂ) x).target = s := by
  ext z
  constructor
  · intro hz
    rw [← (extChartAt 𝓘(ℂ, Fin n → ℂ) x).right_inv hz]
    exact ((extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm z).2
  · intro hz
    exact mem_extChartAt_opens_target s x ⟨z, hz⟩

/-- The flat Kähler form on the manifold `s`, an open set of `ℂⁿ`, with the one potential `‖z‖²` on all of `s`. -/
def flatKahlerPotentialsOpens : KahlerPotentials (Fin n → ℂ) s where
  domain _ := univ
  isOpen_domain _ := isOpen_univ
  mem_domain _ := mem_univ _
  potential _ y := flatPotential n y.1
  strictPlurisubharmonicOn _ q := by
    have hU : IsOpen ((extChartAt 𝓘(ℂ, Fin n → ℂ) q).target ∩
        (extChartAt 𝓘(ℂ, Fin n → ℂ) q).symm ⁻¹' univ) := by
      rw [preimage_univ, inter_univ, extChartAt_opens_target]
      exact s.isOpen
    exact (strictPlurisubharmonicOn_flatPotential n hU).congr fun z hz =>
      congrArg (flatPotential n) ((extChartAt 𝓘(ℂ, Fin n → ℂ) q).right_inv hz.1)
  pluriharmonicOn _ _ q := by
    have hU : IsOpen ((extChartAt 𝓘(ℂ, Fin n → ℂ) q).target ∩
        (extChartAt 𝓘(ℂ, Fin n → ℂ) q).symm ⁻¹' (univ ∩ univ)) := by
      rw [inter_univ, preimage_univ, inter_univ, extChartAt_opens_target]
      exact s.isOpen
    exact (pluriharmonicOn_const 0 hU).congr fun _ _ => sub_self _

/-- An open set of `ℂⁿ` is a Kähler manifold. -/
theorem isKahler_opens : IsKahler (Fin n → ℂ) s :=
  ⟨flatKahlerPotentialsOpens s⟩

variable {s}

/-- Let `s` be an open set of `ℂⁿ`. A condition `P` in each extended chart of the manifold `s` gives the condition `IsLocalRestriction` on the reduced complex space `s`. -/
theorem isLocalRestriction_ofOpen {P : (n : ℕ) → ((Fin n → ℂ) → ℝ) → Set (Fin n → ℂ) → Prop}
    {φ : s → ℝ} {W : Set s}
    (h : ∀ x : s, P n (φ ∘ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm)
      ((extChartAt 𝓘(ℂ, Fin n → ℂ) x).target ∩ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm ⁻¹' W)) :
    (ComplexLocalModel.ofOpen s.isOpen).toReducedComplexSpace.IsLocalRestriction P φ W := by
  refine (ComplexLocalModel.ofOpen s.isOpen).isLocalRestriction_topChart fun x hx => ?_
  let x' : s := x
  refine ⟨(extChartAt 𝓘(ℂ, Fin n → ℂ) x').target ∩ (extChartAt 𝓘(ℂ, Fin n → ℂ) x').symm ⁻¹' W,
    φ ∘ (extChartAt 𝓘(ℂ, Fin n → ℂ) x').symm, ⟨mem_extChartAt_opens_target s x' x', ?_⟩, h x',
    fun y _ _ => ?_⟩
  · change (extChartAt 𝓘(ℂ, Fin n → ℂ) x').symm x'.1 ∈ W
    rw [extChartAt_opens_symm_apply]
    exact hx
  · let y' : s := y
    change φ y' = φ ((extChartAt 𝓘(ℂ, Fin n → ℂ) x').symm y'.1)
    rw [extChartAt_opens_symm_apply]

/-- A Kähler form on the manifold `s`, an open set of `ℂⁿ`, is a Kähler form on the reduced complex space `s`, with the same potentials. -/
def KahlerPotentials.toComplexSpace (K : KahlerPotentials (Fin n → ℂ) s) :
    (ComplexLocalModel.ofOpen s.isOpen).toReducedComplexSpace.KahlerPotentials where
  domain := K.domain
  isOpen_domain := K.isOpen_domain
  mem_domain := K.mem_domain
  potential := K.potential
  strictPlurisubharmonic p := isLocalRestriction_ofOpen (K.strictPlurisubharmonicOn p)
  pluriharmonic p q := isLocalRestriction_ofOpen (K.pluriharmonicOn p q)

/-- The map `KahlerPotentials.toComplexSpace` keeps the potentials. -/
theorem KahlerPotentials.toComplexSpace_potential (K : KahlerPotentials (Fin n → ℂ) s) :
    K.toComplexSpace.potential = K.potential :=
  rfl

/-- Let `s` be an open set of `ℂⁿ`. The reduced complex space `s` is Kähler if and only if the manifold `s` is Kähler. Both sides hold: the space by `ComplexLocalModel.isKahler` and the manifold by `isKahler_opens`. The map from the manifold side keeps the potentials. The map from the space side is `ReducedComplexSpace.KahlerPotentials.toManifold` in `MinimalModel/Kahler/KahlerSpaceCharts.lean`. -/
theorem isKahler_ofOpen_iff :
    (ComplexLocalModel.ofOpen s.isOpen).toReducedComplexSpace.IsKahler ↔ IsKahler (Fin n → ℂ) s :=
  ⟨fun _ => isKahler_opens s, fun ⟨K⟩ => ⟨K.toComplexSpace⟩⟩

end Opens

end MinimalModel
