/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import MinimalModel.ForMathlib.LeviForm

/-!
# Kähler manifolds by local potentials

This file is the smooth part of the vocabulary of route R9 (the Kähler setting). It gives complex manifolds with a Kähler form, and compact Kähler manifolds. It does not state S59 `KahlerThreefoldMMP` (Höring-Peternell). The models of S59 are singular normal `ℚ`-factorial Kähler spaces with terminal singularities, and Mathlib has no complex spaces with singularities yet. The node `kahler-form-def` of the map of tamnd/mmp gives the plan.

A complex manifold `M` modelled on a normed space `E` over `ℂ` is a manifold with `[ChartedSpace E M]` and `[IsManifold 𝓘(ℂ, E) ω M]`, so the changes of charts are holomorphic. Mathlib has no differential forms on manifolds yet. So this file gives a Kähler form by its local potentials, as in Höring-Peternell (Invent. Math. 203 (2016), Definition 2.2): a form `ω` is Kähler when each point has an open neighbourhood `U` and a strictly plurisubharmonic function `φ` of class `C^∞` on `U` with `ω = i ∂∂̄φ` on `U`. Two potentials of one form differ on the overlap of their domains by a pluriharmonic function, that is a function with `∂∂̄ = 0`.

* `KahlerPotentials E M` is a Kähler form on `M`, given by its local potentials. For each point `p` of `M`, it has an open neighbourhood `domain p` of `p` and a potential `potential p : M → ℝ`. In each chart the potential is strictly plurisubharmonic on its domain (`StrictPlurisubharmonicOn`), and in each chart the difference of two potentials is pluriharmonic on the overlap of their domains (`PluriharmonicOn`). The Levi form, which gives `i ∂∂̄`, is written with `fderiv` in `MinimalModel/ForMathlib/LeviForm.lean`.
* `KahlerPotentials.formAt` is the Kähler form in a chart: the Hermitian form of `i ∂∂̄φ` at a point of the chart, up to the factor `4`. It does not depend on the choice of the potential (`KahlerPotentials.formAt_eq`), and it is positive definite (`KahlerPotentials.formAt_pos`).
* `IsKahler E M`: the manifold `M` has a Kähler form.
* `IsCompactKahler E M`: the manifold `M` is compact, has a Kähler form, and `E` has finite dimension over `ℂ`.

The conditions of `KahlerPotentials` are asked in each chart of the atlas, not only in the chart at the point. The changes of charts are holomorphic, so the two forms of the condition are the same, but this file does not prove this.

Kähler forms on reduced complex spaces, which can have singularities, are in `MinimalModel/Kahler/KahlerSpace.lean`.
-/

open scoped ContDiff Manifold

noncomputable section

namespace MinimalModel

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]

/-- A Kähler form on the complex manifold `M`, given by its local potentials. Each point `p` has an open neighbourhood `domain p` and a potential `potential p`. In each chart, the potential is a strictly plurisubharmonic function of class `C^∞` on its domain, and the difference of two potentials is pluriharmonic on the overlap of their domains. The form is `i ∂∂̄ (potential p)` on `domain p`. -/
structure KahlerPotentials [IsManifold 𝓘(ℂ, E) ω M] where
  /-- The domain of the potential at `p`, an open neighbourhood of `p`. -/
  domain : M → Set M
  isOpen_domain : ∀ p, IsOpen (domain p)
  mem_domain : ∀ p, p ∈ domain p
  /-- The potential at `p`. Only its values on `domain p` matter. -/
  potential : M → M → ℝ
  /-- In the chart at `q`, the potential at `p` is strictly plurisubharmonic on its domain. -/
  strictPlurisubharmonicOn : ∀ p q, StrictPlurisubharmonicOn (potential p ∘ (extChartAt 𝓘(ℂ, E) q).symm)
    ((extChartAt 𝓘(ℂ, E) q).target ∩ (extChartAt 𝓘(ℂ, E) q).symm ⁻¹' domain p)
  /-- In the chart at `q`, two potentials differ by a pluriharmonic function on the overlap of their domains. -/
  pluriharmonicOn : ∀ p p' q, PluriharmonicOn ((potential p - potential p') ∘ (extChartAt 𝓘(ℂ, E) q).symm)
    ((extChartAt 𝓘(ℂ, E) q).target ∩ (extChartAt 𝓘(ℂ, E) q).symm ⁻¹' (domain p ∩ domain p'))

namespace KahlerPotentials

variable {E M} [IsManifold 𝓘(ℂ, E) ω M] (K : KahlerPotentials E M)

/-- The Kähler form in the chart at `q`, at the point `z` of the chart, on the vector `v`. It is the Levi form of the potential at the point `(extChartAt q).symm z`, so it is the Hermitian form of `i ∂∂̄φ` on `v`, up to the factor `4`. -/
def formAt (q : M) (z v : E) : ℝ :=
  leviForm (K.potential ((extChartAt 𝓘(ℂ, E) q).symm z) ∘ (extChartAt 𝓘(ℂ, E) q).symm) z v

/-- The Kähler form does not depend on the choice of the potential: in the chart at `q`, the Levi form of each potential whose domain contains the point is the same. -/
theorem formAt_eq {q : M} {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) q).target) {p : M}
    (hp : (extChartAt 𝓘(ℂ, E) q).symm z ∈ K.domain p) (v : E) :
    K.formAt q z v = leviForm (K.potential p ∘ (extChartAt 𝓘(ℂ, E) q).symm) z v := by
  set r := (extChartAt 𝓘(ℂ, E) q).symm z
  have hU := K.pluriharmonicOn r p q
  have hr := K.strictPlurisubharmonicOn r q
  have hp' := K.strictPlurisubharmonicOn p q
  have hmem : z ∈ (extChartAt 𝓘(ℂ, E) q).target ∩ (extChartAt 𝓘(ℂ, E) q).symm ⁻¹' (K.domain r ∩ K.domain p) :=
    ⟨hz, K.mem_domain r, hp⟩
  have hsub : (extChartAt 𝓘(ℂ, E) q).target ∩ (extChartAt 𝓘(ℂ, E) q).symm ⁻¹' (K.domain r ∩ K.domain p) ⊆
      (extChartAt 𝓘(ℂ, E) q).target ∩ (extChartAt 𝓘(ℂ, E) q).symm ⁻¹' K.domain r :=
    fun y hy => ⟨hy.1, hy.2.1⟩
  have hsub' : (extChartAt 𝓘(ℂ, E) q).target ∩ (extChartAt 𝓘(ℂ, E) q).symm ⁻¹' (K.domain r ∩ K.domain p) ⊆
      (extChartAt 𝓘(ℂ, E) q).target ∩ (extChartAt 𝓘(ℂ, E) q).symm ⁻¹' K.domain p :=
    fun y hy => ⟨hy.1, hy.2.2⟩
  exact PluriharmonicOn.leviForm_eq (f := K.potential r ∘ _) (g := K.potential p ∘ _) hU
    (hr.2.1.mono hsub) (hp'.2.1.mono hsub') hmem v

/-- The Kähler form is positive definite at each point of each chart. -/
theorem formAt_pos {q : M} {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) q).target) {v : E} (hv : v ≠ 0) :
    0 < K.formAt q z v :=
  (K.strictPlurisubharmonicOn ((extChartAt 𝓘(ℂ, E) q).symm z) q).2.2 z ⟨hz, K.mem_domain _⟩ v hv

end KahlerPotentials

/-- The complex manifold `M` is a Kähler manifold: it has a Kähler form. -/
def IsKahler [IsManifold 𝓘(ℂ, E) ω M] : Prop :=
  Nonempty (KahlerPotentials E M)

/-- The complex manifold `M` is a compact Kähler manifold: `E` has finite dimension over `ℂ`, `M` is compact, and `M` has a Kähler form. -/
structure IsCompactKahler [IsManifold 𝓘(ℂ, E) ω M] : Prop where
  finiteDimensional : FiniteDimensional ℂ E
  compactSpace : CompactSpace M
  isKahler : IsKahler E M

end MinimalModel
