/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import MinimalModel.Kahler.Basic

/-!
# Fidelity: Kähler manifolds by local potentials

Checks F2 and F3 of spec 06.3 for the smooth part of the vocabulary of route R9 in `MinimalModel/Kahler/Basic.lean`. This vocabulary does not state S59 `KahlerThreefoldMMP`, so these are checks of the vocabulary only.

* F2: a complex inner product space `F` is a Kähler manifold with the flat potential `‖z‖²` on all of `F` (`flatKahlerPotentials`). Its Kähler form is `4 ‖v‖²` in each chart (`flatKahlerPotentials_formAt`), the Hermitian form of `i ∂∂̄ ‖z‖²` up to the factor `4`. So `ℂⁿ` is a Kähler manifold (`isKahler_euclideanSpace`).
* F2 for compact Kähler manifolds: the point `ℂ⁰` is a compact Kähler manifold of dimension zero (`isCompactKahler_point`). This is the only compact model here. Mathlib has no complex manifold structure on a compact manifold of positive dimension yet, such as a complex torus or the projective line.
* F3: when `E` is not zero, a potential of a Kähler form is never a constant function (`KahlerPotentials.potential_ne_const`). So the positivity in `KahlerPotentials` is not vacuous.
-/

open scoped ContDiff Manifold

noncomputable section

namespace MinimalModel

section Flat

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The flat Kähler form on a complex inner product space `F`, with the one potential `‖z‖²` on all of `F`. -/
def flatKahlerPotentials : KahlerPotentials F F where
  domain _ := Set.univ
  isOpen_domain _ := isOpen_univ
  mem_domain _ := Set.mem_univ _
  potential _ z := ‖z‖ ^ 2
  strictPlurisubharmonicOn p q := by
    rw [extChartAt_model_space_eq_id]
    exact strictPlurisubharmonicOn_norm_sq (isOpen_univ.inter isOpen_univ)
  pluriharmonicOn p p' q := by
    rw [extChartAt_model_space_eq_id]
    convert pluriharmonicOn_const (E := F) 0 (isOpen_univ.inter isOpen_univ) using 1 <;> ext z <;> simp

/-- The flat Kähler form is `4 ‖v‖²` in each chart. -/
theorem flatKahlerPotentials_formAt (q z v : F) : (flatKahlerPotentials F).formAt q z v = 4 * ‖v‖ ^ 2 := by
  rw [KahlerPotentials.formAt, extChartAt_model_space_eq_id]
  exact leviForm_norm_sq z v

/-- A complex inner product space is a Kähler manifold. -/
theorem isKahler_of_innerProductSpace : IsKahler F F :=
  ⟨flatKahlerPotentials F⟩

end Flat

/-- The space `ℂⁿ` is a Kähler manifold. -/
theorem isKahler_euclideanSpace (n : ℕ) : IsKahler (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)) :=
  isKahler_of_innerProductSpace _

/-- The point `ℂ⁰` is a compact Kähler manifold of dimension zero. -/
theorem isCompactKahler_point : IsCompactKahler (EuclideanSpace ℂ (Fin 0)) (EuclideanSpace ℂ (Fin 0)) where
  finiteDimensional := inferInstance
  compactSpace := Finite.compactSpace
  isKahler := isKahler_euclideanSpace 0

namespace KahlerPotentials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]

/-- When `E` is not zero, a potential of a Kähler form is not a constant function. -/
theorem potential_ne_const [Nontrivial E] (K : KahlerPotentials E M) (p : M) (c : ℝ) :
    K.potential p ≠ fun _ => c := by
  intro h
  have hK := K.strictPlurisubharmonicOn p p
  rw [h] at hK
  refine not_strictPlurisubharmonicOn_const (E := E) c ?_ hK
  exact ⟨extChartAt 𝓘(ℂ, E) p p, mem_extChartAt_target p, by simpa using K.mem_domain p⟩

end KahlerPotentials

end MinimalModel
