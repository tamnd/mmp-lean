/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.Termination
import MinimalModel.Toric.Trichotomy

/-!
# Toric flips, part 13: why a toric step needs a projective base

Up to part 13, the toric step `IsToricStep` of `MinimalModel/Toric/Program.lean` did not ask its base `G` to be projective. This file shows, on paper, that this mattered: with that step, the second conjunct of the pinned statement `MinimalModel.ToricMMP` (S39) fails for a step from a projective fan to a complete simplicial fan that is not projective. Part 14 adds the condition that `G` is projective. Now the step of the example below is not a toric step, because its base `Y` is not projective, and S39 holds (`MinimalModel.toricMMP` in `MinimalModel/Toric/MMP.lean`). The file stays as a remark on the condition. In Lean the file proves the obstruction that the counterexample uses (`Fan.WallData.degree_neg_of_isAmpleOver`), its consequences for steps and Mori fibre spaces, the arithmetic of the example (`TwistedFan`), and the form of S39 with an ample divisor on the last model (`toricMMP_of_isAmple`).

## The obstruction

Let `F` refine a set of cones `T` and let `-D` be ample over `T`. If a cone `τ` of `T` contains the two maximal cones `σ` and `σ'` of a wall, then the support function of `-D` is strictly convex at `σ` on `τ`, at the generator of `σ'` outside `σ`, so the degree of `D` on the wall is negative (`Fan.WallData.degree_neg_of_isAmpleOver`). So no cone of `T` contains the two cones of a wall on which `D` has a nonnegative degree. A step or a Mori fibre space needs a cone of `T` with two maximal cones of `F`: if each full-dimensional cone of `T` is a maximal cone of `F`, then each cone of `T` is in one of them, each divisor is a pullback, and the relative Picard number is zero. Such a cone `τ` is convex; when it contains two adjacent maximal cones, it contains their convex hull, and with a point `x` in its interior it contains each maximal cone of `F` that contains `x` (a cone of `F` meets the interior of `τ` only if it is in `τ`, since `τ` is a union of cones of `F`).

## The counterexample

Work in `N = ℤ³`. Let `a₁ = (-2, -2, 1)`, `a₂ = (4, -2, 1)`, `a₃ = (-2, 4, 1)`, `bᵢ = (aᵢ + (0, 0, 1)) / 2`, so `b₁ = (-1, -1, 1)`, `b₂ = (2, -1, 1)`, `b₃ = (-1, 2, 1)`, and `e = (0, 0, -1)`. The fan `Y` has the ten maximal cones `cone(b₁, b₂, b₃)` and, for `i` mod `3`, `cone(aᵢ, aᵢ₊₁, bᵢ₊₁)`, `cone(aᵢ, bᵢ₊₁, bᵢ)` and `cone(aᵢ, aᵢ₊₁, e)`. At height one the first seven cones are the twisted triangulation of the two homothetic triangles `a` and `b` (the "mother of all examples" of non-regular triangulations); the last three close the fan below. The linear map `(x, y, z) ↦ (-x - y, x, z)` of determinant one permutes `a₁ → a₂ → a₃` and `b₁ → b₂ → b₃` and fixes `e`, so it is an automorphism of `Y`. The fan `Y` is complete and simplicial.

The curves `Cᵢ` of the diagonal walls `cone(aᵢ, bᵢ₊₁)` have the wall relations `aᵢ₊₁ + 2 bᵢ - aᵢ - 2 bᵢ₊₁ = 0` (`TwistedFan.relation_diagonal`), and their classes add up to zero: `C₁ + C₂ + C₃ = 0` (`TwistedFan.diagonal_degree_sum`). So no divisor has positive degree on the three of them, and `Y` is not projective.

The fan `X` is the star subdivision of `Y` at `u = a₁ + b₂ = (0, -3, 2)`, the blow up of the curve `C₁`: it replaces `cone(a₁, a₂, b₂)` and `cone(a₁, b₂, b₁)` by `cone(a₂, b₂, u)`, `cone(a₁, a₂, u)`, `cone(b₁, b₂, u)` and `cone(a₁, b₁, u)`. It is complete and simplicial, and it is projective: `7 D_{a₁} + 3 D_{a₂} + 5 D_{a₃} + 16 D_e + D_u` has positive degree on its eighteen walls.

Let `D_X = -(D_{a₁} + D_{a₂} + D_{a₃})` on `X` and `D_Y = -(D_{a₁} + D_{a₂} + D_{a₃})` on `Y`. Without the condition that the base is projective, `IsToricStep ⟨X, D_X⟩ ⟨Y, D_Y⟩` holds with the base `G = Y`: `X` refines `Y`; the exceptional divisor `D_u` is not a pullback and each divisor is a multiple of it up to a pullback, so the relative Picard number is one; `-D_X` is ample over `Y`, since `D_X` has degree `-1` on the two walls `cone(a₂, u)` and `cone(b₁, u)` inside the two subdivided cones; `Y` is simplicial, refines itself and has its own rays; `D_Y` is ample over `Y` because the strict convexity on a maximal cone of `Y` inside itself is empty; and `D_Y` is the strict transform of `D_X`. The coefficients are rational.

At the last model `(Y, D_Y)` the trichotomy fails.
* `D_Y` is not nef: its degree is `-1` on the walls of `cone(b₁, b₂, b₃)` (and negative on the walls `cone(aᵢ, bᵢ)` and `cone(aᵢ, e)`). Its degree is `0` on the three diagonal walls and `1` on the walls `cone(aᵢ, aᵢ₊₁)`.
* No step and no Mori fibre space starts at `(Y, D_Y)`. Let `T` be the base, and `τ` a cone of `T` with two adjacent maximal cones of `Y`. By the obstruction, `D_Y` is negative on their wall, so the wall is a wall of `cone(b₁, b₂, b₃)`, a wall `cone(aᵢ, bᵢ)`, or a wall `cone(aᵢ, e)`. In the first two cases, by the symmetry, the convex hull of the two cones is `cone(a₁, b₂, b₃) ∋ b₁` or `cone(a₁, a₂, b₃) ∋ b₂`, and the point `bᵢ` is in its interior (the origin is inside the triangle `a₁ b₂ b₃`, resp. `a₁ a₂ b₃`, and `bᵢ` is between it and `aᵢ`). In the third case the hull of two cones `cone(aᵢ, aᵢ₊₁, e)` is `ℝ³`. In each case `τ` has a point `bᵢ` in its interior, so it contains the four maximal cones of `Y` at `bᵢ`, among them the two cones of the diagonal wall `cone(aᵢ₋₁, bᵢ)`, where `D_Y` has degree `0`. This contradicts the obstruction.

So with `F = X`, `D = D_X`, `m = 1`, `model 0 = ⟨X, D_X⟩` and `model 1 = ⟨Y, D_Y⟩`, the second conjunct of `MinimalModel.ToricMMP` would fail for the old step. The numbers were checked with exact arithmetic (the wall relations of `X` and `Y`, the ample divisor of `X`, the absence of an ample divisor of `Y` by linear programming, and the hulls above). The source of the gap: in the program of the sources (Reid 1983; Fujino and Sato 2004) one contracts an extremal ray of the cone of curves of a projective fan, and the base is projective. Here `X` is projective but the class of the fibres of `X → Y` does not span an extremal ray of the cone of curves of `X`, since the contraction of an extremal ray of a projective fan has a projective base (Reid 1983, Section 2), and `Y` is not projective. For complete fans that are not projective the cone of curves need not be strongly convex and the program can stop (Fujino, Notes on toric varieties from Mori theoretic viewpoint, Tohoku Math. J. 55 (2003); Fujino and Payne, Smooth complete toric threefolds with no nontrivial nef line bundles, Proc. Japan Acad. 81 (2005)).

So the step now asks its base to be projective. With that change each model is projective (`isProjectiveFan_of_steps`), and `toricMMP_of_isAmple` gives the rest.

## Main results

* `Fan.WallData.degree_neg_of_isAmpleOver`: if `-D` is ample over `T` and a cone of `T` contains the two cones of a wall, then `D` has negative degree on the wall.
* `IsToricStep.degree_neg_of_le`, `IsToricMoriFibreSpace.degree_neg_of_le`: the walls in a cone of the base of a step or a Mori fibre space have negative degree.
* `TwistedFan.relation_diagonal`, `TwistedFan.diagonal_degree_sum`: the arithmetic of the fan `Y` above.
* `toricMMP_of_isAmple`: S39 when each last model has an ample divisor.
-/

namespace MinimalModel.Toric

variable {n : ℕ}

namespace Fan

variable {F : Fan n}

/-- The degree of `-D` on a wall is minus the degree of `D`. -/
theorem WallData.degree_neg {σ σ' : PointedCone ℝ (NR n)} (W : F.WallData σ σ')
    (D : F.TDivisor ℝ) : W.degree (-D) = -W.degree D := by
  simp only [WallData.degree, Finsupp.coe_neg, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

/-- **The obstruction.** Let `-D` be ample over `T`, and let a cone `τ` of `T` contain the two cones `σ` and `σ'` of a wall, with `σ` maximal. Then the degree of `D` on the wall is negative: the support function of `-D` is strictly convex at `σ` on `τ`, at the generator of `σ'` outside `σ`. -/
theorem WallData.degree_neg_of_isAmpleOver {σ σ' : PointedCone ℝ (NR n)}
    (hσ : F.IsMaximalCone σ) (W : F.WallData σ σ') {T : Set (PointedCone ℝ (NR n))}
    {D : F.TDivisor ℝ} (hD : F.IsAmpleOver T (-D)) {τ : PointedCone ℝ (NR n)} (hτ : τ ∈ T)
    (hστ : σ ≤ τ) (hσ'τ : σ' ≤ τ) : W.degree D < 0 := by
  obtain ⟨φ, hφ, hstrict⟩ := hD
  obtain ⟨m, hm, hlt⟩ := hstrict τ hτ σ hσ hστ
  have h1 := W.degree_eq_sub hφ hm
  have hu : toNR (F.generator W.ray) ∈ τ := hσ'τ (W.ray_le (F.toNR_generator_mem W.ray))
  have h2 := hlt _ hu fun h => W.ray_not_le (le_of_generator_mem h)
  rw [W.degree_neg] at h1
  linarith

/-- **No cone of the base contains a wall of nonnegative degree.** If `-D` is ample over `T` and `D` has a nonnegative degree on the wall of `σ` and `σ'`, then no cone of `T` contains both. -/
theorem WallData.not_le_of_degree_nonneg {σ σ' : PointedCone ℝ (NR n)}
    (hσ : F.IsMaximalCone σ) (W : F.WallData σ σ') {T : Set (PointedCone ℝ (NR n))}
    {D : F.TDivisor ℝ} (hD : F.IsAmpleOver T (-D)) (h0 : 0 ≤ W.degree D)
    {τ : PointedCone ℝ (NR n)} (hτ : τ ∈ T) : ¬ (σ ≤ τ ∧ σ' ≤ τ) := fun h =>
  absurd (W.degree_neg_of_isAmpleOver hσ hD hτ h.1 h.2) (not_lt.mpr h0)

end Fan

/-- **The walls in a cone of the base of a step are negative.** For a toric step from `A`, each wall of `A.F` whose two cones are in one cone of the base has negative degree on `A.D`. -/
theorem IsToricStep.degree_neg_of_le {A B : ToricModel n} (h : IsToricStep A B) :
    ∃ G : Fan n, A.F.Refines G.cones ∧ A.F.HasRelPicardOne G.cones ∧
      ∀ (σ σ' : PointedCone ℝ (NR n)), A.F.IsMaximalCone σ → ∀ W : A.F.WallData σ σ',
        ∀ τ ∈ G.cones, σ ≤ τ → σ' ≤ τ → W.degree A.D < 0 := by
  obtain ⟨G, -, hAG, hrel, hamp, -⟩ := h
  exact ⟨G, hAG, hrel, fun _ _ hσ W _ hτ h1 h2 =>
    W.degree_neg_of_isAmpleOver hσ hamp hτ h1 h2⟩

/-- **The walls in a cone of the base of a Mori fibre space are negative.** -/
theorem IsToricMoriFibreSpace.degree_neg_of_le {A : ToricModel n}
    (h : IsToricMoriFibreSpace A) :
    ∃ T : Set (PointedCone ℝ (NR n)), A.F.Refines T ∧ A.F.HasRelPicardOne T ∧
      ∀ (σ σ' : PointedCone ℝ (NR n)), A.F.IsMaximalCone σ → ∀ W : A.F.WallData σ σ',
        ∀ τ ∈ T, σ ≤ τ → σ' ≤ τ → W.degree A.D < 0 := by
  obtain ⟨T, -, -, hAT, hrel, hamp⟩ := h
  exact ⟨T, hAT, hrel, fun _ _ hσ W _ hτ h1 h2 =>
    W.degree_neg_of_isAmpleOver hσ hamp hτ h1 h2⟩

/-! ### The arithmetic of the twisted fan -/

namespace TwistedFan

/-- The ray `a₁ = (-2, -2, 1)`. -/
def a₁ : Fin 3 → ℤ := ![-2, -2, 1]

/-- The ray `a₂ = (4, -2, 1)`. -/
def a₂ : Fin 3 → ℤ := ![4, -2, 1]

/-- The ray `a₃ = (-2, 4, 1)`. -/
def a₃ : Fin 3 → ℤ := ![-2, 4, 1]

/-- The ray `b₁ = (-1, -1, 1)`. -/
def b₁ : Fin 3 → ℤ := ![-1, -1, 1]

/-- The ray `b₂ = (2, -1, 1)`. -/
def b₂ : Fin 3 → ℤ := ![2, -1, 1]

/-- The ray `b₃ = (-1, 2, 1)`. -/
def b₃ : Fin 3 → ℤ := ![-1, 2, 1]

/-- The ray `u = a₁ + b₂ = (0, -3, 2)` of the blow up of the curve of `cone(a₁, b₂)`. -/
def u : Fin 3 → ℤ := ![0, -3, 2]

/-- The new ray is the sum `a₁ + b₂`. -/
theorem u_eq : u = a₁ + b₂ := by
  decide

/-- **The wall relations of the three diagonal walls** `cone(aᵢ, bᵢ₊₁)`: `aᵢ₊₁ + 2 bᵢ = aᵢ + 2 bᵢ₊₁`. -/
theorem relation_diagonal :
    a₂ + b₁ + b₁ = a₁ + b₂ + b₂ ∧ a₃ + b₂ + b₂ = a₂ + b₃ + b₃ ∧
      a₁ + b₃ + b₃ = a₃ + b₁ + b₁ := by
  decide

/-- **The three diagonal curves add up to zero.** By the wall relations, the degree of a divisor with coefficients `d` on the curve of `cone(aᵢ, bᵢ₊₁)` is `d(aᵢ₊₁) + 2 d(bᵢ) - d(aᵢ) - 2 d(bᵢ₊₁)` up to a positive factor, and the three degrees add up to zero. So no divisor of the twisted fan is ample. -/
theorem diagonal_degree_sum (da₁ da₂ da₃ db₁ db₂ db₃ : ℝ) :
    (da₂ + 2 * db₁ - da₁ - 2 * db₂) + (da₃ + 2 * db₂ - da₂ - 2 * db₃) +
      (da₁ + 2 * db₃ - da₃ - 2 * db₁) = 0 := by
  ring

/-- No choice of coefficients has a positive degree on the three diagonal curves. -/
theorem not_forall_diagonal_degree_pos (da₁ da₂ da₃ db₁ db₂ db₃ : ℝ) :
    ¬ (0 < da₂ + 2 * db₁ - da₁ - 2 * db₂ ∧ 0 < da₃ + 2 * db₂ - da₂ - 2 * db₃ ∧
      0 < da₁ + 2 * db₃ - da₃ - 2 * db₁) := by
  rintro ⟨h1, h2, h3⟩
  linarith

end TwistedFan

/-! ### The strongest form of S39 given by parts 11 and 12 -/

/-- **S39 with projective last models.** The statement of `MinimalModel.ToricMMP`, with the extra hypothesis in the second conjunct that the fan of the last model has an ample divisor. The first conjunct is `toricMMP_not_exists_infinite`, and the second is `toricMMP_trichotomy`. The extra hypothesis holds for each program from a projective fan (`isProjectiveFan_of_steps`), so `MinimalModel.toricMMP` drops it. -/
theorem toricMMP_of_isAmple :
    ∀ (n : ℕ) (F : Fan n), F.IsSimplicialFan → F.IsProjectiveFan →
      ∀ D : F.TDivisor ℝ, (∀ ρ, D ρ ∈ Set.range ((↑) : ℚ → ℝ)) →
        (¬ ∃ model : ℕ → ToricModel n, model 0 = ⟨F, D⟩ ∧
            ∀ i, IsToricStep (model i) (model (i + 1))) ∧
        ∀ (m : ℕ) (model : ℕ → ToricModel n), model 0 = ⟨F, D⟩ →
          (∀ i < m, IsToricStep (model i) (model (i + 1))) →
          (∃ H : (model m).F.TDivisor ℝ, (model m).F.IsAmple H) →
          (model m).F.IsNef (model m).D ∨ IsToricMoriFibreSpace (model m) ∨
            ∃ B, IsToricStep (model m) B :=
  fun n F hs hP D hD => ⟨toricMMP_not_exists_infinite n F hs hP D hD,
    fun m model h0 hsteps hp => toricMMP_trichotomy hP.1 hs m model h0 hsteps hp⟩

end MinimalModel.Toric
