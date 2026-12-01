/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.Flip

/-!
# Steps of the toric MMP of experiment E9 in the Lean toric code

Check F2 of spec 06.3 asks for instances of the definitions, and spec 13.4 asks that the runs of experiment E9 (the toric MMP with scaling) go through the Lean toric code. This file takes three fans of the run `2026-12-01-e9-toric-mmp-3-e4cbd74d` of the mmp repository (`lab/runs/2026-12-01-e9-toric-mmp-3-e4cbd74d/runs.json`, sha256 `3d2671f36ab8f05f67c4d12d7e8b488fa1b4c85fd3b5b7831e0ffb21fedfd367`, spec `lab/specs/e9-toric-mmp-3.yaml` with sha256 prefix `e4cbd74d`). E9 draws random projective simplicial toric 3-folds, the normal fans of random polytopes with heights `h_j`, and runs the K-MMP with scaling of the ample divisor `H = Σ h_j D_j`.

## What E9 records and what Lean checks

Each step of E9 contracts the class of a wall curve `C`. The class is the wall relation `Σ b_j v_j = 0` among the generators `v_j` of the rays of the two maximal cones of the wall, with `D_j · C = b_j`. So `K · C = -Σ b_j` and `H · C = Σ h_j b_j`. The threshold `t = (-K · C) / (H · C)` makes `K + tH` zero on `C`. The rays with `b_j < 0` form `α`, those with `b_j > 0` form `β`: `α` empty is a Mori fibre space with fibres of dimension `|β| - 1`, `|α| = 1` a divisorial contraction, and `|α| = 2` a flip of type `(2, 2)`.

In Lean the wall relation is a `Circuit` of `MinimalModel/Toric/Flip.lean`: lattice points `u_i` and a relation `a` of which each linear relation of the `u_i` is a multiple. For a wall of a simplicial fan this is the circuit `Fan.WallData.circuit` of `MinimalModel/Toric/FlipFan.lean`, and the degree of a divisor on the wall curve is `Σ aᵢ D(ρᵢ)` up to a positive factor (`Fan.WallData.degree_eq_sum`). The sets `α` and `β` are `Circuit.jMinus` and `Circuit.jPlus`. The fan `Circuit.fan` of the cones that miss an index of `β` is the part of the fan before the step around the wall, and `C.neg.fan`, the cones that miss an index of `α`, is the part after it (Reid 1983, Section 2). For each step the file proves:

* that the relation of E9 is a circuit, by `isCircuit_of_relation`: the relation holds, and the other vectors are linearly independent;
* the sets `J₋ = α` and `J₊ = β` and their sizes, so the type of the step;
* `Σ aᵢ = -K · C` and `Σ hᵢ aᵢ = H · C`, with the signs `K · C < 0` and `H · C > 0`, and `(K + tH) · C = 0` for the threshold `t` of E9;
* for a flip, that the two sides are simplicial fans with the same support, and that the maximal cones of E9 before and after the step are cones of `Circuit.fan` and of `C.neg.fan`;
* for a divisorial contraction, that the ray of `α` lies in the cone of the rays of `β`, so the step removes it;
* for a Mori fibre space, that `J₋` is empty and the cone of the rays contains a line. At the end of run 0 the model is the fan `Circuit.fan` of four rays, and Lean proves that it is a complete simplicial fan.

## What the file does not check

It does not build the whole fans of E9 as `Fan 3` with their walls. A model of run 0 has up to 8 maximal cones and 6 rays, and the fan axioms for its 27 cones in Lean are long. So the file does not prove `IsToricStep`, `Fan.IsExtremalRay` or `IsToricMoriFibreSpace` for the models of E9, nor the nefness of `K + tH` on the other walls, nor the projectivity of the bases. It checks the wall data of each step and the type of the step, in the local model of the flip of `MinimalModel/Toric/Flip.lean`. The only whole model is the last one of run 0, which is the fan of its circuit.

## The fans

* Run 0 (6 rays, Picard number 3): flip `(2, 2)`, divisorial `(1, 3)`, divisorial `(1, 3)`, Mori fibre space with fibre 3 and base 0. All four steps are here.
* Run 9, step 1: the divisorial contraction `(1, 2)`, whose exceptional divisor goes to a curve.
* Run 19, the end: a Mori fibre space with fibre 2 and base 1.

The indices of a circuit are `0, 1, …` in the order of the rays in the relation of E9. The docstring of each circuit gives the rays of E9.
-/

namespace MinimalModel.Toric.E9

open Finset

section Tools

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

/-- A relation `a` with `a k ≠ 0` is a circuit relation when the vectors other than `v k` are linearly independent: each relation `b` with `b k = 0` is zero. -/
theorem isCircuit_of_relation {v : ι → E} {a : ι → ℝ} (k : ι) (h0 : ∑ i, a i • v i = 0)
    (hk : a k ≠ 0) (hind : ∀ b : ι → ℝ, ∑ i, b i • v i = 0 → b k = 0 → ∀ i, b i = 0) :
    IsCircuit v a := by
  refine ⟨h0, fun b hb => ⟨b k / a k, ?_⟩⟩
  have hc : ∑ i, (b i - b k / a k * a i) • v i = 0 := by
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, h0, hb,
      smul_zero, sub_zero]
  have hck : b k - b k / a k * a k = 0 := by rw [div_mul_cancel₀ _ hk, sub_self]
  funext i
  have := hind (fun i => b i - b k / a k * a i) hc hck i
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith

/-- When a relation `a` has only positive coefficients, each combination of the `v i` is a nonnegative combination: add a large multiple of `a`. -/
theorem mem_indexCone_univ {v : ι → E} {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (h0 : ∑ i, a i • v i = 0) {x : E} {r : ι → ℝ} (hr : ∑ i, r i • v i = x) :
    x ∈ indexCone v Set.univ := by
  rw [mem_indexCone]
  refine ⟨fun i => r i + (∑ j, |r j| / a j) * a i, fun i => ?_,
    fun i hi => absurd (Set.mem_univ i) hi, ?_⟩
  · have h1 : |r i| / a i ≤ ∑ j, |r j| / a j :=
      Finset.single_le_sum (f := fun j => |r j| / a j)
        (fun j _ => div_nonneg (abs_nonneg _) (ha j).le) (Finset.mem_univ i)
    rw [div_le_iff₀ (ha i)] at h1
    have h2 := neg_abs_le (r i)
    show 0 ≤ r i + (∑ j, |r j| / a j) * a i
    linarith
  · simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, h0, smul_zero,
      add_zero, hr]

/-- A relation of lattice points, coordinate by coordinate. -/
theorem sum_mul_eq_zero {n : ℕ} {u : ι → Fin n → ℤ} {b : ι → ℝ}
    (hb : ∑ i, b i • toNR (u i) = 0) (j : Fin n) : ∑ i, b i * (u i j : ℝ) = 0 := by
  have := congrFun hb j
  simpa [Finset.sum_apply] using this

/-- A cone that contains a nonzero vector and its opposite is not strongly convex. -/
theorem not_isStronglyConvex {n : ℕ} {σ : PointedCone ℝ (NR n)} {x : NR n} (hx : x ∈ σ)
    (hnx : -x ∈ σ) (h : x ≠ 0) : ¬ IsStronglyConvex σ :=
  fun hσ => h (hσ x hx hnx)

end Tools

/-! ### Run 0, step 0: a flip of type `(2, 2)` -/

/-- The wall relation of step 0 of run 0: `-4 v₀ - 7 v₁ + 11 v₃ + 16 v₅ = 0`, for the rays `v₀ = (1, 0, 2)`, `v₁ = (-2, 3, -2)`, `v₃ = (2, -1, -2)` and `v₅ = (-2, 2, 1)` of E9. -/
noncomputable def run0Flip : Circuit (Fin 4) 3 where
  u := ![![1, 0, 2], ![-2, 3, -2], ![2, -1, -2], ![-2, 2, 1]]
  a := ![-4, -7, 11, 16]
  isCircuit := by
    refine isCircuit_of_relation 3 ?_ (by norm_num) fun b hb h3 i => ?_
    · funext j
      fin_cases j <;> simp [Fin.sum_univ_four] <;> norm_num
    · have e0 := sum_mul_eq_zero hb 0
      have e1 := sum_mul_eq_zero hb 1
      have e2 := sum_mul_eq_zero hb 2
      simp [Fin.sum_univ_four] at e0 e1 e2 h3
      fin_cases i <;> simp <;> linarith

/-- The heights `h₀, h₁, h₃, h₅` of the rays of the relation: `H = Σ h_j D_j`. -/
def run0FlipHeights : Fin 4 → ℝ := ![411, 365, 217, 459]

/-- The signs of the relation: `α = {v₀, v₁}` and `β = {v₃, v₅}`, as in E9. -/
theorem run0Flip_jMinus : run0Flip.jMinus = {0, 1} := by
  ext i
  fin_cases i <;> simp [Circuit.jMinus, run0Flip]

/-- The rays with a positive coefficient: `β = {v₃, v₅}`. -/
theorem run0Flip_jPlus : run0Flip.jPlus = {2, 3} := by
  ext i
  fin_cases i <;> simp [Circuit.jPlus, run0Flip]

/-- The type of the step is `(|α|, |β|) = (2, 2)`: a flip. -/
theorem run0Flip_type : run0Flip.jMinus.ncard = 2 ∧ run0Flip.jPlus.ncard = 2 := by
  rw [run0Flip_jMinus, run0Flip_jPlus]
  exact ⟨Set.ncard_pair (by decide), Set.ncard_pair (by decide)⟩

/-- The degrees: `-K · C = Σ aᵢ = 16`, `H · C = Σ hᵢ aᵢ = 5532`, and `K + tH` is zero on `C` for the threshold `t = 4/1383` of E9. -/
theorem run0Flip_degrees : ∑ i, run0Flip.a i = 16 ∧
    ∑ i, run0FlipHeights i * run0Flip.a i = 5532 ∧
    -∑ i, run0Flip.a i + 4 / 1383 * ∑ i, run0FlipHeights i * run0Flip.a i = 0 := by
  simp [Fin.sum_univ_four, run0Flip, run0FlipHeights]
  norm_num

/-- The two sides of the flip: the fan of the cones that miss an index of `β` and the fan of the cones that miss an index of `α` are simplicial fans with the same support. The first contains the maximal cones `{v₀, v₁, v₅}` and `{v₀, v₁, v₃}` of the first model of E9, the second the maximal cones `{v₁, v₃, v₅}` and `{v₀, v₃, v₅}` of the second model. -/
theorem run0Flip_flip : run0Flip.fan.IsSimplicialFan ∧ run0Flip.neg.fan.IsSimplicialFan ∧
    run0Flip.neg.fan.support = run0Flip.fan.support ∧
    run0Flip.cone {2}ᶜ ∈ run0Flip.fan.cones ∧ run0Flip.cone {3}ᶜ ∈ run0Flip.fan.cones ∧
    run0Flip.cone {0}ᶜ ∈ run0Flip.neg.fan.cones ∧
    run0Flip.cone {1}ᶜ ∈ run0Flip.neg.fan.cones := by
  have h2 : (2 : Fin 4) ∈ run0Flip.jPlus := by rw [run0Flip_jPlus]; simp
  have h3 : (3 : Fin 4) ∈ run0Flip.jPlus := by rw [run0Flip_jPlus]; simp
  have h0 : (0 : Fin 4) ∈ run0Flip.neg.jPlus := by rw [Circuit.jPlus_neg, run0Flip_jMinus]; simp
  have h1 : (1 : Fin 4) ∈ run0Flip.neg.jPlus := by rw [Circuit.jPlus_neg, run0Flip_jMinus]; simp
  exact ⟨run0Flip.isSimplicialFan_fan, run0Flip.isSimplicialFan_neg_fan,
    run0Flip.support_neg_fan (k₀ := 0) h2 (by rw [run0Flip_jMinus]; simp),
    ⟨_, 2, h2, by simp, rfl⟩, ⟨_, 3, h3, by simp, rfl⟩,
    ⟨_, 0, h0, by simp, rfl⟩, ⟨_, 1, h1, by simp, rfl⟩⟩

/-! ### Run 0, step 1: a divisorial contraction of type `(1, 3)` -/

/-- The wall relation of step 1 of run 0: `-3 v₁ + v₂ + 7 v₃ + 9 v₅ = 0`, for the rays `v₁ = (-2, 3, -2)`, `v₂ = (-2, -2, -1)`, `v₃ = (2, -1, -2)` and `v₅ = (-2, 2, 1)` of E9. -/
noncomputable def run0Div1 : Circuit (Fin 4) 3 where
  u := ![![-2, 3, -2], ![-2, -2, -1], ![2, -1, -2], ![-2, 2, 1]]
  a := ![-3, 1, 7, 9]
  isCircuit := by
    refine isCircuit_of_relation 0 ?_ (by norm_num) fun b hb h0 i => ?_
    · funext j
      fin_cases j <;> simp [Fin.sum_univ_four] <;> norm_num
    · have e0 := sum_mul_eq_zero hb 0
      have e1 := sum_mul_eq_zero hb 1
      have e2 := sum_mul_eq_zero hb 2
      simp [Fin.sum_univ_four] at e0 e1 e2 h0
      fin_cases i <;> simp <;> linarith

/-- The heights `h₁, h₂, h₃, h₅` of the rays of the relation. -/
def run0Div1Heights : Fin 4 → ℝ := ![365, 790, 217, 459]

/-- The signs: `α = {v₁}` and `β = {v₂, v₃, v₅}`. -/
theorem run0Div1_signs : run0Div1.jMinus = {0} ∧ run0Div1.jPlus = {1, 2, 3} := by
  constructor <;> ext i <;> fin_cases i <;> simp [Circuit.jMinus, Circuit.jPlus, run0Div1]

/-- The type of the step is `(1, 3)`: a divisorial contraction to a point. -/
theorem run0Div1_type : run0Div1.jMinus.ncard = 1 ∧ run0Div1.jPlus.ncard = 3 := by
  rw [run0Div1_signs.1, run0Div1_signs.2]
  refine ⟨Set.ncard_singleton _, ?_⟩
  rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]

/-- The degrees: `-K · C = 14`, `H · C = 5345`, and `K + tH` is zero on `C` for `t = 14/5345`. -/
theorem run0Div1_degrees : ∑ i, run0Div1.a i = 14 ∧
    ∑ i, run0Div1Heights i * run0Div1.a i = 5345 ∧
    -∑ i, run0Div1.a i + 14 / 5345 * ∑ i, run0Div1Heights i * run0Div1.a i = 0 := by
  simp [Fin.sum_univ_four, run0Div1, run0Div1Heights]
  norm_num

/-- The ray `v₁` of `α` is in the cone of the rays `v₂, v₃, v₅` of `β`: `3 v₁ = v₂ + 7 v₃ + 9 v₅`. So after the step the cone `{v₂, v₃, v₅}`, the one maximal cone of the side `C.neg.fan`, contains `v₁`, and the step removes the ray `v₁` (its divisor is contracted). -/
theorem run0Div1_mem : toNR (run0Div1.u 0) ∈ run0Div1.cone {0}ᶜ := by
  rw [Circuit.cone, mem_indexCone]
  refine ⟨![0, 1 / 3, 7 / 3, 3], fun i => by fin_cases i <;> norm_num, fun i hi => ?_, ?_⟩
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hi
    simp [hi]
  · funext j
    fin_cases j <;> simp [Fin.sum_univ_four, run0Div1] <;> norm_num

/-! ### Run 0, step 2: a divisorial contraction of type `(1, 3)` -/

/-- The wall relation of step 2 of run 0: `12 v₀ + 7 v₂ + 16 v₃ - 15 v₄ = 0`, for the rays `v₀ = (1, 0, 2)`, `v₂ = (-2, -2, -1)`, `v₃ = (2, -1, -2)` and `v₄ = (2, -2, -1)` of E9. -/
noncomputable def run0Div2 : Circuit (Fin 4) 3 where
  u := ![![1, 0, 2], ![-2, -2, -1], ![2, -1, -2], ![2, -2, -1]]
  a := ![12, 7, 16, -15]
  isCircuit := by
    refine isCircuit_of_relation 3 ?_ (by norm_num) fun b hb h3 i => ?_
    · funext j
      fin_cases j <;> simp [Fin.sum_univ_four] <;> norm_num
    · have e0 := sum_mul_eq_zero hb 0
      have e1 := sum_mul_eq_zero hb 1
      have e2 := sum_mul_eq_zero hb 2
      simp [Fin.sum_univ_four] at e0 e1 e2 h3
      fin_cases i <;> simp <;> linarith

/-- The heights `h₀, h₂, h₃, h₄` of the rays of the relation. -/
def run0Div2Heights : Fin 4 → ℝ := ![411, 790, 217, 375]

/-- The signs: `α = {v₄}` and `β = {v₀, v₂, v₃}`. -/
theorem run0Div2_signs : run0Div2.jMinus = {3} ∧ run0Div2.jPlus = {0, 1, 2} := by
  constructor <;> ext i <;> fin_cases i <;> simp [Circuit.jMinus, Circuit.jPlus, run0Div2]

/-- The type of the step is `(1, 3)`: a divisorial contraction to a point. -/
theorem run0Div2_type : run0Div2.jMinus.ncard = 1 ∧ run0Div2.jPlus.ncard = 3 := by
  rw [run0Div2_signs.1, run0Div2_signs.2]
  refine ⟨Set.ncard_singleton _, ?_⟩
  rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]

/-- The degrees: `-K · C = 20`, `H · C = 8309`, and `K + tH` is zero on `C` for `t = 20/8309`. -/
theorem run0Div2_degrees : ∑ i, run0Div2.a i = 20 ∧
    ∑ i, run0Div2Heights i * run0Div2.a i = 8309 ∧
    -∑ i, run0Div2.a i + 20 / 8309 * ∑ i, run0Div2Heights i * run0Div2.a i = 0 := by
  simp [Fin.sum_univ_four, run0Div2, run0Div2Heights]
  norm_num

/-- The ray `v₄` of `α` is in the cone of `v₀, v₂, v₃`: `15 v₄ = 12 v₀ + 7 v₂ + 16 v₃`. -/
theorem run0Div2_mem : toNR (run0Div2.u 3) ∈ run0Div2.cone {3}ᶜ := by
  rw [Circuit.cone, mem_indexCone]
  refine ⟨![12 / 15, 7 / 15, 16 / 15, 0], fun i => by fin_cases i <;> norm_num, fun i hi => ?_, ?_⟩
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hi
    simp [hi]
  · funext j
    fin_cases j <;> simp [Fin.sum_univ_four, run0Div2] <;> norm_num

/-! ### Run 0, the end: a Mori fibre space with fibre 3 and base 0 -/

/-- The relation of the last model of run 0: `12 v₀ + 7 v₂ + 16 v₃ + 15 v₅ = 0`, for the rays `v₀ = (1, 0, 2)`, `v₂ = (-2, -2, -1)`, `v₃ = (2, -1, -2)` and `v₅ = (-2, 2, 1)`. The model has these four rays and the four maximal cones of three of them. -/
noncomputable def run0End : Circuit (Fin 4) 3 where
  u := ![![1, 0, 2], ![-2, -2, -1], ![2, -1, -2], ![-2, 2, 1]]
  a := ![12, 7, 16, 15]
  isCircuit := by
    refine isCircuit_of_relation 3 ?_ (by norm_num) fun b hb h3 i => ?_
    · funext j
      fin_cases j <;> simp [Fin.sum_univ_four] <;> norm_num
    · have e0 := sum_mul_eq_zero hb 0
      have e1 := sum_mul_eq_zero hb 1
      have e2 := sum_mul_eq_zero hb 2
      simp [Fin.sum_univ_four] at e0 e1 e2 h3
      fin_cases i <;> simp <;> linarith

/-- The heights `h₀, h₂, h₃, h₅` of the rays of the relation. -/
def run0EndHeights : Fin 4 → ℝ := ![411, 790, 217, 459]

/-- All the coefficients are positive: `α` is empty and `β` has the four rays, so the end is a Mori fibre space with fibres of dimension `|β| - 1 = 3` over a point. -/
theorem run0End_signs : run0End.jMinus = ∅ ∧ run0End.jPlus = Set.univ := by
  constructor <;> ext i <;> fin_cases i <;> simp [Circuit.jMinus, Circuit.jPlus, run0End]

/-- The degrees: `-K · C = 50`, `H · C = 20819`, and `K + tH` is zero on `C` for `t = 50/20819`. -/
theorem run0End_degrees : ∑ i, run0End.a i = 50 ∧
    ∑ i, run0EndHeights i * run0End.a i = 20819 ∧
    -∑ i, run0End.a i + 50 / 20819 * ∑ i, run0EndHeights i * run0End.a i = 0 := by
  simp [Fin.sum_univ_four, run0End, run0EndHeights]
  norm_num

/-- Each vector of `ℝ³` is in the cone of the four rays. The coefficients on `v₀, v₂, v₃` are those of the inverse matrix, and a multiple of the relation makes them nonnegative. -/
theorem run0End_mem_cone (x : NR 3) : x ∈ run0End.cone Set.univ := by
  refine mem_indexCone_univ (a := run0End.a) (fun i => by fin_cases i <;> simp [run0End])
    run0End.isCircuit.1 (r := ![x 0 / 5 - 2 * x 1 / 5 + 2 * x 2 / 5,
      -2 * x 0 / 15 - 2 * x 1 / 5 + x 2 / 15, 4 * x 0 / 15 - x 1 / 5 - 2 * x 2 / 15, 0]) ?_
  funext j
  fin_cases j <;> simp [Fin.sum_univ_four, run0End] <;> ring

/-- The last model of run 0 is the fan of its circuit, and it is a complete simplicial fan: a fake weighted projective space, with Picard number one. -/
theorem run0End_fan : run0End.fan.IsComplete ∧ run0End.fan.IsSimplicialFan := by
  refine ⟨?_, run0End.isSimplicialFan_fan⟩
  have h0 : (0 : Fin 4) ∈ run0End.jPlus := by rw [run0End_signs.2]; trivial
  show run0End.fan.support = Set.univ
  rw [run0End.support_fan h0]
  exact Set.eq_univ_of_forall run0End_mem_cone

/-- The cone of the four rays contains a line, so the contraction of the class is to a point. -/
theorem run0End_not_isStronglyConvex : ¬ IsStronglyConvex (run0End.cone Set.univ) :=
  not_isStronglyConvex (run0End_mem_cone (Pi.single 0 1)) (run0End_mem_cone _)
    (fun h => by simpa using congrFun h 0)

/-! ### Run 9, step 1: a divisorial contraction of type `(1, 2)` -/

/-- The wall relation of step 1 of run 9: `-v₁ + 3 v₅ + 2 v₆ = 0`, for the rays `v₁ = (-2, -3, 0)`, `v₅ = (-2, -3, 2)` and `v₆ = (2, 3, -3)` of E9. The three rays lie in a plane. -/
noncomputable def run9Div : Circuit (Fin 3) 3 where
  u := ![![-2, -3, 0], ![-2, -3, 2], ![2, 3, -3]]
  a := ![-1, 3, 2]
  isCircuit := by
    refine isCircuit_of_relation 0 ?_ (by norm_num) fun b hb h0 i => ?_
    · funext j
      fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num
    · have e0 := sum_mul_eq_zero hb 0
      have e2 := sum_mul_eq_zero hb 2
      simp [Fin.sum_univ_three] at e0 e2 h0
      fin_cases i <;> simp <;> linarith

/-- The heights `h₁, h₅, h₆` of the rays of the relation. -/
def run9DivHeights : Fin 3 → ℝ := ![503, 127, 638]

/-- The signs: `α = {v₁}` and `β = {v₅, v₆}`. -/
theorem run9Div_signs : run9Div.jMinus = {0} ∧ run9Div.jPlus = {1, 2} := by
  constructor <;> ext i <;> fin_cases i <;> simp [Circuit.jMinus, Circuit.jPlus, run9Div]

/-- The type of the step is `(1, 2)`: a divisorial contraction to a curve. -/
theorem run9Div_type : run9Div.jMinus.ncard = 1 ∧ run9Div.jPlus.ncard = 2 := by
  rw [run9Div_signs.1, run9Div_signs.2]
  exact ⟨Set.ncard_singleton _, Set.ncard_pair (by decide)⟩

/-- The degrees: `-K · C = 4`, `H · C = 1154`, and `K + tH` is zero on `C` for `t = 2/577`. -/
theorem run9Div_degrees : ∑ i, run9Div.a i = 4 ∧
    ∑ i, run9DivHeights i * run9Div.a i = 1154 ∧
    -∑ i, run9Div.a i + 2 / 577 * ∑ i, run9DivHeights i * run9Div.a i = 0 := by
  simp [Fin.sum_univ_three, run9Div, run9DivHeights]
  norm_num

/-- The ray `v₁` of `α` is in the cone of `v₅, v₆`: `v₁ = 3 v₅ + 2 v₆`. -/
theorem run9Div_mem : toNR (run9Div.u 0) ∈ run9Div.cone {0}ᶜ := by
  rw [Circuit.cone, mem_indexCone]
  refine ⟨![0, 3, 2], fun i => by fin_cases i <;> norm_num, fun i hi => ?_, ?_⟩
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hi
    simp [hi]
  · funext j
    fin_cases j <;> simp [Fin.sum_univ_three, run9Div] <;> norm_num

/-! ### Run 19, the end: a Mori fibre space with fibre 2 and base 1 -/

/-- The relation of the end of run 19: `v₁ + v₃ + v₅ = 0`, for the rays `v₁ = (1, -3, 3)`, `v₃ = (1, 1, 0)` and `v₅ = (-2, 2, -3)` of E9. -/
noncomputable def run19End : Circuit (Fin 3) 3 where
  u := ![![1, -3, 3], ![1, 1, 0], ![-2, 2, -3]]
  a := ![1, 1, 1]
  isCircuit := by
    refine isCircuit_of_relation 0 ?_ (by norm_num) fun b hb h0 i => ?_
    · funext j
      fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num
    · have e0 := sum_mul_eq_zero hb 0
      have e2 := sum_mul_eq_zero hb 2
      simp [Fin.sum_univ_three] at e0 e2 h0
      fin_cases i <;> simp <;> linarith

/-- The heights `h₁, h₃, h₅` of the rays of the relation. -/
def run19EndHeights : Fin 3 → ℝ := ![579, 153, 216]

/-- All the coefficients are positive: `α` is empty and `β` has three rays, so the end is a Mori fibre space with fibres of dimension `|β| - 1 = 2`. -/
theorem run19End_signs : run19End.jMinus = ∅ ∧ run19End.jPlus = Set.univ := by
  constructor <;> ext i <;> fin_cases i <;> simp [Circuit.jMinus, Circuit.jPlus, run19End]

/-- The type of the end: `|β| = 3`, so fibres of dimension 2 over a curve. -/
theorem run19End_type : run19End.jPlus.ncard = 3 := by
  rw [run19End_signs.2, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The degrees: `-K · C = 3`, `H · C = 948`, and `K + tH` is zero on `C` for `t = 1/316`. -/
theorem run19End_degrees : ∑ i, run19End.a i = 3 ∧
    ∑ i, run19EndHeights i * run19End.a i = 948 ∧
    -∑ i, run19End.a i + 1 / 316 * ∑ i, run19EndHeights i * run19End.a i = 0 := by
  simp [Fin.sum_univ_three, run19End, run19EndHeights]
  norm_num

/-- The cone of the three rays contains the line of `v₁`, since `-v₁ = v₃ + v₅`: the contraction collapses the plane of the three rays, the fibre. -/
theorem run19End_not_isStronglyConvex : ¬ IsStronglyConvex (run19End.cone Set.univ) := by
  refine not_isStronglyConvex (x := toNR (run19End.u 0)) ?_ ?_ ?_
  · exact mem_indexCone_univ (a := run19End.a) (fun i => by fin_cases i <;> simp [run19End])
      run19End.isCircuit.1 (r := ![1, 0, 0]) (by simp [Fin.sum_univ_three])
  · refine mem_indexCone_univ (a := run19End.a) (fun i => by fin_cases i <;> simp [run19End])
      run19End.isCircuit.1 (r := ![0, 1, 1]) ?_
    funext j
    fin_cases j <;> simp [Fin.sum_univ_three, run19End] <;> norm_num
  · intro h
    have := congrFun h 0
    simp [run19End] at this

end MinimalModel.Toric.E9
