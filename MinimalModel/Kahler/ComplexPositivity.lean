/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.Plurisubharmonic
import MinimalModel.Kahler.ComplexTerminal
import MinimalModel.Kahler.KahlerSpace

/-!
# Pseudoeffective, nef and relatively ample line bundles on a reduced complex space

This file is layer 6 (positivity) of the vocabulary of route R9 (the Kähler setting). It gives the positivity of line bundles on the reduced complex spaces of `MinimalModel/Kahler/ComplexSpace.lean` by hermitian metrics, as in Höring-Peternell, Minimal models for Kähler threefolds, Invent. Math. 203 (2016), Section 3. It does not state S59 `KahlerThreefoldMMP` (Höring-Peternell).

A hermitian metric on a line bundle `L` is given by its weights. Let `e x` be the frame of `L` over the open set `L.U x`. The weight of the metric on `L.U x` is the function `φ x` with `|e x|² = exp (-φ x)`. On `L.U x ∩ L.U y` the frames satisfy `e y = g x y • e x`, so `φ y = φ x - log |g x y|²`. The curvature current of the metric is `i ∂∂̄ φ x` on `L.U x`. The weights of a singular metric take values in `[-∞, ∞)`. On a reduced complex space, a function is plurisubharmonic when, near each point and in some chart, it is the restriction of a plurisubharmonic function on an open set of `ℂⁿ` (`ReducedComplexSpace.IsLocalRestriction`).

* `LineBundle.inv L`: the dual line bundle `L⁻¹`, with the transition units `(g x y)⁻¹`.
* `LineBundle.IsMetricWeights L φ`, `LineBundle.IsSingularMetricWeights L φ`: the functions `φ x`, with values in `ℝ` or in `EReal`, are the weights of a metric on `L`.
* `LineBundle.PositiveSingularMetric L`: a singular metric whose weights are plurisubharmonic and are not `-∞` on any nonempty open set, so its curvature current is a closed positive current. `LineBundle.IsPseudoeffective L`: `L` has such a metric. On a compact Kähler space, this says that the class `c₁(L)` is pseudoeffective (Höring-Peternell, Definition 3.6; Demailly, Singular hermitian metrics on positive line bundles).
* `LineBundle.IsNef L`: for a Kähler form `ω` and for each `ε > 0`, `L` has a smooth metric whose curvature is at least `-ε ω`. Its weights `φ x` are such that `φ x + ε ψ` is plurisubharmonic, for each local potential `ψ` of `ω`. This is Höring-Peternell, Definition 3.10, for the class `c₁(L)` (after Demailly, Peternell and Schneider).
* `LineBundle.IsRelAmple f L`: the line bundle `L` on `Y` is ample relative to the map `f : Y → X`. Near each point of `X` there is a strictly plurisubharmonic function `ψ` on an open set `V`, and `L` has a smooth metric whose weights `φ y` make `φ y + ψ ∘ f` strictly plurisubharmonic over `V`. So the curvature of `L` plus the pull-back of a Kähler form of `V` is positive. For a proper map, this is the relative form of Grauert's criterion of ampleness.
* `ReducedComplexSpace.IsCanonicalPseudoeffective X`, `ReducedComplexSpace.IsCanonicalNef X`: for some `m > 0` and some data `T : CanonicalPowerFrame X m`, the line bundle `ω_X^{[m]}` of `T` is pseudoeffective or nef. So the `ℚ`-line bundle `K_X` is pseudoeffective or nef.

On a normal space, two line bundles that agree on the regular locus are isomorphic, and the positivity of `L` and of `L ^ k` with `k > 0` are the same. So `IsCanonicalNef` and `IsCanonicalPseudoeffective` do not depend on the choice of `m` and `T`. On a compact space, `IsNef` does not depend on the choice of `ω`. This file does not prove these facts.

The checks F2 and F3 are in `MinimalModel/Fidelity/ComplexPositivity.lean`.
-/

open CategoryTheory Opposite TopologicalSpace

noncomputable section

namespace MinimalModel

namespace ReducedComplexSpace

/-- The inverse units satisfy the cocycle condition when the units do. -/
theorem inv_cocycle {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (r₁ : A →+* D) (r₂ : B →+* D) (r₃ : C →+* D) (a : Aˣ) (b : Bˣ) (c : Cˣ)
    (h : r₁ a * r₂ b = r₃ c) : r₁ ↑a⁻¹ * r₂ ↑b⁻¹ = r₃ ↑c⁻¹ := by
  have ha : r₁ ↑a⁻¹ * r₁ ↑a = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  have hb : r₂ ↑b⁻¹ * r₂ ↑b = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  have hc : r₃ ↑c * r₃ ↑c⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  calc r₁ ↑a⁻¹ * r₂ ↑b⁻¹ = r₁ ↑a⁻¹ * r₂ ↑b⁻¹ * (r₃ ↑c * r₃ ↑c⁻¹) := by rw [hc, mul_one]
    _ = (r₁ ↑a⁻¹ * r₁ ↑a) * (r₂ ↑b⁻¹ * r₂ ↑b) * r₃ ↑c⁻¹ := by rw [← h]; ring
    _ = r₃ ↑c⁻¹ := by rw [ha, hb, one_mul, one_mul]

namespace LineBundle

variable {X : ReducedComplexSpace} {W : Opens X.toLocallyRingedSpace} (L : X.LineBundle W)

/-- The dual line bundle `L⁻¹`: the frames are the dual frames, and the transition units are `(g x y)⁻¹`. -/
def inv : X.LineBundle W where
  U := L.U
  mem := L.mem
  le := L.le
  g x y := (L.g x y)⁻¹
  cocycle x y z := inv_cocycle _ _ _ _ _ _ (L.cocycle x y z)

@[simp]
theorem inv_g (x y : W) : L.inv.g x y = (L.g x y)⁻¹ :=
  rfl

/-- The functions `φ x` are the weights of a smooth hermitian metric on `L`: `|e x|² = exp (-φ x)` on `L.U x`. Where `g x y` takes the value `a`, `φ y = φ x - log |a|²`. -/
def IsMetricWeights (φ : W → X.toLocallyRingedSpace → ℝ) : Prop :=
  ∀ x y z (hz : z ∈ L.U x ⊓ L.U y) (a : ℂ),
    X.HasValueAt (L.g x y : X.toLocallyRingedSpace.presheaf.obj (op (L.U x ⊓ L.U y))) z hz a →
      φ y z = φ x z - Real.log (‖a‖ ^ 2)

/-- The functions `φ x`, with values in `[-∞, ∞]`, are the weights of a singular hermitian metric on `L`: `|e x|² = exp (-φ x)` on `L.U x`. Where `g x y` takes the value `a`, `φ y = φ x - log |a|²`. -/
def IsSingularMetricWeights (φ : W → X.toLocallyRingedSpace → EReal) : Prop :=
  ∀ x y z (hz : z ∈ L.U x ⊓ L.U y) (a : ℂ),
    X.HasValueAt (L.g x y : X.toLocallyRingedSpace.presheaf.obj (op (L.U x ⊓ L.U y))) z hz a →
      φ y z = φ x z - ((Real.log (‖a‖ ^ 2) : ℝ) : EReal)

/-- A singular hermitian metric on `L` with a positive curvature current. Its weights are plurisubharmonic, and no weight is `-∞` on a nonempty open set. -/
structure PositiveSingularMetric where
  /-- The weight on `L.U x`: `|e x|² = exp (-weight x)`. -/
  weight : W → X.toLocallyRingedSpace → EReal
  isSingularMetricWeights : L.IsSingularMetricWeights weight
  /-- Each weight is plurisubharmonic: near each point, in some chart, it is the restriction of a plurisubharmonic function. -/
  plurisubharmonic : ∀ x,
    X.IsLocalRestriction (fun _ => PlurisubharmonicOnEReal) (weight x) (L.U x : Set X.toLocallyRingedSpace)
  /-- No weight is `-∞` on a nonempty open set. -/
  interior_bot : ∀ x, interior {z | z ∈ L.U x ∧ weight x z = ⊥} = ∅

/-- The line bundle `L` is pseudoeffective: it has a singular hermitian metric with a positive curvature current. -/
def IsPseudoeffective : Prop :=
  Nonempty L.PositiveSingularMetric

/-- The line bundle `L` is nef. For a Kähler form `ω` and each `ε > 0`, `L` has a smooth hermitian metric with curvature at least `-ε ω`: for each local potential `ψ` of `ω`, the function `φ x + ε ψ` is plurisubharmonic of class `C^∞` where both are defined. -/
def IsNef : Prop :=
  ∃ ω : X.KahlerPotentials, ∀ ε : ℝ, 0 < ε → ∃ φ : W → X.toLocallyRingedSpace → ℝ,
    L.IsMetricWeights φ ∧ ∀ x p, X.IsLocalRestriction (fun _ => PlurisubharmonicOn)
      (φ x + ε • ω.potential p) ((L.U x : Set X.toLocallyRingedSpace) ∩ ω.domain p)

/-- The line bundle `L` on `Y` is ample relative to `f : Y → X`. Each point of `X` has an open neighbourhood `V` with a strictly plurisubharmonic `C^∞` function `ψ`, and `L` has a smooth hermitian metric whose weights `φ y` make `φ y + ψ ∘ f` strictly plurisubharmonic of class `C^∞` over `V`. -/
def IsRelAmple {Y : ReducedComplexSpace} (f : Y ⟶ X) (L : Y.LineBundle ⊤) : Prop :=
  ∀ x : X.toLocallyRingedSpace, ∃ (V : Opens X.toLocallyRingedSpace) (ψ : X.toLocallyRingedSpace → ℝ)
    (φ : (⊤ : Opens Y.toLocallyRingedSpace) → Y.toLocallyRingedSpace → ℝ),
    x ∈ V ∧ X.IsLocalRestriction (fun _ => StrictPlurisubharmonicOn) ψ (V : Set X.toLocallyRingedSpace) ∧
      L.IsMetricWeights φ ∧ ∀ y, Y.IsLocalRestriction (fun _ => StrictPlurisubharmonicOn)
        (fun w => φ y w + ψ (f.toHom.base w))
        ((L.U y : Set Y.toLocallyRingedSpace) ∩ f.toHom.base ⁻¹' (V : Set X.toLocallyRingedSpace))

variable {L}

/-- A nef line bundle lives on a Kähler space. -/
theorem IsNef.isKahler (h : L.IsNef) : X.IsKahler :=
  let ⟨ω, _⟩ := h
  ⟨ω⟩

end LineBundle

variable (X : ReducedComplexSpace)

/-- The canonical class `K_X` is pseudoeffective: for some `m > 0`, the line bundle `ω_X^{[m]}` of some data `T` is pseudoeffective. -/
def IsCanonicalPseudoeffective : Prop :=
  ∃ (m : ℕ) (T : X.CanonicalPowerFrame m), 0 < m ∧ T.L.IsPseudoeffective

/-- The canonical class `K_X` is nef: for some `m > 0`, the line bundle `ω_X^{[m]}` of some data `T` is nef. -/
def IsCanonicalNef : Prop :=
  ∃ (m : ℕ) (T : X.CanonicalPowerFrame m), 0 < m ∧ T.L.IsNef

variable {X}

/-- A space whose canonical class is pseudoeffective is `ℚ`-Gorenstein. -/
theorem IsCanonicalPseudoeffective.isQGorenstein (h : X.IsCanonicalPseudoeffective) :
    X.IsQGorenstein :=
  let ⟨m, T, hm, _⟩ := h
  ⟨m, hm, T.hasInvertibleCanonicalPower⟩

/-- A space whose canonical class is nef is `ℚ`-Gorenstein. -/
theorem IsCanonicalNef.isQGorenstein (h : X.IsCanonicalNef) : X.IsQGorenstein :=
  let ⟨m, T, hm, _⟩ := h
  ⟨m, hm, T.hasInvertibleCanonicalPower⟩

/-- A space whose canonical class is nef is Kähler. -/
theorem IsCanonicalNef.isKahler (h : X.IsCanonicalNef) : X.IsKahler :=
  let ⟨_, _, _, hL⟩ := h
  hL.isKahler

end ReducedComplexSpace

end MinimalModel
