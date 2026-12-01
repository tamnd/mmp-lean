/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.KahlerSpaces
import MinimalModel.Kahler.ComplexPositivity

/-!
# Fidelity: pseudoeffective, nef and relatively ample line bundles

Checks F2 and F3 of spec 06.3 for `MinimalModel/Kahler/ComplexPositivity.lean` and `MinimalModel/ForMathlib/Plurisubharmonic.lean`. It does not state S59 `KahlerThreefoldMMP`.

* F2. The constant functions other than `⊤` are plurisubharmonic (`plurisubharmonicOnEReal_const`), and a nonnegative multiple of a strictly plurisubharmonic function is plurisubharmonic of class `C^∞`. On each reduced complex space, the trivial line bundle is pseudoeffective, with the weights `0` (`trivial_isPseudoeffective`). On each Kähler space, the trivial line bundle is nef (`trivial_isNef`), and it is ample relative to the identity (`trivial_isRelAmple_id`). So the conditions are not empty. A section of the structure sheaf that is `1` has the value `a` exactly when `a = 1` (`hasValueAt_one_iff`).
* F3. The function `-|z|²` is not plurisubharmonic in either sense (`not_plurisubharmonicOnEReal_neg_norm_sq`, `not_plurisubharmonicOn_neg_norm_sq`), so the sub-mean value property and the positivity of the Levi form are not empty. No weight of a positive singular metric is the constant `-∞` (`PositiveSingularMetric.weight_ne_bot`), so the weight `-∞`, which is plurisubharmonic, does not make each line bundle pseudoeffective. The weights of a metric on the trivial line bundle agree on the overlaps (`trivial_isMetricWeights_iff`), so the transition rule of the weights is not empty. A nef line bundle needs a Kähler form (`LineBundle.IsNef.isKahler`).
-/

open CategoryTheory Opposite TopologicalSpace

noncomputable section

namespace MinimalModel

namespace ReducedComplexSpace

variable (X : ReducedComplexSpace)

/-- The section `1` has the value `a` at a point exactly when `a = 1`. -/
theorem hasValueAt_one_iff {U : Opens X.toLocallyRingedSpace} (y : X.toLocallyRingedSpace) (hy : y ∈ U)
    (a : ℂ) : X.HasValueAt (1 : X.toLocallyRingedSpace.presheaf.obj (op U)) y hy a ↔ a = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ X.hasValueAt_one y hy⟩
  by_contra ha
  have h1 := Ideal.sub_mem _ h (X.hasValueAt_one y hy)
  rw [← map_sub, sub_sub_sub_cancel_left, ← map_sub] at h1
  have hu : IsUnit (algebraMap ℂ (X.toLocallyRingedSpace.presheaf.obj (op U)) (1 - a)) :=
    (isUnit_iff_ne_zero.2 (sub_ne_zero.2 (Ne.symm ha))).map _
  exact mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal _).1 h1)
    (hu.map (X.toLocallyRingedSpace.presheaf.germ U y hy).hom)

/-- A local restriction on `W` is a local restriction on each subset of `W`. -/
theorem IsLocalRestriction.mono {X : ReducedComplexSpace} {β : Type*}
    {P : (n : ℕ) → ((Fin n → ℂ) → β) → Set (Fin n → ℂ) → Prop} {φ : X.toLocallyRingedSpace → β}
    {W W' : Set X.toLocallyRingedSpace} (h : X.IsLocalRestriction P φ W) (hW : W' ⊆ W) :
    X.IsLocalRestriction P φ W' := fun x hx =>
  let ⟨c, hc, V, F, h1, h2, h3⟩ := h x (hW hx)
  ⟨c, hc, V, F, h1, h2, fun y hy hV => h3 y (hW hy) hV⟩

namespace LineBundle

variable {X} {W : Opens X.toLocallyRingedSpace}

/-- **F3.** The weights of a metric on the trivial line bundle agree on the overlaps. -/
theorem trivial_isMetricWeights_iff (φ : W → X.toLocallyRingedSpace → ℝ) :
    (trivial (X := X) W).IsMetricWeights φ ↔ ∀ x y : W, ∀ z ∈ W, φ y z = φ x z := by
  refine ⟨fun h x y z hz => ?_, fun h x y z hz a ha => ?_⟩
  · have := h x y z ⟨hz, hz⟩ 1 (by rw [trivial_g, Units.val_one]; exact X.hasValueAt_one z _)
    simpa using this
  · simp only [trivial_g, Units.val_one] at ha
    rw [(X.hasValueAt_one_iff z hz a).1 ha]
    simpa using h x y z hz.1

/-- **F2.** On each reduced complex space, the trivial line bundle is pseudoeffective, with the weights `0`. -/
theorem trivial_isPseudoeffective (W : Opens X.toLocallyRingedSpace) :
    (trivial (X := X) W).IsPseudoeffective := by
  refine ⟨⟨fun _ _ => 0, fun x y z hz a ha => ?_, fun x z _ => ?_, fun x => ?_⟩⟩
  · simp only [trivial_g, Units.val_one] at ha
    rw [(X.hasValueAt_one_iff z hz a).1 ha]
    simp
  · obtain ⟨U, hz, n, M, e, he⟩ := X.isLocallyModel z
    exact ⟨⟨U, n, M, e, he⟩, hz, Set.univ, fun _ => 0, Set.mem_univ _,
      plurisubharmonicOnEReal_const EReal.zero_ne_top isOpen_univ, fun _ _ _ => rfl⟩
  · simp

/-- **F2.** On each Kähler space, the trivial line bundle is nef, with the weights `0`. -/
theorem trivial_isNef (hX : X.IsKahler) (W : Opens X.toLocallyRingedSpace) :
    (trivial (X := X) W).IsNef := by
  obtain ⟨ω⟩ := hX
  refine ⟨ω, fun ε hε => ⟨fun _ _ => 0, (trivial_isMetricWeights_iff _).2 fun _ _ _ _ => rfl,
    fun x p z hz => ?_⟩⟩
  obtain ⟨c, hc, V, F, h1, h2, h3⟩ := ω.strictPlurisubharmonic p z hz.2
  refine ⟨c, hc, V, ε • F, h1, (StrictPlurisubharmonicOn.plurisubharmonicOn h2).const_smul hε.le, fun y hy hV => ?_⟩
  simp [h3 y hy.2 hV]

/-- **F2.** On each Kähler space, the trivial line bundle is ample relative to the identity. -/
theorem trivial_isRelAmple_id (hX : X.IsKahler) :
    (trivial (X := X) ⊤).IsRelAmple (𝟙 X) := by
  obtain ⟨ω⟩ := hX
  refine fun x => ⟨⟨ω.domain x, ω.isOpen_domain x⟩, ω.potential x, fun _ _ => 0, ω.mem_domain x,
    ω.strictPlurisubharmonic x, (trivial_isMetricWeights_iff _).2 fun _ _ _ _ => rfl, fun y => ?_⟩
  refine IsLocalRestriction.mono (W := ω.domain x) (fun z hz => ?_) fun z hz => hz.2
  obtain ⟨c, hc, V, F, h1, h2, h3⟩ := ω.strictPlurisubharmonic x z hz
  exact ⟨c, hc, V, F, h1, h2, fun w hw hV => (zero_add _).trans (h3 w hw hV)⟩

/-- **F3.** No weight of a positive singular metric is the constant `-∞`. -/
theorem PositiveSingularMetric.weight_ne_bot {L : X.LineBundle W} (M : L.PositiveSingularMetric)
    (x : W) : M.weight x ≠ fun _ => ⊥ := by
  intro h
  have h1 := M.interior_bot x
  simp only [h, and_true] at h1
  have h2 : interior (L.U x : Set X.toLocallyRingedSpace) = ∅ := h1
  rw [(L.U x).isOpen.interior_eq] at h2
  exact (Set.eq_empty_iff_forall_notMem.1 h2) x.1 (L.mem x)

end LineBundle

end ReducedComplexSpace

end MinimalModel
