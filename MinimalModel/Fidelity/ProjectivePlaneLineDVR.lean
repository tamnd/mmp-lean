/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.DedekindDomain.Dvr
import MinimalModel.Fidelity.SurfaceAdjunction

/-!
# Fidelity: the local rings of the line in part 3 of the hypothesis H3 of S5 on `ℙ²`

Part 3 of the named hypothesis `SurfaceIntersectionForm` (H3) of `MinimalModel/Statements/Hypotheses.lean` says that a curve `E` with `E² + K · E = -2` is rational, and that the image of the local ring at each point `p ≠ E` of `E` in the function field of `E` is a discrete valuation ring. This file checks the local rings for the line `L` given by `X₁ = 0` of `ℙ²`, and so completes check F2 of spec 06.3 for part 3 of H3 on `ℙ²`.

* Let `L` be the line `Tₗ = 0` of a chart of `ℙ²`, and let `p ≠ L` be a point of `L` in the same chart. The image of the local ring at `p` in the residue field at `L` is the localization of the coordinate ring `k[t]` of `L` at the prime ideal of `p`, where `t` is the other coordinate `Tₘ`. This prime is not zero, since `p ≠ L`, so the image is a discrete valuation ring (`isDiscreteValuationRing_chart`).
* The line `X₁ = 0` lies in the charts `0` and `2` and not in the chart `1`, so each point `p ≠ L` of `L` has a discrete valuation ring as the image of its local ring (`isDiscreteValuationRing_planeLine`).
* F2: with `adjunctionNumber_projectivePlane_line`, the line `L` satisfies all of part 3 of H3 (`surfaceAdjunction_projectivePlane_line`).

The proof uses the maps `k[T₀, T₁] → k[t]`, which sends `Tₗ` to `0` and `Tₘ` to `t`, and `k[t] → k[T₀, T₁]`, which sends `t` to `Tₘ`. The first map undoes the second one, and the second one undoes the first one modulo `Tₗ`.
-/

universe u

open AlgebraicGeometry CategoryTheory Order MvPolynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## Germs at a specialization -/

/-- Let `x'` specialize to `x`, and let `x` specialize to the point `y` of the chart `j`. The map of stalks from `x` to `x'` sends the germ at `x` of a polynomial `f` of the chart `j` to the germ of `f` at `x'`. -/
theorem stalkSpecializes_chartGerm (j : Fin 3) {y : (affinePlane k).toScheme}
    {x x' : (projectivePlane k).toScheme} (h : x' ⤳ x) (hx : x ⤳ chartHom j y)
    (hx' : x' ⤳ chartHom j y) (f : PlaneRing k) :
    (projectivePlane k).toScheme.presheaf.stalkSpecializes h (chartGerm j y hx f) =
      chartGerm j y hx' f :=
  algebraMap_stalk_injective x' ((algebraMap_stalkSpecializes h _).trans
    ((algebraMap_chartGerm j y hx f).trans (algebraMap_chartGerm j y hx' f).symm))

/-! ## A line of the affine plane and its coordinate ring -/

/-- The map `k[T₀, T₁] → k[t]` that sends `Tₗ` to `0` and the other coordinate to `t`. -/
def lineRetract (l : Fin 2) : PlaneRing k →+* Polynomial k :=
  eval₂Hom Polynomial.C fun i => if i = l then 0 else Polynomial.X

/-- The map `k[t] → k[T₀, T₁]` that sends `t` to `Tₘ`. -/
def lineSection (m : Fin 2) : Polynomial k →+* PlaneRing k :=
  Polynomial.eval₂RingHom C (X m)

/-- The map `lineRetract l` sends `Tₗ` to `0`. -/
theorem lineRetract_X_self (l : Fin 2) : lineRetract (k := k) l (X l) = 0 := by
  simp [lineRetract]

/-- The map `lineRetract l` sends the coordinate `Tᵢ` with `i ≠ l` to `t`. -/
theorem lineRetract_X_of_ne {i l : Fin 2} (hi : i ≠ l) :
    lineRetract (k := k) l (X i) = Polynomial.X := by
  simp [lineRetract, hi]

/-- The map `lineSection m` sends `t` to `Tₘ`. -/
theorem lineSection_X (m : Fin 2) : lineSection (k := k) m Polynomial.X = X m := by
  simp [lineSection]

/-- For `l ≠ m`, the map `lineRetract l` undoes the map `lineSection m`. -/
theorem lineRetract_lineSection {l m : Fin 2} (hlm : l ≠ m) (p : Polynomial k) :
    lineRetract l (lineSection m p) = p := by
  have h : (lineRetract l).comp (lineSection m) = RingHom.id (Polynomial k) :=
    Polynomial.ringHom_ext (fun c => by simp [lineRetract, lineSection])
      (by simp [lineRetract, lineSection, Ne.symm hlm])
  exact RingHom.congr_fun h p

/-- For `l ≠ m`, the map `lineSection m` undoes the map `lineRetract l` modulo `Tₗ`. -/
theorem lineSection_lineRetract_sub_mem {l m : Fin 2} (hlm : l ≠ m) (f : PlaneRing k) :
    lineSection m (lineRetract l f) - f ∈ Ideal.span {(X l : PlaneRing k)} := by
  have h : ((Ideal.Quotient.mk (Ideal.span {(X l : PlaneRing k)})).comp (lineSection m)).comp
      (lineRetract l) = Ideal.Quotient.mk (Ideal.span {(X l : PlaneRing k)}) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [lineRetract, lineSection]
    · by_cases hi : i = l
      · subst hi
        simp only [RingHom.comp_apply, lineRetract_X_self, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)).symm
      · have him : i = m := by
          have h1 : i.val ≠ l.val := fun h => hi (Fin.ext h)
          have h2 : l.val ≠ m.val := fun h => hlm (Fin.ext h)
          have := i.isLt
          have := l.isLt
          have := m.isLt
          exact Fin.ext (by omega)
        subst him
        simp only [RingHom.comp_apply, lineRetract_X_of_ne hi, lineSection_X]
  have h' := RingHom.congr_fun h f
  simp only [RingHom.comp_apply] at h'
  exact Ideal.Quotient.eq.mp h'

/-! ## The local rings of a line of a chart -/

/-- Let `L` be the line `Tₗ = 0` of the chart `j` of `ℙ²`, let `m ≠ l` be the other coordinate, and let `p ≠ L` be the point `y` of the chart `j`, with `L ⤳ p`. Then the image of the local ring at `p` in the residue field at `L` is a discrete valuation ring. It is the localization of `k[t]` at the prime ideal of `p` on `L`, where `t` is the coordinate `Tₘ`, and this prime ideal is not zero. -/
theorem isDiscreteValuationRing_chart {j : Fin 3} {l m : Fin 2} (hlm : l ≠ m)
    {L : (projectivePlane k).toScheme} (hL : chartHom j (coordDivisor k l).1 = L)
    {y : (affinePlane k).toScheme} (h : L ⤳ chartHom j y) (hne : chartHom j y ≠ L) :
    IsDiscreteValuationRing
      ((projectivePlane k).toScheme.presheaf.stalkSpecializes h ≫
        (projectivePlane k).toScheme.residue L).hom.range := by
  let π := ((projectivePlane k).toScheme.presheaf.stalkSpecializes h ≫
    (projectivePlane k).toScheme.residue L).hom
  let yL := (coordDivisor k l).1
  let ψ : PlaneRing k →+* (projectivePlane k).toScheme.residueField L :=
    ((projectivePlane k).toScheme.residue L).hom.comp (chartGerm j yL (specializes_of_eq hL.symm))
  let g := chartGerm j y (specializes_refl (chartHom j y))
  have hπg : ∀ f, π (g f) = ψ f := fun f => by
    change (projectivePlane k).toScheme.residue L
      ((projectivePlane k).toScheme.presheaf.stalkSpecializes h (g f)) = _
    rw [stalkSpecializes_chartGerm j h _ h f, chartGerm_eq j h (specializes_of_eq hL.symm) f]
    rfl
  have hψ0 : ∀ f, ψ f = 0 ↔ f ∈ Ideal.span {(X l : PlaneRing k)} := fun f =>
    residue_chartGerm_eq_zero_iff j yL hL f
  have hle : Ideal.span {(X l : PlaneRing k)} ≤ (toPlanePrime y).asIdeal := by
    have hsp : yL ⤳ y := (planeChart k j).isOpenEmbedding.isInducing.specializes_iff.mp
      (hL ▸ h)
    exact (PrimeSpectrum.le_iff_specializes (toPlanePrime yL) (toPlanePrime y)).mpr hsp
  have hψer : ∀ f, ψ (lineSection m (lineRetract l f)) = ψ f := fun f => by
    rw [← sub_eq_zero, ← map_sub]
    exact (hψ0 _).mpr (lineSection_lineRetract_sub_mem hlm f)
  have hinj : Function.Injective (ψ.comp (lineSection m)) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp ((hψ0 (lineSection m p)).mp hp)
    rw [← lineRetract_lineSection hlm p, ← hq, map_mul, lineRetract_X_self, mul_zero]
  have hmem : ∀ f, lineSection m (lineRetract l f) ∈ (toPlanePrime y).asIdeal ↔
      f ∈ (toPlanePrime y).asIdeal := fun f => by
    have hs := hle (lineSection_lineRetract_sub_mem hlm f)
    exact ⟨fun hf => by simpa only [sub_sub_cancel] using sub_mem hf hs,
      fun hf => by simpa only [sub_add_cancel] using add_mem hs hf⟩
  let P₀ : Ideal (Polynomial k) := (toPlanePrime y).asIdeal.comap (lineSection m)
  have hP : P₀.IsPrime := by
    change ((toPlanePrime y).asIdeal.comap (lineSection m)).IsPrime
    infer_instance
  have hP₀ : P₀ ≠ ⊥ := by
    intro h0
    apply hne
    have hle' : (toPlanePrime y).asIdeal ≤ Ideal.span {(X l : PlaneRing k)} := fun f hf => by
      have h1 : lineRetract l f ∈ P₀ := (hmem f).mpr hf
      rw [h0, Ideal.mem_bot] at h1
      have h2 := lineSection_lineRetract_sub_mem hlm f
      rw [h1, map_zero, zero_sub] at h2
      exact neg_mem_iff.mp h2
    have heq : toPlanePrime y = toPlanePrime yL := PrimeSpectrum.ext (le_antisymm hle' hle)
    have heq' : y = yL := heq
    rw [heq']
    exact hL
  let θ : Polynomial k →+* π.range := π.rangeRestrict.comp (g.comp (lineSection m))
  let _ : Algebra (Polynomial k) π.range := θ.toAlgebra
  have hloc : IsLocalization.AtPrime π.range P₀ := by
    show IsLocalization P₀.primeCompl π.range
    refine { map_units := fun s => ?_, surj := fun z => ?_, exists_of_eq := fun {a b} hab => ?_ }
    · have hs : lineSection m s ∉ (toPlanePrime y).asIdeal := s.2
      exact (isUnit_chartGerm j y (specializes_refl _) hs).map π.rangeRestrict
    · obtain ⟨w, hw⟩ := RingHom.mem_range.mp z.2
      let E := stalkRingEquivOfIsOpenImmersion (chartHom j) y
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (toPlanePrime y).asIdeal.primeCompl (E w)
      have hb : b.1 ∉ (toPlanePrime y).asIdeal := b.2
      refine ⟨⟨lineRetract l a, ⟨lineRetract l b, (hmem b).not.mpr hb⟩⟩, Subtype.ext ?_⟩
      have hw' : w * g b = g a := by
        change w * chartGerm j y _ b = chartGerm j y _ a
        rw [chartGerm_self, chartGerm_self]
        apply E.injective
        rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
        exact hab
      change z.1 * π (g (lineSection m (lineRetract l b))) =
        π (g (lineSection m (lineRetract l a)))
      rw [hπg, hπg, hψer, hψer, ← hw, ← hπg, ← hπg, ← map_mul, hw']
    · refine ⟨1, ?_⟩
      have hψ : ψ (lineSection m a) = ψ (lineSection m b) := by
        rw [← hπg, ← hπg]
        exact congrArg Subtype.val hab
      rw [hinj (by rw [RingHom.comp_apply, RingHom.comp_apply]; exact hψ)]
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (Polynomial k) hP₀
    π.range

/-- Let `p ≠ L` be a point of the line `L` given by `X₁ = 0` of `ℙ²`. Then the image of the local ring at `p` in the residue field at `L` is a discrete valuation ring. The point `p` is in the chart `0` or the chart `2`, and `L` is a line `Tₗ = 0` of each of these charts. -/
theorem isDiscreteValuationRing_planeLine {p : (projectivePlane k).toScheme}
    (h : (planeLine k 1).1 ⤳ p) (hp : p ≠ (planeLine k 1).1) :
    IsDiscreteValuationRing
      ((projectivePlane k).toScheme.presheaf.stalkSpecializes h ≫
        (projectivePlane k).toScheme.residue (planeLine k 1).1).hom.range := by
  obtain ⟨j, y, rfl⟩ := exists_mem_range_planeChart k p
  fin_cases j
  · exact isDiscreteValuationRing_chart (j := 0) (l := 0) (m := 1) (by decide)
      (congrArg Subtype.val (eq_planeChartDivisor_coord_of_notMem (k := k) (j := 0) (l := 0) rfl
        (planeLine_notMem 1))).symm h hp
  · exact (planeLine_notMem 1 (h.mem_open (planeChart k 1).opensRange.isOpen ⟨y, rfl⟩)).elim
  · exact isDiscreteValuationRing_chart (j := 2) (l := 1) (m := 0) (by decide)
      (congrArg Subtype.val (eq_planeChartDivisor_coord_of_notMem (k := k) (j := 2) (l := 1) rfl
        (planeLine_notMem 1))).symm h hp

/-- F2 for part 3 of H3 on `ℙ²`: the model `(ℙ², 0)` is a smooth surface, and its line `L` given by `X₁ = 0` has `L² + K · L = -2`, is rational, and the image of the local ring at each point `p ≠ L` of `L` in the residue field at `L` is a discrete valuation ring. -/
theorem surfaceAdjunction_projectivePlane_line [CharZero k] :
    (projectivePlanePairModel k).IsSmoothSurface ∧
      adjunctionNumber (projectivePlanePairModel k) (planeLine k 1) height_planeLine_one = -2 ∧
      Curve.IsRational (⟨(planeLine k 1).1, height_planeLine_one⟩ : Curve (projectivePlane k)) ∧
      ∀ (p : (projectivePlane k).toScheme) (h : (planeLine k 1).1 ⤳ p), p ≠ (planeLine k 1).1 →
        IsDiscreteValuationRing
          ((projectivePlane k).toScheme.presheaf.stalkSpecializes h ≫
            (projectivePlane k).toScheme.residue (planeLine k 1).1).hom.range := by
  obtain ⟨h1, h2, h3⟩ := adjunctionNumber_projectivePlane_line (k := k)
  exact ⟨h1, h2, h3, fun _ h hp => isDiscreteValuationRing_planeLine h hp⟩

end MinimalModel
