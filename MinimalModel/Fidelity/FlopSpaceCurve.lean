/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.FlopSpaceTorus

/-!
# The flopped curve of the small resolution of the projective quadric cone

This file builds the curve `C = D₂ ∩ D₄` of the small resolution `X` of the projective quadric cone (`MinimalModel.flopSpace`), the curve that the contraction to the cone sends to the vertex.

* The axis of a chart `𝔸³ ⟶ X` is a curve of `X` when `X` has dimension three (`MinimalModel.SpaceChart.height_hom_axisPoint`): below the axis is the origin, and above it is a coordinate plane, so the height plus the coheight bound gives height one.
* The curve `C` is the axis `T₁ = T₂ = 0` of the chart at the vertex `(0, 0, 1)` (`MinimalModel.flopCurve`). It is the edge `y = 0, z = 1` of the polytope `P`.
* The curve `C` is in the open set `Uᵢ` of a lattice point `i` exactly when `i` is on the edge, that is when `i` is one of the vertices `(0, 0, 1)` and `(1, 0, 1)` (`MinimalModel.flopCurve_mem_flopOpen_iff`). So `C` is in the charts `4` and `5` only (`MinimalModel.flopCurve_mem_range_flopChart_iff`).
* The torus divisors `D₂` and `D₄` contain `C` (`MinimalModel.flopTorusPrime_two_specializes_flopCurve`, `MinimalModel.flopTorusPrime_four_specializes_flopCurve`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The axes of a chart are curves -/

section Height

/-- The height plus the coheight of a point of a normal variety is at most the height of the generic point. -/
theorem height_add_coheight_le_height_genericPoint (X : NormalVariety k) (x : X.toScheme) :
    height x + coheight x ≤ height (genericPoint X.toScheme) := by
  have : Nonempty X.toScheme := ⟨x⟩
  have h1 := krullDim_eq_iSup_height_add_coheight_of_nonempty (α := X.toScheme)
  have h2 := krullDim_eq_iSup_height_of_nonempty (α := X.toScheme)
  have h3 : (⨆ a : X.toScheme, height a + coheight a) = ⨆ a : X.toScheme, height a :=
    WithBot.coe_injective (h1.symm.trans h2)
  calc height x + coheight x ≤ ⨆ a : X.toScheme, height a + coheight a :=
        le_iSup (fun a : X.toScheme => height a + coheight a) x
    _ = ⨆ a : X.toScheme, height a := h3
    _ ≤ height (genericPoint X.toScheme) :=
        iSup_le fun a => height_mono (genericPoint_specializes a)

variable (k) in
/-- The origin of `𝔸³`, the point with the prime ideal `(T₀, T₁, T₂)` of the polynomials with zero constant coefficient. -/
def spaceOrigin : (affineSpace k 3).toScheme :=
  (⟨RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := Fin 3)), RingHom.ker_isPrime _⟩ :
    PrimeSpectrum (SpaceRing k 3))

/-- The constant coefficient of a polynomial is the value at `0` of its restriction to an axis. -/
theorem eval_zero_axisMap (l : Fin 3) (f : SpaceRing k 3) :
    (SpaceChart.axisMap k 3 l f).eval 0 = MvPolynomial.constantCoeff f := by
  have h := MvPolynomial.ringHom_ext (f := (Polynomial.evalRingHom (0 : k)).comp
      (SpaceChart.axisMap k 3 l).toRingHom) (g := MvPolynomial.constantCoeff)
    (fun c => by simp [SpaceChart.axisMap]) (fun i => by
      change (SpaceChart.axisMap k 3 l (MvPolynomial.X i)).eval 0 = _
      rw [SpaceChart.axisMap_X]
      split_ifs <;> simp)
  exact congrArg (fun g : SpaceRing k 3 →+* k => g f) h

/-- The origin is below the axis `l`. -/
theorem spaceOrigin_lt_axisPoint (l : Fin 3) : spaceOrigin k < SpaceChart.axisPoint k 3 l := by
  have hle : (AffSpace.toPrime (SpaceChart.axisPoint k 3 l)).asIdeal ≤
      (AffSpace.toPrime (spaceOrigin k)).asIdeal := by
    intro f hf
    rw [SpaceChart.toPrime_axisPoint, RingHom.mem_ker] at hf
    change f ∈ RingHom.ker MvPolynomial.constantCoeff
    rw [RingHom.mem_ker, ← eval_zero_axisMap l f, hf, Polynomial.eval_zero]
  have hle' : spaceOrigin k ≤ SpaceChart.axisPoint k 3 l :=
    (PrimeSpectrum.le_iff_specializes (AffSpace.toPrime _) (AffSpace.toPrime _)).mp hle
  refine lt_of_le_not_ge hle' fun h => ?_
  have hge : (AffSpace.toPrime (spaceOrigin k)).asIdeal ≤
      (AffSpace.toPrime (SpaceChart.axisPoint k 3 l)).asIdeal :=
    (PrimeSpectrum.le_iff_specializes (AffSpace.toPrime _) (AffSpace.toPrime _)).mpr h
  have hX : MvPolynomial.X l ∈ (AffSpace.toPrime (spaceOrigin k)).asIdeal := by
    change MvPolynomial.X l ∈ RingHom.ker MvPolynomial.constantCoeff
    rw [RingHom.mem_ker, MvPolynomial.constantCoeff_X]
  have hX' := hge hX
  rw [SpaceChart.toPrime_axisPoint, RingHom.mem_ker, SpaceChart.axisMap_X, if_pos rfl] at hX'
  exact Polynomial.X_ne_zero hX'

/-- The axis `l` is below the coordinate plane `Tₘ = 0` for `m ≠ l`. -/
theorem axisPoint_lt_coordDivisor {l m : Fin 3} (hlm : m ≠ l) :
    SpaceChart.axisPoint k 3 l < (AffSpace.coordDivisor k 3 m).1 := by
  have hle : (AffSpace.toPrime (AffSpace.coordDivisor k 3 m).1).asIdeal ≤
      (AffSpace.toPrime (SpaceChart.axisPoint k 3 l)).asIdeal := by
    change Ideal.span {MvPolynomial.X m} ≤ _
    rw [Ideal.span_singleton_le_iff_mem, SpaceChart.toPrime_axisPoint, RingHom.mem_ker,
      SpaceChart.axisMap_X, if_neg hlm]
  have hle' : SpaceChart.axisPoint k 3 l ≤ (AffSpace.coordDivisor k 3 m).1 :=
    (PrimeSpectrum.le_iff_specializes (AffSpace.toPrime _) (AffSpace.toPrime _)).mp hle
  refine lt_of_le_not_ge hle' fun h => ?_
  have hge : (AffSpace.toPrime (SpaceChart.axisPoint k 3 l)).asIdeal ≤
      (AffSpace.toPrime (AffSpace.coordDivisor k 3 m).1).asIdeal :=
    (PrimeSpectrum.le_iff_specializes (AffSpace.toPrime _) (AffSpace.toPrime _)).mpr h
  obtain ⟨n, hnl, hnm⟩ : ∃ n : Fin 3, n ≠ l ∧ n ≠ m := by
    revert hlm
    fin_cases l <;> fin_cases m <;> decide
  have hX : MvPolynomial.X n ∈ (AffSpace.toPrime (SpaceChart.axisPoint k 3 l)).asIdeal := by
    rw [SpaceChart.toPrime_axisPoint, RingHom.mem_ker, SpaceChart.axisMap_X, if_neg hnl]
  replace hX := hge hX
  change MvPolynomial.X n ∈ Ideal.span {MvPolynomial.X m} at hX
  rw [Ideal.mem_span_singleton, MvPolynomial.X_dvd_X] at hX
  exact hnm hX.symm

/-- Let `X` be a normal variety of dimension three. The axis of a chart `𝔸³ ⟶ X` is a curve: it has height one. -/
theorem SpaceChart.height_hom_axisPoint {X : NormalVariety k} (φ : SpaceChart 3 X)
    (h3 : height (genericPoint X.toScheme) = 3) (l : Fin 3) :
    height (φ.hom (SpaceChart.axisPoint k 3 l)) = 1 := by
  obtain ⟨m, hml⟩ : ∃ m : Fin 3, m ≠ l := by
    fin_cases l
    exacts [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
  have hc : 2 ≤ coheight (φ.hom (SpaceChart.axisPoint k 3 l)) := by
    rw [coheight_isOpenImmersion]
    have h := coheight_add_one_le (axisPoint_lt_coordDivisor (k := k) hml)
    have h0 : coheight (AffSpace.coordDivisor k 3 m).1 = 1 := (AffSpace.coordDivisor k 3 m).2
    rw [h0, one_add_one_eq_two] at h
    exact h
  have hh : 1 ≤ height (φ.hom (SpaceChart.axisPoint k 3 l)) := by
    refine le_trans ?_ (height_le_height_of_isOpenImmersion φ.hom _)
    exact le_trans le_add_self (height_add_one_le (spaceOrigin_lt_axisPoint (k := k) l))
  have hs := height_add_coheight_le_height_genericPoint X (φ.hom (SpaceChart.axisPoint k 3 l))
  rw [h3] at hs
  have h2 := (add_le_add le_rfl hc).trans hs
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℕ∞) = height (φ.hom (SpaceChart.axisPoint k 3 l)) :=
    ENat.ne_top_iff_exists.mp fun h => by
      rw [h, top_add] at h2
      exact absurd (h2.trans_lt (ENat.natCast_lt_top 3)) (lt_irrefl _)
  rw [← ha] at h2 hh ⊢
  norm_cast at h2 hh ⊢
  omega

end Height

/-! ## The curve `C` -/

section Curve

/-- The axis `T₁ = T₂ = 0` of the chart at the vertex `(0, 0, 1)` has height one. -/
theorem height_flopCurve :
    height ((flopSpaceChart k 4).hom (SpaceChart.axisPoint k 3 0)) = 1 :=
  (flopSpaceChart k 4).height_hom_axisPoint (height_genericPoint_flopSpace k) 0

variable (k) in
/-- The curve `C = D₂ ∩ D₄` of `X`, the edge `y = 0, z = 1` of `P`. It is the axis `T₁ = T₂ = 0` of the chart at the vertex `(0, 0, 1)`. -/
def flopCurve : Curve (flopSpace k) :=
  ⟨(flopSpaceChart k 4).hom (SpaceChart.axisPoint k 3 0), height_flopCurve⟩

/-- The curve `C` is in `Uᵢ` exactly when the lattice point `i` is on the facets `D₂` and `D₄`. -/
theorem flopCurve_mem_flopOpen_iff (i : Fin 8) :
    (flopCurve k).1 ∈ flopOpen k i ↔ flopGenVec i 2 = 0 ∧ flopGenVec i 4 = 0 := by
  refine (flopChart_mem_iff 4 i (SpaceChart.axisPoint k 3 0)).trans ?_
  rw [SpaceChart.toPrime_axisPoint, RingHom.mem_ker,
    monomial_expMap_eq_flopMono, flopGen_val, flopMono, map_mul, map_mul, map_pow, map_pow,
    map_pow, SpaceChart.axisMap_X, SpaceChart.axisMap_X, SpaceChart.axisMap_X]
  simp [flopIdx, Polynomial.X_ne_zero, pow_eq_zero_iff']

/-- The curve `C` is in the chart `c` exactly when `c` is the vertex `(0, 0, 1)` or `(1, 0, 1)`. -/
theorem flopCurve_mem_range_flopChart_iff (c : Fin 6) :
    (flopCurve k).1 ∈ Set.range (flopChart k c) ↔ c = 4 ∨ c = 5 := by
  refine (mem_range_flopChart_iff c _).trans ((flopCurve_mem_flopOpen_iff _).trans ?_)
  fin_cases c <;> decide

/-- The coordinate plane `Tₘ = 0` of the chart `4` contains the curve `C` for `m ≠ 0`. -/
theorem flopChartDivisor_specializes_flopCurve {m : Fin 3} (hm : m ≠ 0) :
    ((flopSpaceChart k 4).divisor (AffSpace.coordDivisor k 3 m)).1 ⤳ (flopCurve k).1 :=
  (show (AffSpace.coordDivisor k 3 m).1 ⤳ SpaceChart.axisPoint k 3 0 from
    (axisPoint_lt_coordDivisor (k := k) hm).le).map (flopSpaceChart k 4).hom.continuous

/-- The torus divisor `D₂` contains the curve `C`. -/
theorem flopTorusPrime_two_specializes_flopCurve : (flopTorusPrime k 2).1 ⤳ (flopCurve k).1 := by
  have h := flopChartDivisor_specializes_flopCurve (k := k) (m := 1) (by decide)
  rw [flopChartDivisor_coord_eq, show flopIdx 4 1 = 2 from rfl] at h
  exact h

/-- The torus divisor `D₄` contains the curve `C`. -/
theorem flopTorusPrime_four_specializes_flopCurve : (flopTorusPrime k 4).1 ⤳ (flopCurve k).1 := by
  have h := flopChartDivisor_specializes_flopCurve (k := k) (m := 2) (by decide)
  rw [flopChartDivisor_coord_eq, show flopIdx 4 2 = 4 from rfl] at h
  exact h

end Curve

end MinimalModel
