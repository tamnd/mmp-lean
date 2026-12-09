/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.PicardOne
import MinimalModel.Surface.RelativelyMinimal

/-!
# The minimal model program for surfaces, up to the conic bundles

Statement S12 (`MinimalModel.SurfaceMMP`) says that each smooth projective surface has a proper birational morphism onto a smooth projective surface that is minimal or a Mori fibre space. Step E6 contracts the `(-1)`-curves (`MinimalModel.Surface.relativelyMinimal`), and step E5 treats a surface of Picard number one (`MinimalModel.PairModel.isMoriFibreSpace_of_finrank_eq_one`). This file puts the two together (`MinimalModel.Surface.minimalModel_of_conicBundle`). What remains is the case of a surface with no `(-1)`-curve, with Picard number at least two, on which `K` is not nef. Such a surface is a conic bundle over a curve (Kollár and Mori, Theorem 1.28), and the theorem takes this as a hypothesis.

This is step E7, part 1, of milestone S5.
-/

universe u

namespace MinimalModel

variable {k : Type u} [Field k]

/-- When `K + Δ` is not nef, the space `N₁` of curve classes is not zero: the class of a curve `C` with `(K + Δ) · C < 0` is not zero. -/
theorem PairModel.finrank_N₁_pos_of_not_isMinimal (A : PairModel k) (hK : ¬ IsMinimal A) :
    0 < Module.finrank ℝ A.I.N₁ := by
  obtain ⟨C, hC⟩ : ∃ C, A.I.dot A.P.KΔ C < 0 := by
    by_contra h
    exact hK fun C => not_lt.mp fun hC => h ⟨C, hC⟩
  have : FiniteDimensional ℝ A.I.N₁ := A.I.finiteDim
  refine Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨A.I.curveClass C, Submodule.subset_span ⟨C, rfl⟩⟩, fun h => ?_⟩
  have h' : A.I.curveClass C = 0 := congrArg Subtype.val h
  have h0 : A.I.curveClass C A.P.KΔR = 0 := by
    rw [h']
    rfl
  exact hC.ne h0

namespace Surface

/-- The minimal model program for smooth projective surfaces S12, up to the conic bundles. It follows from the named hypotheses H1, H5 and H6, from Castelnuovo's theorem S10 (which step D6 proves), and from one more hypothesis: a smooth projective surface with no `(-1)`-curve, with Picard number at least two, on which `K` is not nef, is a Mori fibre space. Steps E4 and E5 are to prove that hypothesis: such a surface is a conic bundle over a curve. -/
theorem minimalModel_of_conicBundle [IsAlgClosed k] [CharZero k] (h1 : RegularSurfacePoints k)
    (h5 : KleimanCriterion k) (h6 : IntersectionNumberBasics k) (hC : Castelnuovo k)
    (hM : ∀ B : PairModel k, B.IsSmoothSurface → B.HasNoMinusOneCurve → ¬ IsMinimal B →
      2 ≤ Module.finrank ℝ B.I.N₁ → IsMoriFibreSpace B) :
    SurfaceMMP k :=
  minimalModel_of_isMoriFibreSpace h1 h6 hC fun B hB hBm hK => by
    by_cases hρ : Module.finrank ℝ B.I.N₁ = 1
    · exact B.isMoriFibreSpace_of_finrank_eq_one h1 h5 h6 hB hρ hK
    · have := B.finrank_N₁_pos_of_not_isMinimal hK
      exact hM B hB hBm hK (by omega)

end Surface

end MinimalModel
