/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ComplexSpacePoints
import MinimalModel.Kahler.ComplexSpaceNoetherian

/-!
# Fidelity: the local rings of a reduced complex space are noetherian

Checks F2 and F3 of spec 06.3 for `MinimalModel/ForMathlib/AnalyticStalkNoetherian.lean` and `MinimalModel/Kahler/ComplexSpaceNoetherian.lean`. It does not state S59 `KahlerThreefoldMMP`.

* F2: the local rings of the cusp `z₁² = z₀³` are noetherian, also at the origin, where the cusp is not normal (`isNoetherianRing_cuspComplexSpace_stalk`).
* F2: on the complex line, the series `z` goes to the uniformizer at `p`, the germ of the coordinate minus its value at `p` (`ofConvergent_line_X`).
* F2: at the origin of the cusp, the variables `z₀` and `z₁` go to the germs of the coordinates (`ofConvergent_cusp_X`), and the equation `z₁² - z₀³` of the cusp goes to zero (`ofConvergent_cusp_equation`).
* F3: so the map from `ℂ{z₀, z₁}` to the local ring of the cusp at the origin is not injective (`not_injective_ofConvergent_cusp`). The local ring is a proper quotient of the ring of convergent power series, not the ring itself.
-/

open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry MvPowerSeries
  analyticRestrictionSheafCommRing

noncomputable section

namespace MinimalModel

/-- F2: the local rings of the cusp are noetherian. -/
theorem isNoetherianRing_cuspComplexSpace_stalk (x : cuspComplexSpace.toLocallyRingedSpace) :
    IsNoetherianRing (cuspComplexSpace.toLocallyRingedSpace.presheaf.stalk x) :=
  inferInstance

/-- F2: on the complex line, the series `z` goes to the uniformizer at `p`. -/
theorem ofConvergent_line_X (p : complexLineLocalModel.A) :
    ofConvergent complexLineLocalModel.A p (ConvergentPowerSeries.X 0) = lineUniformizer p := by
  rw [ofConvergent_X]
  exact germOfAnalytic_eq_germ (U := ⊤) _ trivial _ isOpen_univ (mem_univ _) fun _ _ => rfl

/-- The coordinate `zᵢ` as a global section of the structure sheaf of the cusp. -/
def cuspCoordSection (i : Fin 2) : cuspSheaf.obj (op ⊤) :=
  ⟨fun x => x.1.1 i, cuspLocalModel.restrict_mem_sectionsSubring (analyticOnNhd_coord i _) ⊤⟩

/-- F2: at the origin of the cusp, the variable `zᵢ` goes to the germ of the coordinate `zᵢ`. -/
theorem ofConvergent_cusp_X (i : Fin 2) :
    ofConvergent cuspLocalModel.A cuspOrigin (ConvergentPowerSeries.X i) =
      cuspSheaf.germ ⊤ cuspOrigin trivial (cuspCoordSection i) := by
  rw [ofConvergent_X]
  refine germOfAnalytic_eq_germ (U := ⊤) _ trivial _ isOpen_univ (mem_univ _) fun y _ => ?_
  show y.1.1 i = y.1.1 i - cuspOrigin.1 i
  simp [cuspOrigin]

/-- F2: at the origin of the cusp, the equation `z₁² - z₀³` of the cusp goes to zero. -/
theorem ofConvergent_cusp_equation :
    ofConvergent cuspLocalModel.A cuspOrigin
      (ConvergentPowerSeries.X 1 ^ 2 - ConvergentPowerSeries.X 0 ^ 3) = 0 := by
  rw [map_sub, map_pow, map_pow, ofConvergent_cusp_X, ofConvergent_cusp_X, ← map_pow, ← map_pow,
    ← map_sub]
  have h : cuspCoordSection 1 ^ 2 - cuspCoordSection 0 ^ 3 = 0 := by
    refine Subtype.ext (funext fun y => ?_)
    show y.1.1 1 ^ 2 - y.1.1 0 ^ 3 = 0
    rw [(mem_cuspLocalModel _).1 y.1.2, sub_self]
  rw [h, map_zero]

/-- The equation of the cusp is not zero in `ℂ{z₀, z₁}`. -/
theorem cusp_equation_ne_zero :
    (ConvergentPowerSeries.X 1 ^ 2 - ConvergentPowerSeries.X 0 ^ 3 :
      ConvergentPowerSeries (Fin 2) ℂ) ≠ 0 := by
  intro h
  have h' := congrArg (fun f : ConvergentPowerSeries (Fin 2) ℂ =>
    coeff (Finsupp.single 1 2) (f : MvPowerSeries (Fin 2) ℂ)) h
  simp [coeff_X_pow, Finsupp.single_eq_single_iff] at h'

/-- F3: the map from `ℂ{z₀, z₁}` to the local ring of the cusp at the origin is not injective. -/
theorem not_injective_ofConvergent_cusp :
    ¬ Function.Injective (ofConvergent cuspLocalModel.A cuspOrigin) := fun h =>
  cusp_equation_ne_zero (h (by rw [ofConvergent_cusp_equation, map_zero]))

end MinimalModel
