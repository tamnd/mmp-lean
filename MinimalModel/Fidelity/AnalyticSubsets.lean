/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Analytic.IsolatedZeros
import MinimalModel.Kahler.LocalModel

/-!
# Fidelity: analytic subsets and local models

Checks F2 and F3 of spec 06.3 for the analytic subsets and the local models of reduced complex spaces in `MinimalModel/ForMathlib/AnalyticSubset.lean`, `MinimalModel/ForMathlib/AnalyticRestrictionRing.lean` and `MinimalModel/Kahler/LocalModel.lean`. This vocabulary does not state S59 `KahlerThreefoldMMP`, so these are checks of the vocabulary only.

* F2: the line `z₀ = 0` in `ℂ²` is a local model (`lineLocalModel`).
* F2: the cusp `z₁² = z₀³` in `ℂ²` is a local model (`cuspLocalModel`). It is singular at the origin. The coordinate `z₀` restricts to a section of its structure sheaf over each open set (`cuspLocalModel_coord_mem`).
* F2: the union of the line and the cusp is a local model (`lineUnionCuspLocalModel`), from `IsAnalyticSubset.union`.
* F2: in the local ring of the cusp at the origin, the germ of `z₀` is not a unit (`not_isUnit_germ_cuspCoord`), and the germ of `z₀ - 1` is a unit (`isUnit_germ_cuspCoord_sub_one`).
* F2: the normalization `t ↦ (t², t³)` of the cusp is a map of locally ringed spaces from the complex line to the cusp (`cuspNormalization`). It sends `0` to the origin (`cuspNormalization_base_zero`).
* F3: the real line `{z | Im z = 0}` is not an analytic subset of `ℂ` (`not_isAnalyticSubset_realLine`). It is the zero set of `Im z`, which is not holomorphic. So the definition asks for holomorphic functions, not for real analytic functions.
* F3: the set `ℂ ∖ {0}` is not an analytic subset of `ℂ` (`not_isAnalyticSubset_compl_zero`), because it is not closed.
-/

open Set Filter Topology

noncomputable section

namespace MinimalModel

/-- A coordinate function of `ℂⁿ` is analytic. -/
theorem analyticOnNhd_coord {n : ℕ} (i : Fin n) (s : Set (Fin n → ℂ)) :
    AnalyticOnNhd ℂ (fun z : Fin n → ℂ => z i) s :=
  fun _ _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _

/-- The line `z₀ = 0` in `ℂ²`, as a local model. -/
def lineLocalModel : ComplexLocalModel 2 :=
  ComplexLocalModel.ofZeroSet isOpen_univ (fun _ : Unit => fun z => z 0)
    (fun _ => analyticOnNhd_coord 0 _)

/-- The cusp `z₁² = z₀³` in `ℂ²`, as a local model. -/
def cuspLocalModel : ComplexLocalModel 2 :=
  ComplexLocalModel.ofZeroSet isOpen_univ (fun _ : Unit => fun z => z 1 ^ 2 - z 0 ^ 3)
    (fun _ x hx => ((analyticOnNhd_coord 1 _ x hx).pow 2).sub ((analyticOnNhd_coord 0 _ x hx).pow 3))

/-- The points of the cusp are the points with `z₁² = z₀³`. -/
theorem mem_cuspLocalModel (z : Fin 2 → ℂ) : z ∈ cuspLocalModel.A ↔ z 1 ^ 2 = z 0 ^ 3 := by
  simp [cuspLocalModel, ComplexLocalModel.ofZeroSet, sub_eq_zero]

/-- The coordinate `z₀` restricts to a section of the structure sheaf of the cusp over each open set. -/
theorem cuspLocalModel_coord_mem (V : TopologicalSpace.Opens (TopCat.of cuspLocalModel.A)) :
    (fun x : V => x.1.1 0) ∈ cuspLocalModel.sectionsSubring V :=
  cuspLocalModel.restrict_mem_sectionsSubring (analyticOnNhd_coord 0 _) V

/-- The union of the line `z₀ = 0` and the cusp `z₁² = z₀³` in `ℂ²`, as a local model. -/
def lineUnionCuspLocalModel : ComplexLocalModel 2 where
  U := univ
  isOpen := isOpen_univ
  A := lineLocalModel.A ∪ cuspLocalModel.A
  isAnalyticSubset := lineLocalModel.isAnalyticSubset.union cuspLocalModel.isAnalyticSubset

/-- The origin of `ℂ²` is a point of the cusp. -/
def cuspOrigin : cuspLocalModel.A :=
  ⟨0, by simp [mem_cuspLocalModel]⟩

/-- The coordinate `z₀` as a global section of the structure sheaf of the cusp. -/
def cuspCoord : cuspLocalModel.toLocallyRingedSpace.presheaf.obj (Opposite.op ⊤) :=
  ⟨fun x => x.1.1 0, cuspLocalModel_coord_mem ⊤⟩

/-- The germ of `z₀` at the origin of the cusp is not a unit, because `z₀` vanishes at the origin. It is in the maximal ideal of the local ring at the singular point. -/
theorem not_isUnit_germ_cuspCoord :
    ¬ IsUnit
      (cuspLocalModel.toLocallyRingedSpace.presheaf.germ ⊤ cuspOrigin trivial cuspCoord) := by
  intro h
  exact (cuspLocalModel.isUnit_germ_iff ⊤ cuspOrigin trivial cuspCoord).mp h rfl

/-- The germ of `z₀ - 1` at the origin of the cusp is a unit, because `z₀ - 1` does not vanish at the origin. -/
theorem isUnit_germ_cuspCoord_sub_one :
    IsUnit (cuspLocalModel.toLocallyRingedSpace.presheaf.germ ⊤ cuspOrigin trivial
      (cuspCoord - 1)) := by
  refine (cuspLocalModel.isUnit_germ_iff _ cuspOrigin _ _).mpr ?_
  show (0 : ℂ) - 1 ≠ 0
  norm_num

/-- The complex line `ℂ = ℂ¹`, as a local model. -/
def complexLineLocalModel : ComplexLocalModel 1 :=
  ComplexLocalModel.ofOpen isOpen_univ

/-- The map `t ↦ (t², t³)` from `ℂ` to `ℂ²`. -/
def cuspParam (t : Fin 1 → ℂ) : Fin 2 → ℂ :=
  ![t 0 ^ 2, t 0 ^ 3]

/-- The map `t ↦ (t², t³)` is holomorphic. -/
theorem analyticOnNhd_cuspParam (s : Set (Fin 1 → ℂ)) : AnalyticOnNhd ℂ cuspParam s := by
  refine AnalyticOnNhd.pi fun i => ?_
  fin_cases i
  · exact (analyticOnNhd_coord 0 s).pow 2
  · exact (analyticOnNhd_coord 0 s).pow 3

/-- The map `t ↦ (t², t³)` maps `ℂ` to the cusp, because `(t³)² = (t²)³`. -/
theorem mapsTo_cuspParam : MapsTo cuspParam complexLineLocalModel.A cuspLocalModel.A := by
  intro t _
  rw [mem_cuspLocalModel]
  simp only [cuspParam, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The normalization `t ↦ (t², t³)` of the cusp, as a map of locally ringed spaces from the complex line to the cusp. -/
def cuspNormalization :
    complexLineLocalModel.toLocallyRingedSpace ⟶ cuspLocalModel.toLocallyRingedSpace :=
  complexLineLocalModel.map cuspLocalModel (analyticOnNhd_cuspParam _) mapsTo_cuspParam

/-- The normalization of the cusp sends `0` to the origin. -/
theorem cuspNormalization_base_zero :
    (cuspNormalization.base (⟨0, mem_univ _⟩ : complexLineLocalModel.A)).1 = 0 := by
  show cuspParam 0 = 0
  ext i
  fin_cases i <;> simp [cuspParam]

/-- The real line `{z | Im z = 0}` is not an analytic subset of `ℂ`. Near `0` it would be the zero set of finitely many holomorphic functions. Each of them vanishes on the real points near `0`, so it vanishes near `0` by the principle of isolated zeros. Then the real line would contain a disc around `0`. -/
theorem not_isAnalyticSubset_realLine : ¬ IsAnalyticSubset ℂ univ {z : ℂ | z.im = 0} := by
  rintro ⟨-, h⟩
  obtain ⟨V, hV, h0V, -, ι, hι, f, hf, hAV⟩ := h 0 (mem_univ _)
  have hreal : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => by simpa using ht)
  have hVreal : ∀ᶠ t : ℝ in 𝓝[≠] 0, (t : ℂ) ∈ V := by
    have := (Complex.continuous_ofReal.tendsto 0).eventually (hV.mem_nhds (by simpa using h0V))
    exact this.filter_mono nhdsWithin_le_nhds
  have hzero : ∀ i, ∀ᶠ z in 𝓝 (0 : ℂ), f i z = 0 := by
    intro i
    refine ((hf i 0 h0V).eventually_eq_zero_or_eventually_ne_zero).resolve_right fun hne => ?_
    obtain ⟨t, hne, htV⟩ := ((hreal.eventually hne).and hVreal).exists
    have ht : (t : ℂ) ∈ {z : ℂ | z.im = 0} ∩ V := ⟨by simp, htV⟩
    rw [hAV] at ht
    exact hne (ht.2 i)
  have hA : ∀ᶠ z in 𝓝 (0 : ℂ), z.im = 0 := by
    filter_upwards [(eventually_all.2 hzero), hV.mem_nhds h0V] with z hz hzV
    have : z ∈ {y ∈ V | ∀ i, f i y = 0} := ⟨hzV, hz⟩
    rw [← hAV] at this
    exact this.1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hA
  have hdist : dist ((ε / 2 : ℝ) * Complex.I) 0 < ε := by
    rw [dist_zero_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have := hball hdist
  simp at this
  exact hε.ne' this

/-- The set `ℂ ∖ {0}` is not an analytic subset of `ℂ`, because it is not closed. -/
theorem not_isAnalyticSubset_compl_zero : ¬ IsAnalyticSubset ℂ univ ({0}ᶜ : Set ℂ) := by
  intro h
  have := h.closure_inter_subset ⟨by simp, mem_univ (0 : ℂ)⟩
  simp at this

end MinimalModel
