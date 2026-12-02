/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ComplexTerminal
import MinimalModel.Kahler.ComplexTorusKahler

/-!
# Fidelity: the complex torus has terminal singularities

This file shows that the complex torus `ℂⁿ / ℤ[i]ⁿ` has terminal singularities. This is step P6 of the plan `docs/fidelity/S59-instance.md` for the check F2 of S59 (`KahlerThreefoldMMP`). It does not state S59.

* `RegularChart.exists_analyticOnNhd_map`: a map of reduced complex spaces is holomorphic in regular charts. Near each point of a regular chart `b` of the source whose image lies in a regular chart `d` of the target, the coordinates in `d` of the map are a holomorphic function of the coordinates in `b`.
* `jacobianDet_add_const`: a translation of the values does not change the Jacobian determinant.
* `ComplexManifold.regularChart M x`: the chart at `x` of a complex manifold, as a regular chart. Its coordinates are the values of the chart at `x` (`ComplexManifold.regularChart_coord`).
* `ComplexManifold.translationFrame h`: let `M` be a complex manifold whose changes of charts are translations near each point (`h : ComplexManifold.HasTranslationCharts M`). Then the trivial line bundle is `ω^{[1]}`. The frame of the canonical bundle at `p` is `dz₁ ∧ ⋯ ∧ dzₙ` in the chart at `p`, the transition units are `1`, since a translation has Jacobian determinant `1`, and the units `h` are `1`.
* `ComplexManifold.translationFrame_hasPositiveDiscrepancy`: the discrepancy of each exceptional prime divisor of each resolution of `M` is positive. The proof of `ComplexLocalModel.hasPositiveDiscrepancy` carries over chart by chart. In a regular chart of the source, the coordinates of the map in the chart at a point `p` of `M` are a holomorphic map `Φ`. Near each point, the coordinates in another chart are `Φ + c` for a constant `c`, so the coefficient of the pull-back of the frame is the Jacobian determinant of `Φ`. It vanishes on the exceptional prime divisors by the inverse function theorem.
* `ComplexManifold.isTerminal_of_translation`: such a complex manifold has terminal singularities.
* `ComplexTorus.hasTranslationCharts`: near each point, a change of charts of the torus is a translation.
* `ComplexTorus.complexSpace_isTerminal`: the torus `ℂⁿ / ℤ[i]ⁿ` has terminal singularities. For `n = 3` this is the hypothesis `IsTerminal` of S59 (`ComplexTorus.complexSpace_three_isTerminal`).
-/

open Set Filter Topology TopologicalSpace CategoryTheory AlgebraicGeometry Opposite

open scoped ContDiff Manifold

noncomputable section

namespace MinimalModel

namespace ReducedComplexSpace

namespace RegularChart

variable {X Y : ReducedComplexSpace} {N n : ℕ}

/-- A map of reduced complex spaces is holomorphic in regular charts. Let `b` be a regular chart of `Y` and `d` a regular chart of `X`, and let `y` be a point of `b` with `f y` in `d`. Then on an open set `O` of the coordinates of `b` around those of `y`, each point `w` of `b` with coordinates in `O` has `f w` in `d`, and the coordinates of `f w` in `d` are `Φ` of the coordinates of `w`, for a map `Φ` holomorphic on `O`. -/
theorem exists_analyticOnNhd_map (f : Y ⟶ X) (b : Y.RegularChart N) (d : X.RegularChart n)
    (y : b.domain) (hy : f.toHom.base y.1 ∈ d.domain) :
    ∃ O : Set (Fin N → ℂ), IsOpen O ∧ b.coord y ∈ O ∧ ∃ Φ : (Fin N → ℂ) → Fin n → ℂ,
      AnalyticOnNhd ℂ Φ O ∧ ∀ w : b.domain, b.coord w ∈ O →
        ∃ hd : f.toHom.base w.1 ∈ d.domain, d.coord ⟨_, hd⟩ = Φ (b.coord w) := by
  let M' := ComplexLocalModel.ofOpen b.isOpen
  let M := ComplexLocalModel.ofOpen d.isOpen
  let ψ0 : M'.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace :=
    b.iso.inv ≫ Y.toLocallyRingedSpace.ofRestrict b.domain.isOpenEmbedding ≫ f.toHom
  have hψ0 : ∀ w : b.domain, ψ0.base (b.iso.hom.base w) = f.toHom.base w.1 := fun w => by
    have h2 : b.iso.inv.base (b.iso.hom.base w) = w := congr($(b.iso.hom_inv_id).base w)
    change f.toHom.base (b.iso.inv.base (b.iso.hom.base w)).1 = _
    rw [h2]
  let D : Opens M'.toLocallyRingedSpace := (Opens.map ψ0.base).obj d.domain
  have hrange : Set.range (M'.toLocallyRingedSpace.ofRestrict D.isOpenEmbedding ≫ ψ0).base ⊆
      Set.range (X.toLocallyRingedSpace.ofRestrict d.domain.isOpenEmbedding).base := by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨_, z.2⟩, rfl⟩
  let ψ1 := LocallyRingedSpace.IsOpenImmersion.lift
    (X.toLocallyRingedSpace.ofRestrict d.domain.isOpenEmbedding) _ hrange
  have hψ1 : ψ1 ≫ X.toLocallyRingedSpace.ofRestrict d.domain.isOpenEmbedding =
      M'.toLocallyRingedSpace.ofRestrict D.isOpenEmbedding ≫ ψ0 :=
    LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  let ψ := ψ1 ≫ d.iso.hom
  have hψ : ψ ≫ M.structureMap =
      M'.toLocallyRingedSpace.ofRestrict D.isOpenEmbedding ≫ M'.structureMap := by
    change (ψ1 ≫ d.iso.hom) ≫ (ComplexLocalModel.ofOpen d.isOpen).structureMap = _
    rw [Category.assoc, d.iso_comp, ← Category.assoc, hψ1]
    change (_ ≫ (b.iso.inv ≫ Y.toLocallyRingedSpace.ofRestrict _ ≫ f.toHom)) ≫
      X.structureMap = _
    simp only [Category.assoc]
    rw [f.comp_structureMap, ← b.iso_comp, Iso.inv_hom_id_assoc]
  have hbase : ∀ (w : b.domain) (hwD : b.iso.hom.base w ∈ D) (hd : f.toHom.base w.1 ∈ d.domain),
      (ψ.base ⟨_, hwD⟩ : M.A).1 = d.coord ⟨_, hd⟩ := fun w hwD hd => by
    have h1 : ψ1.base ⟨_, hwD⟩ = ⟨_, hd⟩ := Subtype.ext <| by
      have := congrArg (fun g => g.base ⟨_, hwD⟩) hψ1
      exact this.trans (hψ0 w)
    change (d.iso.hom.base (ψ1.base ⟨_, hwD⟩)).1 = _
    rw [h1]
    rfl
  let V : Opens M'.toLocallyRingedSpace :=
    D.isOpenEmbedding.functor.obj ((Opens.map ψ.base).obj ⊤)
  let u : Fin n → M'.toLocallyRingedSpace.presheaf.obj (op V) := fun j =>
    ψ.c.app (op ⊤) (M.coordSection ⊤ j)
  have hy0 : b.iso.hom.base y ∈ D := by
    change ψ0.base _ ∈ d.domain
    rw [hψ0]
    exact hy
  obtain ⟨O, hO, hyO, G, hG, hu⟩ :=
    M'.exists_analyticOnNhd_of_sections V u ⟨b.iso.hom.base y, ⟨_, hy0⟩, trivial, rfl⟩
  have hDo : IsOpen (Subtype.val '' ((D : Set M'.toLocallyRingedSpace) : Set M'.A)) :=
    b.isOpen.isOpenMap_subtype_val _ D.2
  refine ⟨O ∩ Subtype.val '' ((D : Set M'.toLocallyRingedSpace) : Set M'.A), hO.inter hDo,
    ⟨hyO, _, hy0, rfl⟩, G, hG.mono inter_subset_left, fun w hw => ?_⟩
  obtain ⟨hwO, z, hzD, hz⟩ := hw
  have hz' : z = b.iso.hom.base w := Subtype.ext hz
  subst hz'
  have hfw : f.toHom.base w.1 ∈ d.domain := by
    rw [← hψ0]
    exact hzD
  refine ⟨hfw, funext fun j => ?_⟩
  have h1 := hu ⟨b.iso.hom.base w, ⟨_, hzD⟩, trivial, rfl⟩ hwO j
  have h2 := M.c_app_apply_restrict M' D ψ hψ ⊤ ⟨_, hzD⟩ trivial (M.coordSection ⊤ j)
  rw [← hbase w hzD hfw]
  exact h2.symm.trans h1

end RegularChart

/-- A translation of the values does not change the Jacobian determinant. -/
theorem jacobianDet_add_const {N n : ℕ} (Φ : (Fin N → ℂ) → Fin n → ℂ) (c : Fin n → ℂ)
    (z : Fin N → ℂ) : jacobianDet (fun w => Φ w + c) z = jacobianDet Φ z := by
  simp only [jacobianDet, fderiv_add_const]

/-- A translation has Jacobian determinant `1`. -/
theorem jacobianDet_add_right {n : ℕ} (c z : Fin n → ℂ) :
    jacobianDet (fun w : Fin n → ℂ => w + c) z = 1 :=
  (jacobianDet_add_const id c z).trans (jacobianDet_id z)

end ReducedComplexSpace

namespace ComplexManifold

open ReducedComplexSpace

variable {m : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (Fin m → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin m → ℂ) ω M] [T2Space M]

/-- The chart at `x` of the complex manifold `M`, as a regular chart of the reduced complex space `M`. -/
def regularChart (x : M) : (toReducedComplexSpace (m := m) M).RegularChart m where
  domain := chartSource (E := Fin m → ℂ) M x
  V := chartTarget (E := Fin m → ℂ) M x
  isOpen := (chartTarget (E := Fin m → ℂ) M x).isOpen
  iso := chartIso M x
  iso_comp := chartIso_hom_comp_structureMap M x

/-- The coordinates of a point in the regular chart `regularChart M x` are the values of the chart at `x`. -/
theorem regularChart_coord (x : M) (y : (regularChart M x).domain) :
    (regularChart M x).coord y = chartAt (Fin m → ℂ) x y.1 :=
  complexSpaceChart_coord M x y

/-- The canonical bundle of a complex manifold whose changes of charts are translations: the frame at `p` is `dz₁ ∧ ⋯ ∧ dzₙ` in the chart at `p`, and the transition units are `1`. -/
def translationCanonicalBundle :
    (toReducedComplexSpace (m := m) M).LineBundle (toReducedComplexSpace (m := m) M).regularLocus where
  U p := chartSource (E := Fin m → ℂ) M p.1 ⊓ (toReducedComplexSpace (m := m) M).regularLocus
  mem p := ⟨mem_chart_source (M := M) (Fin m → ℂ) p.1, p.2⟩
  le _ := inf_le_right
  g _ _ := 1
  cocycle _ _ _ := by simp

theorem translationCanonicalBundle_g (p q : (toReducedComplexSpace (m := m) M).regularLocus) :
    (translationCanonicalBundle M).g p q = 1 :=
  rfl

omit [IsManifold 𝓘(ℂ, Fin m → ℂ) ω M] [T2Space M] in
/-- The changes of charts of `M` are translations near each point: near each point `x` of the sources of the charts at `p` and at `q`, the chart at `q` is the chart at `p` plus a constant. -/
def HasTranslationCharts : Prop :=
  ∀ p q x : M, x ∈ (chartAt (Fin m → ℂ) p).source → x ∈ (chartAt (Fin m → ℂ) q).source →
    ∃ c : Fin m → ℂ, ∀ᶠ y in 𝓝 x, chartAt (Fin m → ℂ) q y = chartAt (Fin m → ℂ) p y + c

variable {M}

/-- Let `M` be a complex manifold whose changes of charts are translations near each point. Then the trivial line bundle is `ω^{[1]}`: the frame of the canonical bundle at `p` is `dz₁ ∧ ⋯ ∧ dzₙ` in the chart at `p`, and the units `h` are `1`. -/
def translationFrame (htrans : HasTranslationCharts (m := m) M) :
    (toReducedComplexSpace (m := m) M).CanonicalPowerFrame 1 where
  L := LineBundle.trivial ⊤
  K := translationCanonicalBundle M
  n _ := m
  c p := regularChart M p.1
  le_domain _ := inf_le_left
  isCanonical p q r hr := by
    obtain ⟨c, hc⟩ := htrans p.1 q.1 r hr.1.1 hr.2.1
    refine ⟨fun z => z + c, ?_, ?_⟩
    · filter_upwards [hc] with s hs hsp hsq
      have hs' : chartAt (M := M) (Fin m → ℂ) q.1 s = chartAt (M := M) (Fin m → ℂ) p.1 s + c := hs
      exact (regularChart_coord M q.1 ⟨s, hsq⟩).trans
        (hs'.trans (congrArg (· + c) (regularChart_coord M p.1 ⟨s, hsp⟩).symm))
    · rw [jacobianDet_add_right]
      exact ReducedComplexSpace.hasValueAt_one _ r hr
  h _ _ := 1
  h_L _ _ _ := by simp
  h_K _ _ _ := by simp [translationCanonicalBundle_g]

/-- The coordinates in the chart of the frame `translationFrame` at `p` are the values of the chart at `p`. -/
theorem translationFrame_c_coord
    (htrans : HasTranslationCharts (m := m) M)
    (p : (toReducedComplexSpace (m := m) M).regularLocus)
    (y : ((translationFrame htrans).c p).domain) :
    ((translationFrame htrans).c p).coord y = chartAt (M := M) (Fin m → ℂ) p.1 y.1 :=
  regularChart_coord M p.1 y

/-- Let `M` be a complex manifold whose changes of charts are translations near each point. The discrepancy of each exceptional prime divisor of each resolution of `M` is positive. In a regular chart of the source near a point `y`, the coordinates of the map in the chart at `f y` are a holomorphic map `Φ`, and in the chart at any other point they are `Φ + c` near each point. So the coefficient of the pull-back of the frame is the Jacobian determinant of `Φ`, which vanishes on the exceptional prime divisors by the inverse function theorem. -/
theorem translationFrame_hasPositiveDiscrepancy
    (htrans : HasTranslationCharts (m := m) M)
    {Y : ReducedComplexSpace} (f : Y ⟶ toReducedComplexSpace (m := m) M) (hf : f.IsResolution)
    (E : Y.PrimeDivisor) (hE : f.IsExceptional E) :
    (translationFrame htrans).HasPositiveDiscrepancy f E := by
  obtain ⟨y, hyE⟩ := E.2.1.2.1
  obtain ⟨U, hyU, N, W, hW, e, he⟩ := hf.1 y
  let b : Y.RegularChart N := ⟨U, W, hW, e, he⟩
  let p : M := f.toHom.base y
  obtain ⟨O, hO, hyO, Φ, hΦ, hcoord⟩ := RegularChart.exists_analyticOnNhd_map f b
    (regularChart M p) ⟨y, hyU⟩ (mem_chart_source (M := M) (Fin m → ℂ) p)
  refine ⟨y, hyE, ⟨f.toHom.base y, trivial⟩, N, b, hyU, O, fun z => jacobianDet Φ z ^ 1, trivial,
    hO, hyO, (differentiableOn_jacobianDet hΦ).pow 1, ?_, ?_⟩
  · intro w hw hwO hwE
    by_contra hne
    obtain ⟨S, hS, hinj⟩ := exists_injOn_of_jacobianDet_ne_zero hΦ hwO (by simpa using hne)
    obtain ⟨S', hS'S, hS', hwS'⟩ := mem_nhds_iff.1 hS
    refine hE hwE _ (b.image_mem_nhds (hO.inter hS') ⟨w, hw⟩ ⟨hwO, hwS'⟩) ?_
    rintro _ ⟨w₁, ⟨hw₁O, hw₁S⟩, rfl⟩ _ ⟨w₂, ⟨hw₂O, hw₂S⟩, rfl⟩ h12
    obtain ⟨hd₁, he₁⟩ := hcoord w₁ hw₁O
    obtain ⟨hd₂, he₂⟩ := hcoord w₂ hw₂O
    have hΦ12 : Φ (b.coord w₁) = Φ (b.coord w₂) := by
      rw [← he₁, ← he₂]
      congr 1
      exact Subtype.ext h12
    exact congrArg Subtype.val (b.coord_injective (hinj (hS'S hw₁S) (hS'S hw₂S) hΦ12))
  · intro w hw hwO _ hr
    obtain ⟨hd, -⟩ := hcoord ⟨w, hw⟩ hwO
    obtain ⟨c, hc⟩ := htrans p (f.toHom.base w) (f.toHom.base w) hd
      (mem_chart_source (M := M) (Fin m → ℂ) (f.toHom.base w))
    refine ⟨1, fun z => Φ z + c, ReducedComplexSpace.hasValueAt_one _ _ _, ?_, ?_⟩
    · filter_upwards [b.image_mem_nhds hO ⟨w, hw⟩ hwO,
        (f.toHom.base.hom.continuous.tendsto w).eventually hc] with w' hw'O hw'c hb hd'
      have hw'O' : b.coord ⟨w', hb⟩ ∈ O := by
        obtain ⟨w'', h1, rfl⟩ := hw'O
        exact h1
      obtain ⟨_, hdp⟩ := hcoord ⟨w', hb⟩ hw'O'
      rw [regularChart_coord] at hdp
      rw [translationFrame_c_coord]
      show chartAt (M := M) (Fin m → ℂ) (f.toHom.base w) (f.toHom.base w') =
        Φ (b.coord ⟨w', hb⟩) + c
      rw [hw'c]
      exact congrArg (· + c) hdp
    · rw [one_mul]
      exact congrArg (· ^ 1) (jacobianDet_add_const Φ c _).symm

/-- A complex manifold whose changes of charts are translations near each point has terminal singularities. -/
theorem isTerminal_of_translation (htrans : HasTranslationCharts (m := m) M) :
    (toReducedComplexSpace (m := m) M).IsTerminal :=
  ⟨isNormal (m := m) M, 1, translationFrame htrans, one_pos,
    fun _ f hf E hE => translationFrame_hasPositiveDiscrepancy htrans f hf E hE⟩

end ComplexManifold

namespace ComplexTorus

variable (n : ℕ)

/-- Near each point, a change of charts of the torus `ℂⁿ / ℤ[i]ⁿ` is a translation. -/
theorem hasTranslationCharts : ComplexManifold.HasTranslationCharts (m := n) (Torus n) := by
  intro p q x hp hq
  have hx0 : localChart (lift p) (chartAt (Fin n → ℂ) p x) = x :=
    (chartAt (Fin n → ℂ) p).left_inv hp
  have hw0 :
      chartAt (Fin n → ℂ) p x ∈ (localChart (lift p) ≫ₕ (localChart (lift q)).symm).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨(chartAt (Fin n → ℂ) p).map_source hp, ?_⟩
    rw [mem_preimage, hx0]
    exact hq
  obtain ⟨c, hc⟩ := eventually_transition_eq_add (lift p) (lift q) hw0
  refine ⟨c, ?_⟩
  filter_upwards [((chartAt (Fin n → ℂ) p).continuousAt hp).eventually hc,
    (chartAt (Fin n → ℂ) p).open_source.mem_nhds hp] with y hy hyp
  rw [← hy]
  have h2 : localChart (lift p) (chartAt (Fin n → ℂ) p y) = y :=
    (chartAt (Fin n → ℂ) p).left_inv hyp
  change _ = (localChart (lift q)).symm (localChart (lift p) (chartAt (Fin n → ℂ) p y))
  rw [h2]
  rfl

/-- **F2.** The torus `ℂⁿ / ℤ[i]ⁿ` has terminal singularities. -/
theorem complexSpace_isTerminal : (complexSpace n).IsTerminal :=
  ComplexManifold.isTerminal_of_translation (m := n) (M := Torus n) (hasTranslationCharts n)

/-- **F2.** The torus `ℂ³ / ℤ[i]³` has terminal singularities. This is the hypothesis `IsTerminal` of S59 (`KahlerThreefoldMMP`). -/
theorem complexSpace_three_isTerminal : (complexSpace 3).IsTerminal :=
  complexSpace_isTerminal 3

end ComplexTorus

end MinimalModel
