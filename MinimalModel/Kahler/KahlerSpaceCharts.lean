/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Kahler.KahlerSpace

/-!
# The charts of local models are holomorphic

This file is the second part of layer 5 (Kähler forms) of the vocabulary of route R9 (the Kähler setting) on singular spaces. It shows that the charts of a local model are given by holomorphic maps. With the chain rule for the Levi form (`leviForm_comp` in `MinimalModel/ForMathlib/LeviForm.lean`), this gives the converse comparison of the Kähler forms of `MinimalModel/Kahler/KahlerSpace.lean` with the Kähler forms of `MinimalModel/Kahler/Basic.lean` on open sets of `ℂⁿ`. It does not state S59 `KahlerThreefoldMMP` (Höring-Peternell).

A map of locally ringed spaces over `ℂ` from a local model to a local model pulls back functions by composition. The map is over `ℂ`, so it keeps the constants. Its stalk maps are local, so the germ of `t - t (ψ x)` at `ψ x`, which is not a unit, pulls back to a germ that is not a unit. So the pullback of `t` takes the value `t (ψ x)` at `x`.

* `ComplexLocalModel.c_app_apply`: a map `ψ` over `ℂ` of local models pulls back a section `t` to `t ∘ ψ`. `ComplexLocalModel.c_app_apply_restrict` is the same for a map from the restriction of a local model to an open set.
* `ComplexLocalModel.exists_analyticOnNhd_base`: a map over `ℂ` of local models is holomorphic. Near each point, it is the restriction of a holomorphic map on an open set of the ambient space. The coordinates of this map are the pullbacks of the coordinate functions.
* `ReducedComplexSpace.Chart.exists_analyticOnNhd_coord`, `ReducedComplexSpace.Chart.exists_analyticOnNhd_inv`: let `c` be a chart of a local model. Near each point, the coordinates of `c` are the restriction of a holomorphic map on an open set of `ℂⁿ`, and the inverse of `c` is the restriction of a holomorphic map on an open set of `ℂᵐ`. These are the pullbacks of the coordinate functions.
* `ReducedComplexSpace.Chart.exists_analyticOnNhd_ofOpen`: on an open set `s` of `ℂⁿ`, near each point, the coordinates of a chart are a holomorphic map with injective derivative.
* `ReducedComplexSpace.IsLocalRestriction.strictPlurisubharmonicOn_ofOpen`, `ReducedComplexSpace.IsLocalRestriction.pluriharmonicOn_ofOpen`: on `s`, a function that is locally the restriction of strictly plurisubharmonic (or pluriharmonic) functions in some charts is strictly plurisubharmonic (or pluriharmonic) in the charts of the manifold `s`. The proof uses the pullback by a holomorphic immersion (`StrictPlurisubharmonicOn.comp`).
* `ReducedComplexSpace.KahlerPotentials.toManifold`: a Kähler form on the reduced complex space `s` is a Kähler form on the manifold `s`, with the same potentials. It is inverse to `KahlerPotentials.toComplexSpace` (`ReducedComplexSpace.KahlerPotentials.toManifold_toComplexSpace`, `KahlerPotentials.toComplexSpace_toManifold`).

This file gives the converse comparison and the check F3 only on open sets of `ℂⁿ`. On a singular local model, the inverse `H` of the coordinates `G` of a chart gives `H ∘ G = id` only on the analytic subset, so it does not show that the derivative of `G` is injective. On a general reduced complex space, the check F3 at a regular point needs more work. We must move the charts of the space to the charts of an open set of `ℂⁿ` along the isomorphism at the point, and for this we must compose isomorphisms of restrictions to open sets. This file does not do this.

The check F3 that uses it is in `MinimalModel/Fidelity/KahlerSpaces.lean`.
-/

open Set TopologicalSpace CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace MinimalModel

/-- The global constants of `X` given by the composite of a map `ψ : X ⟶ Y` and a map `s` from `Y` to `Spec ℂ` are the pullbacks by `ψ` of the global constants of `Y`. -/
theorem globalConstantsOver_hom_comp {X Y : LocallyRingedSpace.{0}} (ψ : X ⟶ Y)
    (s : Y ⟶ specComplex) (a : ℂ) :
    globalConstantsOver (ψ ≫ s) a = ψ.c.app (op ⊤) (globalConstantsOver s a) :=
  rfl

/-- Let `ψ : X ⟶ M` be a map over `ℂ` from a locally ringed space `X` to a local model `M`. Let `e` be a ring homomorphism from the stalk of `X` at `x` to `ℂ` whose kernel is the set of nonunits and that sends the germ of the constant `a` to `a`. Then `e` sends the germ of the pullback of a section `t` of `M` to the value of `t` at `ψ x`. The proof uses that the stalk map of `ψ` at `x` is a local homomorphism. -/
theorem ComplexLocalModel.eval_germ_c_app {X : LocallyRingedSpace.{0}} {n : ℕ}
    (M : ComplexLocalModel n) (ψ : X ⟶ M.toLocallyRingedSpace) {sX : X ⟶ specComplex}
    (hψ : ψ ≫ M.structureMap = sX) (x : X) (e : X.presheaf.stalk x →+* ℂ)
    (he : ∀ g, IsUnit g ↔ e g ≠ 0)
    (hc : ∀ a, e (X.presheaf.germ ⊤ x trivial (globalConstantsOver sX a)) = a)
    (W : Opens M.toLocallyRingedSpace) (hx : ψ.base x ∈ W)
    (t : M.toLocallyRingedSpace.presheaf.obj (op W)) :
    e (X.presheaf.germ ((Opens.map ψ.base).obj W) x hx (ψ.c.app (op W) t)) =
      t.1 ⟨ψ.base x, hx⟩ := by
  set a := t.1 ⟨ψ.base x, hx⟩
  have hg : ¬ IsUnit (M.toLocallyRingedSpace.presheaf.germ W _ hx t -
      M.toLocallyRingedSpace.presheaf.germ ⊤ _ trivial (M.const ⊤ a)) := by
    intro h
    apply (analyticRestrictionSheafCommRing.isUnit_stalk_iff (𝕜 := ℂ) (A := M.A) _).mp h
    erw [map_sub, analyticRestrictionSheafCommRing.eval_germ, analyticRestrictionSheafCommRing.eval_germ]
    exact sub_self _
  have h1 : ¬ IsUnit (ψ.stalkMap x (M.toLocallyRingedSpace.presheaf.germ W _ hx t -
      M.toLocallyRingedSpace.presheaf.germ ⊤ _ trivial (M.const ⊤ a))) := fun h => hg (isUnit_of_map_unit (ψ.stalkMap x).hom _ h)
  rw [he, not_not, map_sub, LocallyRingedSpace.stalkMap_germ_apply] at h1
  erw [LocallyRingedSpace.stalkMap_germ_apply ψ ⊤ x trivial] at h1
  have h2 : ψ.c.app (op ⊤) (M.const ⊤ a) = globalConstantsOver sX a := by
    rw [← hψ, globalConstantsOver_hom_comp, M.globalConstantsOver_structureMap]
  rw [map_sub, sub_eq_zero] at h1
  rw [h1]
  erw [h2]
  exact hc a

end MinimalModel

namespace MinimalModel.ComplexLocalModel

variable {n : ℕ}

/-- The coordinate function `zⱼ` of `ℂⁿ`, as a section of the structure sheaf of a local model. -/
def coordSection (M : ComplexLocalModel n) (V : Opens M.toLocallyRingedSpace) (j : Fin n) :
    M.toLocallyRingedSpace.presheaf.obj (op V) :=
  ⟨fun b => b.1.1 j, fun _ => ⟨univ, isOpen_univ, mem_univ _, fun z => z j,
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).analyticOnNhd univ,
    fun _ _ => rfl⟩⟩

/-- A map over `ℂ` of local models pulls back functions by composition: the pullback of a section `t` by `ψ` takes the value `t (ψ x)` at `x`. -/
theorem c_app_apply {m : ℕ} (M : ComplexLocalModel n) (M' : ComplexLocalModel m)
    (ψ : M'.toLocallyRingedSpace ⟶ M.toLocallyRingedSpace)
    (hψ : ψ ≫ M.structureMap = M'.structureMap) (W : Opens M.toLocallyRingedSpace)
    (x : M'.toLocallyRingedSpace) (hx : ψ.base x ∈ W)
    (t : M.toLocallyRingedSpace.presheaf.obj (op W)) :
    (ψ.c.app (op W) t).1 ⟨x, hx⟩ = t.1 ⟨ψ.base x, hx⟩ := by
  have := M.eval_germ_c_app ψ hψ x (analyticRestrictionSheafCommRing.eval ℂ M'.A x)
    (analyticRestrictionSheafCommRing.isUnit_stalk_iff (𝕜 := ℂ) (A := M'.A)) (fun a => by
      erw [M'.globalConstantsOver_structureMap, analyticRestrictionSheafCommRing.eval_germ]
      rfl) W hx t
  erw [analyticRestrictionSheafCommRing.eval_germ] at this
  exact this

/-- A map over `ℂ` to a local model `M` from the restriction of a local model `M'` to an open set `D` pulls back functions by composition. The pullback of a section `t` of `M` is a section of `M'` over an open set of `D`, and it takes the value `t (ψ x)` at `x`. -/
theorem c_app_apply_restrict {m : ℕ} (M : ComplexLocalModel n) (M' : ComplexLocalModel m)
    (D : Opens M'.toLocallyRingedSpace)
    (ψ : M'.toLocallyRingedSpace.restrict D.isOpenEmbedding ⟶ M.toLocallyRingedSpace)
    (hψ : ψ ≫ M.structureMap =
      M'.toLocallyRingedSpace.ofRestrict D.isOpenEmbedding ≫ M'.structureMap)
    (W : Opens M.toLocallyRingedSpace) (x : M'.toLocallyRingedSpace.restrict D.isOpenEmbedding)
    (hx : ψ.base x ∈ W) (t : M.toLocallyRingedSpace.presheaf.obj (op W)) :
    (ψ.c.app (op W) t).1 ⟨_, x, hx, rfl⟩ = t.1 ⟨ψ.base x, hx⟩ := by
  let X := M'.toLocallyRingedSpace
  let e : (X.restrict D.isOpenEmbedding).presheaf.stalk x →+* ℂ :=
    (analyticRestrictionSheafCommRing.eval ℂ M'.A _).comp
      (X.restrictStalkIso D.isOpenEmbedding x).hom.hom
  have he : ∀ g, IsUnit g ↔ e g ≠ 0 := fun g => by
    refine (isUnit_map_iff (X.restrictStalkIso D.isOpenEmbedding x).commRingCatIsoToRingEquiv
      g).symm.trans ?_
    exact analyticRestrictionSheafCommRing.isUnit_stalk_iff (𝕜 := ℂ) (A := M'.A) _
  have := M.eval_germ_c_app ψ hψ x e he (fun a => by
      change analyticRestrictionSheafCommRing.eval ℂ M'.A _
        ((X.restrictStalkIso D.isOpenEmbedding x).hom ((X.restrict D.isOpenEmbedding).presheaf.germ
          ⊤ x trivial _)) = a
      erw [LocallyRingedSpace.restrictStalkIso_hom_eq_germ_apply]
      erw [analyticRestrictionSheafCommRing.eval_germ, globalConstantsOver_hom_comp,
        M'.globalConstantsOver_structureMap]
      rfl) W hx t
  change analyticRestrictionSheafCommRing.eval ℂ M'.A _
    ((X.restrictStalkIso D.isOpenEmbedding x).hom ((X.restrict D.isOpenEmbedding).presheaf.germ
      _ x hx _)) = _ at this
  erw [LocallyRingedSpace.restrictStalkIso_hom_eq_germ_apply] at this
  erw [analyticRestrictionSheafCommRing.eval_germ] at this
  exact this

/-- Finitely many sections of the structure sheaf of a local model are, near each point, the restrictions of the coordinates of one map that is holomorphic on an open set of `ℂⁿ`. -/
theorem exists_analyticOnNhd_of_sections {m : ℕ} (M : ComplexLocalModel n)
    (V : Opens M.toLocallyRingedSpace) (u : Fin m → M.toLocallyRingedSpace.presheaf.obj (op V))
    (y : V) :
    ∃ O : Set (Fin n → ℂ), IsOpen O ∧ (y.1 : M.A).1 ∈ O ∧ ∃ G : (Fin n → ℂ) → Fin m → ℂ,
      AnalyticOnNhd ℂ G O ∧ ∀ z : V, (z.1 : M.A).1 ∈ O → ∀ j, (u j).1 z = G (z.1 : M.A).1 j := by
  have h := fun j => (u j).2 y
  choose O hO hyO G hG hu using h
  exact ⟨⋂ j, O j, isOpen_iInter_of_finite hO, mem_iInter.2 hyO, fun z j => G j z,
    AnalyticOnNhd.pi fun j => (hG j).mono (iInter_subset _ j),
    fun z hz j => hu j z (mem_iInter.1 hz j)⟩

/-- A map over `ℂ` of local models is holomorphic: near each point `x` of `M'`, the map is the restriction of a map that is holomorphic on an open set of `ℂᵐ`. -/
theorem exists_analyticOnNhd_base {m : ℕ} (M : ComplexLocalModel n) (M' : ComplexLocalModel m)
    (ψ : M'.toLocallyRingedSpace ⟶ M.toLocallyRingedSpace)
    (hψ : ψ ≫ M.structureMap = M'.structureMap) (x : M'.toLocallyRingedSpace) :
    ∃ O : Set (Fin m → ℂ), IsOpen O ∧ (x : M'.A).1 ∈ O ∧ ∃ Φ : (Fin m → ℂ) → Fin n → ℂ,
      AnalyticOnNhd ℂ Φ O ∧ ∀ y : M'.toLocallyRingedSpace, (y : M'.A).1 ∈ O →
        (ψ.base y : M.A).1 = Φ (y : M'.A).1 := by
  let V : Opens M'.toLocallyRingedSpace := (Opens.map ψ.base).obj ⊤
  let u : Fin n → M'.toLocallyRingedSpace.presheaf.obj (op V) := fun i =>
    ψ.c.app (op ⊤) (M.coordSection ⊤ i)
  obtain ⟨O, hO, hxO, Φ, hΦ, hu⟩ := M'.exists_analyticOnNhd_of_sections V u ⟨x, trivial⟩
  refine ⟨O, hO, hxO, Φ, hΦ, fun y hy => funext fun i => ?_⟩
  exact (M.c_app_apply M' ψ hψ ⊤ y trivial (M.coordSection ⊤ i)).symm.trans (hu ⟨y, trivial⟩ hy i)

end MinimalModel.ComplexLocalModel

namespace MinimalModel.ReducedComplexSpace.Chart

variable {n : ℕ} {M₀ : ComplexLocalModel n} (c : M₀.toReducedComplexSpace.Chart)

/-- The coordinates of a chart of a local model are holomorphic: near each point of the chart, they are the restriction of a map that is holomorphic on an open set of `ℂⁿ`. -/
theorem exists_analyticOnNhd_coord (y : c.domain) :
    ∃ O : Set (Fin n → ℂ), IsOpen O ∧ (y.1 : M₀.A).1 ∈ O ∧ ∃ G : (Fin n → ℂ) → Fin c.dim → ℂ,
      AnalyticOnNhd ℂ G O ∧ ∀ z : c.domain, (z.1 : M₀.A).1 ∈ O → c.coord z = G (z.1 : M₀.A).1 := by
  let X := M₀.toLocallyRingedSpace
  let V : Opens X :=
    c.domain.isOpenEmbedding.functor.obj ((Opens.map c.iso.hom.base).obj ⊤)
  let u : Fin c.dim → X.presheaf.obj (op V) := fun j =>
    c.iso.hom.c.app (op ⊤) (c.model.coordSection ⊤ j)
  obtain ⟨O, hO, hyO, G, hG, hu⟩ := M₀.exists_analyticOnNhd_of_sections V u ⟨y.1, y, trivial, rfl⟩
  refine ⟨O, hO, hyO, G, hG, fun z hz => funext fun j => ?_⟩
  rw [← hu ⟨z.1, z, trivial, rfl⟩ hz j]
  exact (c.model.c_app_apply_restrict M₀ c.domain c.iso.hom c.iso_comp ⊤ z trivial
    (c.model.coordSection ⊤ j)).symm

/-- The inverse of a chart of a local model is holomorphic: near the coordinates of each point of the chart, the inverse map is the restriction of a map that is holomorphic on an open set of `ℂᵐ`. -/
theorem exists_analyticOnNhd_inv (y : c.domain) :
    ∃ O : Set (Fin c.dim → ℂ), IsOpen O ∧ c.coord y ∈ O ∧ ∃ H : (Fin c.dim → ℂ) → Fin n → ℂ,
      AnalyticOnNhd ℂ H O ∧ ∀ z : c.domain, c.coord z ∈ O → H (c.coord z) = (z.1 : M₀.A).1 := by
  let X := M₀.toReducedComplexSpace.toLocallyRingedSpace
  let ψ : c.model.toLocallyRingedSpace ⟶ M₀.toLocallyRingedSpace :=
    c.iso.inv ≫ X.ofRestrict c.domain.isOpenEmbedding
  have hψ : ψ ≫ M₀.structureMap = c.model.structureMap := by
    change (c.iso.inv ≫ X.ofRestrict _) ≫ M₀.toReducedComplexSpace.structureMap = _
    rw [Category.assoc, ← c.iso_comp, Iso.inv_hom_id_assoc]
  have hbase : ∀ z : c.domain, (ψ.base (c.iso.hom.base z) : M₀.A) = (z.1 : M₀.A) := fun z => by
    have h2 : c.iso.inv.base (c.iso.hom.base z) = z := congr($(c.iso.hom_inv_id).base z)
    change (c.iso.inv.base (c.iso.hom.base z)).1 = _
    rw [h2]
  obtain ⟨O, hO, hyO, H, hH, hu⟩ :=
    M₀.exists_analyticOnNhd_base c.model ψ hψ (c.iso.hom.base y)
  refine ⟨O, hO, hyO, H, hH, fun z hz => ?_⟩
  rw [← hbase z]
  exact (hu _ hz).symm

end MinimalModel.ReducedComplexSpace.Chart

namespace MinimalModel

open scoped ContDiff Manifold Topology

section Opens

variable {n : ℕ} {s : Opens (Fin n → ℂ)}

/-- Let `s` be an open set of `ℂⁿ`. Near each point of a chart of the reduced complex space `s`, the coordinates of the chart are given by a holomorphic map `G` on an open set `N` of `ℂⁿ` whose derivative is injective at each point of `N`. The derivative is injective because the inverse of the chart is also holomorphic. -/
theorem ReducedComplexSpace.Chart.exists_analyticOnNhd_ofOpen
    (c : (ComplexLocalModel.ofOpen s.isOpen).toReducedComplexSpace.Chart) (y : c.domain) :
    ∃ N : Set (Fin n → ℂ), IsOpen N ∧ (y.1 : s).1 ∈ N ∧ ∃ G : (Fin n → ℂ) → Fin c.dim → ℂ,
      AnalyticOnNhd ℂ G N ∧ (∀ z ∈ N, Function.Injective (fderiv ℂ G z)) ∧
      ∀ z ∈ N, ∃ w : c.domain, (w.1 : s).1 = z ∧ c.coord w = G z := by
  obtain ⟨O, hO, hyO, G, hG, hGc⟩ := c.exists_analyticOnNhd_coord y
  obtain ⟨O', hO', hyO', H, hH, hHc⟩ := c.exists_analyticOnNhd_inv y
  let D : Set (Fin n → ℂ) := Subtype.val '' (show Set s from
    (c.domain : Set (ComplexLocalModel.ofOpen s.isOpen).toReducedComplexSpace.toLocallyRingedSpace))
  have hD : IsOpen D := s.isOpen.isOpenMap_subtype_val _ c.domain.isOpen
  let N := (O ∩ G ⁻¹' O') ∩ D
  have hN : IsOpen N := (hG.continuousOn.isOpen_inter_preimage hO hO').inter hD
  have hw : ∀ z ∈ N, ∃ w : c.domain, (w.1 : s).1 = z ∧ c.coord w = G z := by
    rintro z ⟨⟨hzO, -⟩, w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, rfl, hGc ⟨w, hw⟩ hzO⟩
  have hHG : ∀ z ∈ N, H (G z) = z := by
    intro z hz
    obtain ⟨w, rfl, hwG⟩ := hw z hz
    rw [← hwG]
    exact hHc w (hwG ▸ hz.1.2)
  refine ⟨N, hN, ⟨⟨hyO, ?_⟩, y.1, y.2, rfl⟩, G, hG.mono fun z hz => hz.1.1, fun z hz => ?_, hw⟩
  · rw [mem_preimage, ← hGc y hyO]
    exact hyO'
  · exact injective_fderiv_of_leftInvOn hN hz (hG z hz.1.1).differentiableAt
      (hH (G z) hz.1.2).differentiableAt hHG

/-- Let `s` be an open set of `ℂⁿ`, let `W` be an open set of `s`, and let `φ` be locally the restriction to `W` of functions with a property `P` in some charts. Then near each point `x` of `W`, `φ` is `F ∘ G`, where `F` has the property `P` on a set `V` of `ℂᵐ` and `G` is a holomorphic map from an open neighbourhood `N` of `x` in `ℂⁿ` to `V` with injective derivative. -/
theorem ReducedComplexSpace.IsLocalRestriction.exists_ofOpen
    {P : (n : ℕ) → ((Fin n → ℂ) → ℝ) → Set (Fin n → ℂ) → Prop}
    (hP : ∀ m F V, P m F V → IsOpen V) {φ : s → ℝ} {W : Set s} (hW : IsOpen W)
    (h : (ComplexLocalModel.ofOpen s.isOpen).toReducedComplexSpace.IsLocalRestriction P φ W)
    (x : s) (hx : x ∈ W) :
    ∃ (m : ℕ) (V : Set (Fin m → ℂ)) (F : (Fin m → ℂ) → ℝ) (N : Set (Fin n → ℂ))
      (G : (Fin n → ℂ) → Fin m → ℂ), P m F V ∧ IsOpen N ∧ x.1 ∈ N ∧ AnalyticOnNhd ℂ G N ∧
      MapsTo G N V ∧ (∀ z ∈ N, Function.Injective (fderiv ℂ G z)) ∧
      ∀ z ∈ N, ∃ hz : z ∈ s, ⟨z, hz⟩ ∈ W ∧ φ ⟨z, hz⟩ = F (G z) := by
  obtain ⟨c, hxc, V, F, hxV, hF, hφ⟩ := h x hx
  obtain ⟨N, hN, hxN, G, hG, hinj, hw⟩ := c.exists_analyticOnNhd_ofOpen ⟨x, hxc⟩
  have hW' : IsOpen (Subtype.val '' W) := s.isOpen.isOpenMap_subtype_val _ hW
  let N' := (N ∩ G ⁻¹' V) ∩ Subtype.val '' W
  have hN' : IsOpen N' :=
    (hG.continuousOn.isOpen_inter_preimage hN (hP _ F V hF)).inter hW'
  obtain ⟨w₀, hw₀, hw₀G⟩ := hw x.1 hxN
  have hw₀x : w₀ = ⟨x, hxc⟩ := Subtype.ext (Subtype.ext hw₀)
  refine ⟨c.dim, V, F, N', G, hF, hN', ⟨⟨hxN, ?_⟩, x, hx, rfl⟩, hG.mono fun z hz => hz.1.1,
    fun z hz => hz.1.2, fun z hz => hinj z hz.1.1, fun z hz => ?_⟩
  · rw [mem_preimage, ← hw₀G, hw₀x]
    exact hxV
  · obtain ⟨⟨hzN, hzV⟩, z', hz'W, rfl⟩ := hz
    obtain ⟨w, hwz, hwG⟩ := hw z'.1 hzN
    have hwz' : w.1 = z' := Subtype.ext hwz
    refine ⟨z'.2, hz'W, ?_⟩
    rw [← hwG]
    subst hwz'
    exact hφ w hz'W (hwG ▸ hzV)

/-- On an open set `s` of `ℂⁿ`, the set of the points of the chart at `q` that are in an open set `W` of `s` is open. -/
theorem isOpen_extChartAt_opens_inter (q : s) {W : Set s} (hW : IsOpen W) :
    IsOpen ((extChartAt 𝓘(ℂ, Fin n → ℂ) q).target ∩ (extChartAt 𝓘(ℂ, Fin n → ℂ) q).symm ⁻¹' W) :=
  (continuousOn_extChartAt_symm q).isOpen_inter_preimage (isOpen_extChartAt_target q) hW

/-- Let `s` be an open set of `ℂⁿ`. A function on an open set `W` of the reduced complex space `s` that is locally the restriction of strictly plurisubharmonic functions in some charts is strictly plurisubharmonic in the chart of the manifold `s` at each point. -/
theorem ReducedComplexSpace.IsLocalRestriction.strictPlurisubharmonicOn_ofOpen {φ : s → ℝ}
    {W : Set s} (hW : IsOpen W)
    (h : (ComplexLocalModel.ofOpen s.isOpen).toReducedComplexSpace.IsLocalRestriction
      (fun _ => StrictPlurisubharmonicOn) φ W) (q : s) :
    StrictPlurisubharmonicOn (φ ∘ (extChartAt 𝓘(ℂ, Fin n → ℂ) q).symm)
      ((extChartAt 𝓘(ℂ, Fin n → ℂ) q).target ∩ (extChartAt 𝓘(ℂ, Fin n → ℂ) q).symm ⁻¹' W) := by
  refine StrictPlurisubharmonicOn.of_forall_nhds (isOpen_extChartAt_opens_inter q hW)
    fun z hz => ?_
  have hzs : z ∈ s := by have := hz.1; rwa [extChartAt_opens_target] at this
  let z' : s := ⟨z, hzs⟩
  have hz'W : z' ∈ W := by
    have := hz.2
    rwa [mem_preimage, show z = z'.1 from rfl, extChartAt_opens_symm_apply] at this
  obtain ⟨m, V, F, N, G, hF, hN, hzN, hG, hGV, hinj, hφ⟩ :=
    h.exists_ofOpen (fun _ _ _ hF => hF.1) hW z' hz'W
  refine ⟨N ∩ s, hN.inter s.isOpen, ⟨hzN, hzs⟩, ?_⟩
  refine (hF.comp (hN.inter s.isOpen) (hG.contDiffOn_of_completeSpace.mono inter_subset_left)
    (hGV.mono_left inter_subset_left) fun w hw => hinj w hw.1).congr fun w hw => ?_
  obtain ⟨hws, -, hφw⟩ := hφ w hw.1
  let w' : s := ⟨w, hws⟩
  change φ ((extChartAt 𝓘(ℂ, Fin n → ℂ) q).symm w'.1) = F (G w)
  rw [extChartAt_opens_symm_apply]
  exact hφw

/-- Let `s` be an open set of `ℂⁿ`. A function on an open set `W` of the reduced complex space `s` that is locally the restriction of pluriharmonic functions in some charts is pluriharmonic in the chart of the manifold `s` at each point. -/
theorem ReducedComplexSpace.IsLocalRestriction.pluriharmonicOn_ofOpen {φ : s → ℝ}
    {W : Set s} (hW : IsOpen W)
    (h : (ComplexLocalModel.ofOpen s.isOpen).toReducedComplexSpace.IsLocalRestriction
      (fun _ => PluriharmonicOn) φ W) (q : s) :
    PluriharmonicOn (φ ∘ (extChartAt 𝓘(ℂ, Fin n → ℂ) q).symm)
      ((extChartAt 𝓘(ℂ, Fin n → ℂ) q).target ∩ (extChartAt 𝓘(ℂ, Fin n → ℂ) q).symm ⁻¹' W) := by
  refine PluriharmonicOn.of_forall_nhds (isOpen_extChartAt_opens_inter q hW) fun z hz => ?_
  have hzs : z ∈ s := by have := hz.1; rwa [extChartAt_opens_target] at this
  let z' : s := ⟨z, hzs⟩
  have hz'W : z' ∈ W := by
    have := hz.2
    rwa [mem_preimage, show z = z'.1 from rfl, extChartAt_opens_symm_apply] at this
  obtain ⟨m, V, F, N, G, hF, hN, hzN, hG, hGV, -, hφ⟩ :=
    h.exists_ofOpen (fun _ _ _ hF => hF.1) hW z' hz'W
  refine ⟨N ∩ s, hN.inter s.isOpen, ⟨hzN, hzs⟩, ?_⟩
  refine (hF.comp (hN.inter s.isOpen) (hG.contDiffOn_of_completeSpace.mono inter_subset_left)
    (hGV.mono_left inter_subset_left)).congr fun w hw => ?_
  obtain ⟨hws, -, hφw⟩ := hφ w hw.1
  let w' : s := ⟨w, hws⟩
  change φ ((extChartAt 𝓘(ℂ, Fin n → ℂ) q).symm w'.1) = F (G w)
  rw [extChartAt_opens_symm_apply]
  exact hφw

/-- A Kähler form on the reduced complex space `s`, an open set of `ℂⁿ`, is a Kähler form on the manifold `s`, with the same potentials. This is the converse of `KahlerPotentials.toComplexSpace`. -/
def ReducedComplexSpace.KahlerPotentials.toManifold
    (K : (ComplexLocalModel.ofOpen s.isOpen).toReducedComplexSpace.KahlerPotentials) :
    MinimalModel.KahlerPotentials (Fin n → ℂ) s where
  domain := K.domain
  isOpen_domain := K.isOpen_domain
  mem_domain := K.mem_domain
  potential := K.potential
  strictPlurisubharmonicOn p :=
    (K.strictPlurisubharmonic p).strictPlurisubharmonicOn_ofOpen (K.isOpen_domain p)
  pluriharmonicOn p p' :=
    (K.pluriharmonic p p').pluriharmonicOn_ofOpen ((K.isOpen_domain p).inter (K.isOpen_domain p'))

/-- The map `KahlerPotentials.toManifold` keeps the potentials. -/
theorem ReducedComplexSpace.KahlerPotentials.toManifold_potential
    (K : (ComplexLocalModel.ofOpen s.isOpen).toReducedComplexSpace.KahlerPotentials) :
    K.toManifold.potential = K.potential :=
  rfl

/-- The map `KahlerPotentials.toManifold` is inverse to `KahlerPotentials.toComplexSpace`. -/
theorem ReducedComplexSpace.KahlerPotentials.toManifold_toComplexSpace
    (K : (ComplexLocalModel.ofOpen s.isOpen).toReducedComplexSpace.KahlerPotentials) :
    K.toManifold.toComplexSpace = K :=
  rfl

/-- The map `KahlerPotentials.toComplexSpace` is inverse to `KahlerPotentials.toManifold`. -/
theorem KahlerPotentials.toComplexSpace_toManifold (K : KahlerPotentials (Fin n → ℂ) s) :
    K.toComplexSpace.toManifold = K :=
  rfl

end Opens

end MinimalModel
