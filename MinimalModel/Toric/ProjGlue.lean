/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.ProjAwayCompat
import MinimalModel.Toric.ToricVarietyIntegral
import MinimalModel.Toric.VertexChart

/-!
# The morphism from a toric variety to `Proj k[S_D]`

Step B4a of milestone S6. Let `Σ` be a fan and `D` a strictly convex integral torus-invariant divisor. Step B3b gives, for each cone `σ` of the fan and each vertex `m_σ` of `D` at `σ`, an open immersion `U_σ ⟶ Proj k[S_D]` onto `D₊(s_σ)`, where `s_σ = (m_σ, 1)`. This file glues these charts to a morphism `X_Σ ⟶ Proj k[S_D]` (Cox, Little and Schenck, proof of Theorem 7.1.13).

* Each cone `τ` lies in a maximal cone `σ`, and `D` has a vertex `m_σ` at `σ`. The chart of `τ` is `U_τ ⟶ U_σ ⟶ Proj k[S_D]` (`MinimalModel.Toric.Fan.vertexAboveChart`).
* This does not depend on the choice of `σ` and `m_σ` (`MinimalModel.Toric.Fan.vertexAboveChart_congr`). Let `m₁` and `m₂` be vertices at two cones `σ₁` and `σ₂` that contain `τ`. An element `(m, d)` of `S_D` of degree `d` goes to `χ^(m - d m₁)` in the first chart and to `χ^(m - d m₂)` in the second chart. The quotient `s₂ / s₁` goes to `χ^(m₂ - m₁)`, and `m - d m₁ = (m - d m₂) + d (m₂ - m₁)`. This is the gluing criterion `AlgebraicGeometry.Proj.specMap_awayι_eq`.
* So the charts form a cocone on the chart functor, and its colimit map is a morphism `X_Σ ⟶ Proj k[S_D]` (`MinimalModel.Toric.Fan.toricVarietyToProj`). On the chart `U_σ` of a cone with a vertex `m_σ`, it is the vertex chart of B3b, so it is an open immersion there (`MinimalModel.Toric.Fan.toricChart_toricVarietyToProj_vertex`, `MinimalModel.Toric.Fan.isOpenImmersion_toricChart_toricVarietyToProj`).
* For a complete fan, the morphism is a morphism over `k` (`MinimalModel.Toric.Fan.toricVarietyToProj_sectionProjStr`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AddMonoidAlgebra HomogeneousLocalization

noncomputable section

namespace AddMonoidAlgebra

/-- Two additive maps out of a monoid algebra agree on an element of the grade `i` when they agree on the monomials of degree `i`. -/
theorem eq_of_mem_gradeBy {k M N ι : Type*} [CommSemiring k] [AddMonoid M] [AddCommMonoid N]
    {deg : M → ι} {i : ι} (f g : AddMonoidAlgebra k M →+ N)
    (h : ∀ m c, deg m = i → f (single m c) = g (single m c)) {a : AddMonoidAlgebra k M}
    (ha : a ∈ gradeBy k deg i) : f a = g a := by
  rw [← sum_coeff_single a, map_finsuppSum, map_finsuppSum]
  exact Finsupp.sum_congr fun m hm => h m _ (ha m hm)

end AddMonoidAlgebra

namespace MinimalModel.Toric.Fan

variable {n : ℕ}

/-- A vertex of `D` above a cone `τ`: a cone `σ` of the fan with `τ ≤ σ`, and a vertex `m_σ` of `D` at `σ`. -/
structure VertexAbove (F : Fan n) (D : F.TDivisor ℤ) (τ : PointedCone ℝ (NR n)) where
  /-- The cone that contains `τ`. -/
  cone : PointedCone ℝ (NR n)
  /-- The vertex of `D` at the cone. -/
  vertex : Fin n → ℤ
  le : τ ≤ cone
  mem : cone ∈ F.cones
  isVertex : F.IsVertex D cone vertex

variable {F : Fan n} {D : F.TDivisor ℤ} {τ σ : PointedCone ℝ (NR n)} {m : Fin n → ℤ}

/-- A strictly convex divisor has a vertex above each cone of the fan. The cone lies in a maximal cone, and the divisor has a vertex there. -/
theorem IsStrictlyConvex.nonempty_vertexAbove (hD : F.IsStrictlyConvex D) (hτ : τ ∈ F.cones) :
    Nonempty (VertexAbove F D τ) := by
  obtain ⟨σ, hle, hmax⟩ := F.finite.exists_le_maximal hτ
  obtain ⟨m, hm⟩ := hD.exists_isVertex hmax
  exact ⟨⟨σ, m, hle, hmax.prop, hm⟩⟩

/-- A choice of a vertex of `D` above each cone of the fan, for a strictly convex divisor. -/
def IsStrictlyConvex.vertexAbove (hD : F.IsStrictlyConvex D) (τ : F.Cone) : VertexAbove F D τ.1 :=
  (hD.nonempty_vertexAbove τ.2).some

/-- A vertex above a cone `σ` is a vertex above each cone `τ ≤ σ`. -/
def VertexAbove.ofLE (v : VertexAbove F D σ) (h : τ ≤ σ) : VertexAbove F D τ :=
  ⟨v.cone, v.vertex, h.trans v.le, v.mem, v.isVertex⟩

variable (k : Type u) [Field k]

/-- The chart `U_τ ⟶ U_σ ⟶ Proj k[S_D]` of a cone `τ`, through a vertex `m_σ` above `τ`. -/
def vertexAboveChart (v : VertexAbove F D τ) : affineToric k τ ⟶ F.sectionProj k D :=
  affineToricMap k v.le ≫ vertexChart k v.mem v.isVertex

/-- The ring map `k[S_D]_(s_σ) ≅ k[S_σ] → k[S_τ]` of the chart of `τ`. -/
def vertexAboveHom (v : VertexAbove F D τ) :
    CommRingCat.of (Away (F.sectionGrading k D) (single (vertexElem v.isVertex) (1 : k))) ⟶
      CommRingCat.of (AddMonoidAlgebra k (dualMonoid τ)) :=
  (vertexAwayEquiv k v.mem v.isVertex).toCommRingCatIso.hom ≫
    CommRingCat.ofHom (dualMonoidMap k v.le)

/-- The ring map of the chart of `τ` sends `a / s_σⁱ` to the image of `a` under `π`. -/
theorem vertexAboveHom_mk (v : VertexAbove F D τ) (i : ℕ) (a : F.SectionRing k D)
    (ha : a ∈ F.sectionGrading k D (i • 1)) :
    (vertexAboveHom k v).hom
        (Away.mk (F.sectionGrading k D) (single_vertexElem_mem k v.mem v.isVertex) i a ha) =
      dualMonoidMap k v.le ((vertexAwayChart v.mem v.isVertex).dehomogenize a) :=
  congrArg (dualMonoidMap k v.le) ((vertexAwayChart v.mem v.isVertex).awayTo_mk (k := k) i a ha)

theorem vertexAboveChart_eq (v : VertexAbove F D τ) :
    vertexAboveChart k v = Spec.map (vertexAboveHom k v) ≫
      Proj.awayι (F.sectionGrading k D) (single (vertexElem v.isVertex) (1 : k))
        (single_vertexElem_mem k v.mem v.isVertex) one_pos := by
  rw [vertexAboveHom, Spec.map_comp, Category.assoc]
  rfl

theorem vertexAwayChart_π (hσ : σ ∈ F.cones) (h : F.IsVertex D σ m) :
    (vertexAwayChart hσ h).π = vertexProj hσ h.1 :=
  rfl

/-- **The chart of a cone does not depend on the vertex.** Let `m₁` and `m₂` be vertices of `D` at two cones that contain `τ`. Then the two charts `U_τ ⟶ Proj k[S_D]` agree. An element `(m, d)` of `S_D` goes to `χ^(m - d m₁)` and to `χ^(m - d m₂)`, the quotient `s₂ / s₁` goes to `χ^(m₂ - m₁)`, and `m - d m₁ = (m - d m₂) + d (m₂ - m₁)`. -/
theorem vertexAboveChart_congr (v₁ v₂ : VertexAbove F D τ) :
    vertexAboveChart k v₁ = vertexAboveChart k v₂ := by
  rw [vertexAboveChart_eq, vertexAboveChart_eq, ← CommRingCat.ofHom_hom (vertexAboveHom k v₁),
    ← CommRingCat.ofHom_hom (vertexAboveHom k v₂)]
  refine Proj.specMap_awayι_eq _ (R := CommRingCat.of (AddMonoidAlgebra k (dualMonoid τ)))
    (single_vertexElem_mem k v₁.mem v₁.isVertex) (single_vertexElem_mem k v₂.mem v₂.isVertex)
    (vertexAboveHom k v₁).hom (vertexAboveHom k v₂).hom (fun i a ha => ?_)
  rw [vertexAboveHom_mk, vertexAboveHom_mk, vertexAboveHom_mk]
  refine AddMonoidAlgebra.eq_of_mem_gradeBy
    ((dualMonoidMap k v₁.le).comp (vertexAwayChart v₁.mem v₁.isVertex).dehomogenize).toAddMonoidHom
    ((AddMonoidHom.mulRight ((dualMonoidMap k v₁.le)
        ((vertexAwayChart v₁.mem v₁.isVertex).dehomogenize
          (single (vertexElem v₂.isVertex) (1 : k))) ^ i)).comp
      ((dualMonoidMap k v₂.le).comp (vertexAwayChart v₂.mem v₂.isVertex).dehomogenize).toAddMonoidHom)
    (fun x r hx => ?_) ha
  show dualMonoidMap k v₁.le ((vertexAwayChart v₁.mem v₁.isVertex).dehomogenize (single x r)) =
    dualMonoidMap k v₂.le ((vertexAwayChart v₂.mem v₂.isVertex).dehomogenize (single x r)) *
      dualMonoidMap k v₁.le ((vertexAwayChart v₁.mem v₁.isVertex).dehomogenize
        (single (vertexElem v₂.isVertex) (1 : k))) ^ i
  simp only [AwayMonoidChart.dehomogenize_single, dualMonoidMap_single, single_pow, one_pow,
    single_mul_single, mul_one]
  congr 1
  apply Subtype.ext
  simp only [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul, AddSubmonoid.coe_inclusion,
    vertexAwayChart_π, vertexProj_coe, vertexElem_coe, one_smul]
  have hx0 := (F.mem_sectionMonoid.mp x.2).1
  rw [smul_eq_mul, mul_one, sectionDeg_apply] at hx
  have hx2 : (x : (Fin n → ℤ) × ℤ).2 = (i : ℤ) := by omega
  rw [hx2]
  funext j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
    Pi.natCast_apply]
  ring

/-- The chart of a cone `τ ≤ σ` is the chart of `σ` on `U_τ`. -/
theorem vertexAboveChart_ofLE (v : VertexAbove F D σ) (h : τ ≤ σ) :
    affineToricMap k h ≫ vertexAboveChart k v = vertexAboveChart k (v.ofLE h) := by
  rw [vertexAboveChart, vertexAboveChart, ← Category.assoc, affineToricMap_comp]
  try rfl

/-- The chart of a cone `τ` through a vertex above `τ` is an open immersion. The map `U_τ ⟶ U_σ` of a face is an open immersion, and so is the vertex chart of `σ`. -/
theorem isOpenImmersion_vertexAboveChart (hτ : τ ∈ F.cones) (v : VertexAbove F D τ) :
    IsOpenImmersion (vertexAboveChart k v) := by
  have := isOpenImmersion_affineToricMap k (F.rational _ v.mem)
    (F.isFaceOf_of_le_of_mem v.mem hτ v.le) v.le
  exact IsOpenImmersion.comp (affineToricMap k v.le) (vertexChart k v.mem v.isVertex)

/-- The charts `U_τ ⟶ Proj k[S_D]` of the cones of the fan, as a cocone on the chart functor. -/
def projCocone (hD : F.IsStrictlyConvex D) : Cocone (F.chartFunctor k) where
  pt := F.sectionProj k D
  ι :=
    { app τ := vertexAboveChart k (hD.vertexAbove τ)
      naturality τ σ f := by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
        exact (vertexAboveChart_ofLE k _ _).trans (vertexAboveChart_congr k _ _) }

/-- **The morphism `X_Σ ⟶ Proj k[S_D]`** of a strictly convex integral divisor `D`, glued from the vertex charts (Cox, Little and Schenck, proof of Theorem 7.1.13). -/
def toricVarietyToProj (hD : F.IsStrictlyConvex D) : F.toricVariety k ⟶ F.sectionProj k D :=
  colimit.desc (F.chartFunctor k) (projCocone k hD)

theorem toricChart_toricVarietyToProj (hD : F.IsStrictlyConvex D) (τ : F.Cone) :
    F.toricChart k τ ≫ toricVarietyToProj k hD = vertexAboveChart k (hD.vertexAbove τ) :=
  colimit.ι_desc (projCocone k hD) τ

/-- On the chart `U_τ`, the morphism `X_Σ ⟶ Proj k[S_D]` is the chart through any vertex above `τ`. -/
theorem toricChart_toricVarietyToProj_eq (hD : F.IsStrictlyConvex D) (τ : F.Cone)
    (v : VertexAbove F D τ.1) :
    F.toricChart k τ ≫ toricVarietyToProj k hD = vertexAboveChart k v :=
  (toricChart_toricVarietyToProj k hD τ).trans (vertexAboveChart_congr k _ _)

/-- **On the chart of a cone with a vertex, the morphism is the vertex chart.** Let `m_σ` be a vertex of `D` at a cone `σ`. On the chart `U_σ`, the morphism `X_Σ ⟶ Proj k[S_D]` is the vertex chart `U_σ ⟶ Proj k[S_D]` of B3b, an open immersion onto `D₊(s_σ)`. -/
theorem toricChart_toricVarietyToProj_vertex (hD : F.IsStrictlyConvex D) (σ : F.Cone)
    (h : F.IsVertex D σ.1 m) :
    F.toricChart k σ ≫ toricVarietyToProj k hD = vertexChart k σ.2 h := by
  refine (toricChart_toricVarietyToProj_eq k hD σ ⟨σ.1, m, le_rfl, σ.2, h⟩).trans ?_
  show affineToricMap k (le_refl σ.1) ≫ vertexChart k σ.2 h = _
  rw [affineToricMap_refl, Category.id_comp]

/-- **The morphism `X_Σ ⟶ Proj k[S_D]` is an open immersion on each chart** (Cox, Little and Schenck, proof of Theorem 7.1.13). -/
theorem isOpenImmersion_toricChart_toricVarietyToProj (hD : F.IsStrictlyConvex D) (τ : F.Cone) :
    IsOpenImmersion (F.toricChart k τ ≫ toricVarietyToProj k hD) := by
  rw [toricChart_toricVarietyToProj]
  exact isOpenImmersion_vertexAboveChart k τ.2 _

/-- The ring map of the chart of `τ` is a map of `k`-algebras: it sends the constant `r` of the section ring to the constant `r` of `k[S_τ]`. -/
theorem vertexAboveHom_fromZeroRingHom (hF : F.IsComplete) (v : VertexAbove F D τ) (r : k) :
    (vertexAboveHom k v).hom (fromZeroRingHom (F.sectionGrading k D)
      (Submonoid.powers (single (vertexElem v.isVertex) (1 : k)))
        (F.sectionGradingZeroEquiv k hF D r)) =
      algebraMap k (AddMonoidAlgebra k (dualMonoid τ)) r := by
  generalize ha_def : F.sectionGradingZeroEquiv k hF D r = a
  have ha : (a : F.SectionRing k D) = single 0 (algebraMap k k r) := by
    rw [← ha_def]
    simp only [sectionGradingZeroEquiv, gradingZeroEquiv, RingEquiv.ofBijective_apply,
      SetLike.GradeZero.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply]
  have hmem : (a : F.SectionRing k D) ∈ F.sectionGrading k D (0 • 1) := by
    simpa using a.2
  have h0 : fromZeroRingHom (F.sectionGrading k D)
      (Submonoid.powers (single (vertexElem v.isVertex) (1 : k))) a =
      Away.mk (F.sectionGrading k D) (single_vertexElem_mem k v.mem v.isVertex) 0 a hmem := by
    apply val_injective
    rw [Away.val_mk]
    change Localization.mk (a : F.SectionRing k D)
      ⟨((1 : F.sectionGrading k D 0) : F.SectionRing k D), _⟩ = _
    congr 1
    all_goals exact Subtype.ext (by simp)
  rw [h0, vertexAboveHom_mk]
  simp only [ha, AwayMonoidChart.dehomogenize_single, map_zero, dualMonoidMap_single]
  try rfl

/-- The chart of a cone `τ` is a morphism over `k`. -/
theorem vertexAboveChart_sectionProjStr (hF : F.IsComplete) (v : VertexAbove F D τ) :
    vertexAboveChart k v ≫ F.sectionProjStr k hF D = affineToricHom k τ := by
  have e : (Spec.map (vertexAboveHom k v) ≫
      Proj.awayι (F.sectionGrading k D) (single (vertexElem v.isVertex) (1 : k))
        (single_vertexElem_mem k v.mem v.isVertex) one_pos) ≫ F.sectionProjStr k hF D =
      Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (dualMonoid τ)))) := by
    rw [sectionProjStr, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
      ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    exact vertexAboveHom_fromZeroRingHom k hF v r
  rw [vertexAboveChart_eq]
  exact e

/-- **The morphism `X_Σ ⟶ Proj k[S_D]` is a morphism over `k`**, for a complete fan and a strictly convex integral divisor `D`. -/
theorem toricVarietyToProj_sectionProjStr (hF : F.IsComplete) (hD : F.IsStrictlyConvex D) :
    toricVarietyToProj k hD ≫ F.sectionProjStr k hF D = F.toricVarietyHom k := by
  refine colimit.hom_ext fun τ => ?_
  change F.toricChart k τ ≫ toricVarietyToProj k hD ≫ F.sectionProjStr k hF D =
    F.toricChart k τ ≫ F.toricVarietyHom k
  rw [reassoc_of% toricChart_toricVarietyToProj k hD τ, toricChart_toricVarietyHom]
  exact vertexAboveChart_sectionProjStr k hF _

/-- **The charts glue to a morphism `X_Σ ⟶ Proj k[S_D]` over `k`.** Let `Σ` be a complete fan and `D` a strictly convex integral torus-invariant divisor. Then there is a morphism `X_Σ ⟶ Proj k[S_D]` over `k`. It is an open immersion on each chart `U_τ`, and on the chart `U_σ` of a cone with a vertex `m_σ` it is the vertex chart onto `D₊(s_σ)` (Cox, Little and Schenck, proof of Theorem 7.1.13). -/
theorem exists_toricVarietyToProj (hF : F.IsComplete) (hD : F.IsStrictlyConvex D) :
    ∃ f : F.toricVariety k ⟶ F.sectionProj k D,
      f ≫ F.sectionProjStr k hF D = F.toricVarietyHom k ∧
        (∀ τ : F.Cone, IsOpenImmersion (F.toricChart k τ ≫ f)) ∧
          ∀ (σ : F.Cone) (m : Fin n → ℤ) (h : F.IsVertex D σ.1 m),
            F.toricChart k σ ≫ f = vertexChart k σ.2 h :=
  ⟨toricVarietyToProj k hD, toricVarietyToProj_sectionProjStr k hF hD,
    isOpenImmersion_toricChart_toricVarietyToProj k hD,
    fun σ _ h => toricChart_toricVarietyToProj_vertex k hD σ h⟩

end MinimalModel.Toric.Fan
