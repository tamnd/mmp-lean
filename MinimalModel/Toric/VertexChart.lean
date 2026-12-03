/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.MonoidAlgebraAwayMonoid
import MinimalModel.Toric.Ample
import MinimalModel.Toric.SectionRing

/-!
# The vertex charts of `Proj k[S_D]`

Step B3b of milestone S6. Let `Σ` be a fan and `D = Σ a_ρ D_ρ` an integral torus-invariant divisor. Let `σ` be a cone of `Σ` and `m_σ` a vertex of `D` at `σ`: a lattice point with `⟨m_σ, u_ρ⟩ = -a_ρ` for the rays `ρ` in `σ` and `⟨m_σ, u_ρ⟩ > -a_ρ` for the other rays (`MinimalModel.Toric.Fan.IsVertex`). A strictly convex divisor has a vertex at each maximal cone. Then `s_σ = (m_σ, 1)` is an element of degree one of the section monoid `S_D` (`MinimalModel.Toric.Fan.vertexElem`), and the open set `D₊(s_σ)` of `Proj k[S_D]` is the chart `U_σ = Spec k[S_σ]` (Cox, Little and Schenck, proof of Theorem 7.1.13).

* The map `π (m, d) = m - d m_σ` sends `S_D` to `S_σ` (`MinimalModel.Toric.Fan.vertexProj`), since `⟨m - d m_σ, u_ρ⟩ = ⟨m, u_ρ⟩ + d a_ρ ≥ 0` for the rays `ρ` in `σ`.
* The degree and `π` together are injective on `S_D`, and each `m ∈ S_σ` is `π (m + d m_σ, d)` for `d` large (`MinimalModel.Toric.Fan.vertexLift`). The term `d (⟨m_σ, u_ρ⟩ + a_ρ) ≥ d` makes the inequalities of the rays outside `σ` true.
* So the part of degree zero of the localization `k[S_D]_(s_σ)` is `k[S_σ]` (`MinimalModel.Toric.Fan.vertexAwayEquiv`), by `AddMonoidAlgebra.AwayMonoidChart.awayEquiv`.
* This gives an open immersion `U_σ ⟶ Proj k[S_D]` (`MinimalModel.Toric.Fan.vertexChart`) with image `D₊(s_σ)` (`MinimalModel.Toric.Fan.opensRange_vertexChart`).
-/

universe u

open CategoryTheory AlgebraicGeometry AddMonoidAlgebra HomogeneousLocalization

noncomputable section

namespace MinimalModel.Toric.Fan

variable {n : ℕ} (F : Fan n)

/-- A vertex `m` of an integral divisor `D = Σ a_ρ D_ρ` at a cone `σ`: `⟨m, u_ρ⟩ = -a_ρ` for each ray `ρ` in `σ`, and `⟨m, u_ρ⟩ > -a_ρ` for each other ray. For a strictly convex divisor and a maximal cone `σ`, this is the lattice point `m_σ` of the support function on `σ`, a vertex of the polytope `P_D` (Cox, Little and Schenck, Section 6.1). -/
def IsVertex (D : F.TDivisor ℤ) (σ : PointedCone ℝ (NR n)) (m : Fin n → ℤ) : Prop :=
  (∀ ρ : F.Ray, ρ.1 ≤ σ → m ⬝ᵥ F.generator ρ = -D ρ) ∧
    ∀ ρ : F.Ray, ¬ρ.1 ≤ σ → -D ρ < m ⬝ᵥ F.generator ρ

variable {F}

/-- A strictly convex divisor has a vertex at each maximal cone. -/
theorem IsStrictlyConvex.exists_isVertex {D : F.TDivisor ℤ} (h : F.IsStrictlyConvex D)
    {σ : PointedCone ℝ (NR n)} (hσ : F.IsMaximalCone σ) : ∃ m, F.IsVertex D σ m :=
  h σ hσ

variable {D : F.TDivisor ℤ} {σ : PointedCone ℝ (NR n)} {m : Fin n → ℤ}

/-- A vertex `m` satisfies `⟨m, u_ρ⟩ ≥ -a_ρ` for each ray `ρ`. -/
theorem IsVertex.le (h : F.IsVertex D σ m) (ρ : F.Ray) : -D ρ ≤ m ⬝ᵥ F.generator ρ := by
  by_cases hρ : ρ.1 ≤ σ
  · exact (h.1 ρ hρ).ge
  · exact (h.2 ρ hρ).le

/-- The element `s_σ = (m, 1)` of degree one of the section monoid `S_D`, for a vertex `m`. -/
def vertexElem (h : F.IsVertex D σ m) : F.sectionMonoid D :=
  ⟨(m, 1), F.mem_sectionMonoid.mpr ⟨zero_le_one, fun ρ => by
    show 0 ≤ m ⬝ᵥ F.generator ρ + D ρ * 1
    linarith [h.le ρ]⟩⟩

theorem vertexElem_coe (h : F.IsVertex D σ m) :
    (vertexElem h : (Fin n → ℤ) × ℤ) = (m, 1) :=
  rfl

theorem sectionDeg_vertexElem (h : F.IsVertex D σ m) : F.sectionDeg D (vertexElem h) = 1 :=
  rfl

/-- The point `m - d m_σ` lies in `S_σ`, for `(m, d) ∈ S_D` and a cone `σ` of the fan. -/
theorem sub_smul_mem_dualMonoid (hσ : σ ∈ F.cones)
    (h : ∀ ρ : F.Ray, ρ.1 ≤ σ → m ⬝ᵥ F.generator ρ = -D ρ) (x : F.sectionMonoid D) :
    (x : (Fin n → ℤ) × ℤ).1 - (x : (Fin n → ℤ) × ℤ).2 • m ∈ dualMonoid σ := by
  refine (F.mem_dualMonoid_iff_generator hσ _).mpr fun ρ hρ => ?_
  have hx := (F.mem_sectionMonoid.mp x.2).2 ρ
  rw [sub_dotProduct, smul_dotProduct, h ρ hρ, smul_eq_mul]
  linarith

/-- The map `π (m, d) = m - d m_σ` from the section monoid `S_D` to `S_σ`. -/
def vertexProj (hσ : σ ∈ F.cones) (h : ∀ ρ : F.Ray, ρ.1 ≤ σ → m ⬝ᵥ F.generator ρ = -D ρ) :
    F.sectionMonoid D →+ dualMonoid σ where
  toFun x := ⟨_, sub_smul_mem_dualMonoid hσ h x⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by
    simp only [AddSubmonoid.coe_add, Prod.fst_add, Prod.snd_add, add_smul]
    abel)

theorem vertexProj_coe (hσ : σ ∈ F.cones) (h : ∀ ρ : F.Ray, ρ.1 ≤ σ → m ⬝ᵥ F.generator ρ = -D ρ)
    (x : F.sectionMonoid D) :
    (vertexProj hσ h x : Fin n → ℤ) = (x : (Fin n → ℤ) × ℤ).1 - (x : (Fin n → ℤ) × ℤ).2 • m :=
  rfl

variable (F) in
/-- The degree `d = Σ_ρ |⟨m', u_ρ⟩|` of the lift of a point `m'` of `S_σ`. -/
def vertexLiftDeg (m' : Fin n → ℤ) : ℤ :=
  ∑ ρ : F.Ray, |m' ⬝ᵥ F.generator ρ|

/-- The pair `(m' + d m_σ, d)` lies in `S_D`, for `m' ∈ S_σ` and `d = Σ_ρ |⟨m', u_ρ⟩|`. For a ray `ρ` in `σ`, the value at `ρ` is `⟨m', u_ρ⟩ ≥ 0`. For another ray, it is `⟨m', u_ρ⟩ + d (⟨m_σ, u_ρ⟩ + a_ρ) ≥ ⟨m', u_ρ⟩ + d ≥ 0`. -/
theorem vertexLift_mem (hσ : σ ∈ F.cones) (h : F.IsVertex D σ m) (x : dualMonoid σ) :
    ((x : Fin n → ℤ) + F.vertexLiftDeg (x : Fin n → ℤ) • m, F.vertexLiftDeg (x : Fin n → ℤ)) ∈
      F.sectionMonoid D := by
  set d := F.vertexLiftDeg (x : Fin n → ℤ) with hd
  have hd0 : 0 ≤ d := Finset.sum_nonneg fun ρ _ => abs_nonneg _
  refine F.mem_sectionMonoid.mpr ⟨hd0, fun ρ => ?_⟩
  show 0 ≤ ((x : Fin n → ℤ) + d • m) ⬝ᵥ F.generator ρ + D ρ * d
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  by_cases hρ : ρ.1 ≤ σ
  · have hx := (F.mem_dualMonoid_iff_generator hσ _).mp x.2 ρ hρ
    rw [h.1 ρ hρ]
    linarith
  · have h1 : 1 ≤ m ⬝ᵥ F.generator ρ + D ρ := by
      have := h.2 ρ hρ
      omega
    have habs : |(x : Fin n → ℤ) ⬝ᵥ F.generator ρ| ≤ d :=
      Finset.single_le_sum (f := fun ρ => |(x : Fin n → ℤ) ⬝ᵥ F.generator ρ|)
        (fun ρ _ => abs_nonneg _) (Finset.mem_univ ρ)
    have hneg := neg_le_abs ((x : Fin n → ℤ) ⬝ᵥ F.generator ρ)
    have hmul : d * 1 ≤ d * (m ⬝ᵥ F.generator ρ + D ρ) := mul_le_mul_of_nonneg_left h1 hd0
    linarith

/-- The lift `(m' + d m_σ, d)` of a point `m'` of `S_σ` to `S_D`, with `π` of the lift equal to `m'`. -/
def vertexLift (hσ : σ ∈ F.cones) (h : F.IsVertex D σ m) (x : dualMonoid σ) : F.sectionMonoid D :=
  ⟨_, vertexLift_mem hσ h x⟩

/-- **The chart data at a vertex.** The element `s_σ = (m_σ, 1)`, the map `π (m, d) = m - d m_σ` to `S_σ` and its section `vertexLift`. The degree and `π` together are injective on `S_D`. -/
def vertexAwayChart (hσ : σ ∈ F.cones) (h : F.IsVertex D σ m) :
    AwayMonoidChart (F.sectionDeg D) (dualMonoid σ) where
  s := vertexElem h
  π := vertexProj hσ h.1
  ℓ := vertexLift hσ h
  deg_s := sectionDeg_vertexElem h
  π_s := Subtype.ext (by simp [vertexProj_coe, vertexElem_coe])
  π_ℓ x := Subtype.ext (by
    rw [vertexProj_coe]
    exact add_sub_cancel_right _ _)
  inj a b hdeg hπ := by
    have ha := (F.mem_sectionMonoid.mp a.2).1
    have hb := (F.mem_sectionMonoid.mp b.2).1
    rw [sectionDeg_apply, sectionDeg_apply] at hdeg
    have h2 : (a : (Fin n → ℤ) × ℤ).2 = (b : (Fin n → ℤ) × ℤ).2 := by omega
    have h1 := congrArg Subtype.val hπ
    rw [vertexProj_coe, vertexProj_coe, h2, sub_left_inj] at h1
    exact Subtype.ext (Prod.ext h1 h2)

variable (k : Type u) [Field k]

/-- **The vertex chart ring.** The part of degree zero of the localization `k[S_D]_(s_σ)` is `k[S_σ]`. -/
def vertexAwayEquiv (hσ : σ ∈ F.cones) (h : F.IsVertex D σ m) :
    Away (F.sectionGrading k D) (single (vertexElem h) (1 : k)) ≃+*
      AddMonoidAlgebra k (dualMonoid σ) :=
  (vertexAwayChart hσ h).awayEquiv (k := k)

/-- The element `s_σ` has degree one in the section ring. -/
theorem single_vertexElem_mem (hσ : σ ∈ F.cones) (h : F.IsVertex D σ m) :
    single (vertexElem h) (1 : k) ∈ F.sectionGrading k D 1 :=
  (vertexAwayChart hσ h).single_s_mem (k := k)

/-- **The vertex chart** `U_σ = Spec k[S_σ] ⟶ Proj k[S_D]`, through the isomorphism `k[S_D]_(s_σ) ≅ k[S_σ]` and the open set `D₊(s_σ)`. -/
def vertexChart (hσ : σ ∈ F.cones) (h : F.IsVertex D σ m) : affineToric k σ ⟶ F.sectionProj k D :=
  Spec.map (vertexAwayEquiv k hσ h).toCommRingCatIso.hom ≫
    Proj.awayι (F.sectionGrading k D) (single (vertexElem h) (1 : k))
      (single_vertexElem_mem k hσ h) one_pos

/-- The vertex chart is an open immersion. -/
instance (hσ : σ ∈ F.cones) (h : F.IsVertex D σ m) : IsOpenImmersion (vertexChart k hσ h) :=
  IsOpenImmersion.comp (Spec.map (vertexAwayEquiv k hσ h).toCommRingCatIso.hom)
    (Proj.awayι (F.sectionGrading k D) (single (vertexElem h) (1 : k))
      (single_vertexElem_mem k hσ h) one_pos)

/-- **The image of the vertex chart is `D₊(s_σ)`.** The chart `U_σ ⟶ Proj k[S_D]` at a vertex `m_σ` is an isomorphism onto the open set `D₊(s_σ)` where `s_σ = (m_σ, 1)` does not vanish (Cox, Little and Schenck, proof of Theorem 7.1.13). -/
theorem opensRange_vertexChart (hσ : σ ∈ F.cones) (h : F.IsVertex D σ m) :
    (vertexChart k hσ h).opensRange =
      Proj.basicOpen (F.sectionGrading k D) (single (vertexElem h) (1 : k)) :=
  (Scheme.Hom.opensRange_comp_of_isIso (Spec.map (vertexAwayEquiv k hσ h).toCommRingCatIso.hom)
    (Proj.awayι (F.sectionGrading k D) (single (vertexElem h) (1 : k))
      (single_vertexElem_mem k hσ h) one_pos)).trans
    (Proj.opensRange_awayι _ _ _ _)

/-- **The vertex charts of a strictly convex divisor.** For a strictly convex integral divisor `D` and a maximal cone `σ`, there is a vertex `m_σ` of `D` at `σ`, and the chart `U_σ ⟶ Proj k[S_D]` at `m_σ` is an open immersion onto `D₊(s_σ)`. -/
theorem IsStrictlyConvex.exists_vertexChart (hD : F.IsStrictlyConvex D) (hσ : F.IsMaximalCone σ) :
    ∃ (m : Fin n → ℤ) (h : F.IsVertex D σ m),
      IsOpenImmersion (vertexChart k (Maximal.prop hσ) h) ∧
        (vertexChart k (Maximal.prop hσ) h).opensRange =
          Proj.basicOpen (F.sectionGrading k D) (single (vertexElem h) (1 : k)) := by
  obtain ⟨m, h⟩ := hD.exists_isVertex hσ
  exact ⟨m, h, inferInstance, opensRange_vertexChart k (Maximal.prop hσ) h⟩

end MinimalModel.Toric.Fan
