/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.IntegralAmple
import MinimalModel.Toric.ProjGlue

/-!
# The toric variety of a projective fan is `Proj k[S_D]`

Step B4b of milestone S6. Let `Σ` be a complete fan and `D` a strictly convex integral torus-invariant divisor. Step B4a gives a morphism `X_Σ ⟶ Proj k[S_D]` over `k`. On the chart `U_σ` of a cone with a vertex `m_σ`, it is the vertex chart onto `D₊(s_σ)`, where `s_σ = (m_σ, 1)`. This file shows that the morphism is an isomorphism (Cox, Little and Schenck, Theorem 7.1.13).

* **The sets `D₊(s_σ)` cover `Proj k[S_D]`** (`MinimalModel.Toric.Fan.exists_mem_basicOpen_vertexElem`). Let `x = (m, d)` be an element of `S_D` with `d > 0`. Let `w` be the sum of the generators `u_ρ` of the rays with `⟨m, u_ρ⟩ + d a_ρ = 0`. The vector `w` lies in a cone of the complete fan, so it lies in a maximal cone `σ`. Let `m_σ` be the vertex of `D` at `σ`. Then `m - d m_σ` is nonnegative on `σ`, so `⟨m - d m_σ, w⟩ ≥ 0`. Each term of this sum is `-d (⟨m_σ, u_ρ⟩ + a_ρ) ≤ 0`, so each term is zero, and each such ray lies in `σ`. Thus `N x - s_σ` lies in `S_D` for a large `N`, and `D₊(x) ⊆ D₊(s_σ)` (`MinimalModel.Toric.Fan.IsStrictlyConvex.exists_nsmul_eq_vertexElem_add`). The sets `D₊(x)` cover `Proj k[S_D]`, because the monomials of positive degree generate the irrelevant ideal.
* **The morphism is injective** (`MinimalModel.Toric.Fan.injective_toricVarietyToProj`). Let `σ` and `σ'` be two cones with vertices `m_σ` and `m_σ'`. The vertex chart of `σ` pulls `D₊(s_σ')` back to the open set of `U_σ` where `χ^(m_σ' - m_σ)` does not vanish. This open set lies in the chart `U_{σ ∩ σ'}` (`MinimalModel.Toric.Fan.basicOpen_subset_range_affineToricMap`). So two points with the same image come from one point of `U_{σ ∩ σ'}`.
* So the morphism is an open immersion and surjective, and thus an isomorphism (`MinimalModel.Toric.Fan.isIso_toricVarietyToProj`). With step B3a, `X_Σ` is proper over `k` (`MinimalModel.Toric.Fan.isProper_toricVarietyHom_of_isStrictlyConvex`). With step B2, this holds for each projective fan (`MinimalModel.Toric.Fan.IsProjectiveFan.isProper_toricVarietyHom`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AddMonoidAlgebra HomogeneousLocalization

noncomputable section

namespace MinimalModel.Toric.Fan

variable {n : ℕ} {F : Fan n} {D : F.TDivisor ℤ}

/-! ## The vertices dominate the section monoid -/

/-- **Each element of positive degree of `S_D` dominates a vertex.** Let `Σ` be a complete fan, `D` a strictly convex integral divisor and `x = (m, d)` an element of `S_D` with `d > 0`. Then there is a cone `σ` with a vertex `m_σ` and an integer `N > 0` such that `N x - s_σ` lies in `S_D`, where `s_σ = (m_σ, 1)`. The rays with `⟨m, u_ρ⟩ + d a_ρ = 0` all lie in `σ`, by the argument of the module docstring. -/
theorem IsStrictlyConvex.exists_nsmul_eq_vertexElem_add (hF : F.IsComplete)
    (hD : F.IsStrictlyConvex D) (x : F.sectionMonoid D) (hx : 0 < (x : (Fin n → ℤ) × ℤ).2) :
    ∃ (σ : F.Cone) (m : Fin n → ℤ) (h : F.IsVertex D σ.1 m) (N : ℕ) (y : F.sectionMonoid D),
      0 < N ∧ N • x = vertexElem h + y := by
  classical
  obtain ⟨⟨a, d⟩, hxm⟩ := x
  have hd : 0 < d := hx
  have hpos : ∀ ρ : F.Ray, 0 ≤ a ⬝ᵥ F.generator ρ + D ρ * d := (F.mem_sectionMonoid.mp hxm).2
  -- The rays where `x` is tight, and the sum `w` of their generators.
  let Z : Finset F.Ray := Finset.univ.filter fun ρ => a ⬝ᵥ F.generator ρ + D ρ * d = 0
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℤ, w = ∑ ρ ∈ Z, F.generator ρ := ⟨_, rfl⟩
  have hsupp : F.support = Set.univ := hF
  obtain ⟨τ, hτ, hwτ⟩ := F.mem_support.mp (show toNR w ∈ F.support by rw [hsupp]; trivial)
  obtain ⟨σ, hle, hmax⟩ := F.finite.exists_le_maximal hτ
  obtain ⟨m, hm⟩ := hD.exists_isVertex hmax
  have hσ : σ ∈ F.cones := hmax.prop
  -- The tight rays lie in `σ`.
  have hℓ : a - d • m ∈ dualMonoid σ := sub_smul_mem_dualMonoid hσ hm.1 ⟨(a, d), hxm⟩
  have hterm : ∀ ρ ∈ Z,
      (a - d • m) ⬝ᵥ F.generator ρ = -(d * (m ⬝ᵥ F.generator ρ + D ρ)) := by
    intro ρ hρ
    have h0 := (Finset.mem_filter.mp hρ).2
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    linear_combination h0
  have hnonneg : 0 ≤ (a - d • m) ⬝ᵥ w := by
    have h := mem_dualMonoid.mp hℓ (toNR w) (hle hwτ)
    rwa [toNR_dotProduct_toNR, Int.cast_nonneg_iff] at h
  rw [hw, dotProduct_sum, Finset.sum_congr rfl hterm] at hnonneg
  have hle0 : ∀ ρ ∈ Z, -(d * (m ⬝ᵥ F.generator ρ + D ρ)) ≤ 0 := fun ρ _ =>
    neg_nonpos.mpr (mul_nonneg hd.le (by linarith [hm.le ρ]))
  have hsum0 := le_antisymm (Finset.sum_nonpos hle0) hnonneg
  have hZ : ∀ ρ ∈ Z, ρ.1 ≤ σ := by
    intro ρ hρ
    have h0 := (Finset.sum_eq_zero_iff_of_nonpos hle0).mp hsum0 ρ hρ
    by_contra hns
    have h1 : 0 < d * (m ⬝ᵥ F.generator ρ + D ρ) := mul_pos hd (by linarith [hm.2 ρ hns])
    linarith
  -- The multiple `N`.
  let e : ℤ := ∑ ρ : F.Ray, |m ⬝ᵥ F.generator ρ + D ρ|
  have he0 : 0 ≤ e := Finset.sum_nonneg fun ρ _ => abs_nonneg _
  have hle_e : ∀ ρ : F.Ray, m ⬝ᵥ F.generator ρ + D ρ ≤ e := fun ρ =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun ρ : F.Ray => |m ⬝ᵥ F.generator ρ + D ρ|)
      (fun ρ _ => abs_nonneg _) (Finset.mem_univ ρ))
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = e + 1 := ⟨e.toNat + 1, by omega⟩
  have hymem : (N • a - m, (N : ℤ) * d - 1) ∈ F.sectionMonoid D := by
    refine F.mem_sectionMonoid.mpr ⟨?_, fun ρ => ?_⟩
    · show 0 ≤ (N : ℤ) * d - 1
      have h1 : (1 : ℤ) ≤ N := by omega
      nlinarith
    · show 0 ≤ (N • a - m) ⬝ᵥ F.generator ρ + D ρ * ((N : ℤ) * d - 1)
      rw [sub_dotProduct, smul_dotProduct, nsmul_eq_mul]
      have hid : (N : ℤ) * (a ⬝ᵥ F.generator ρ) - m ⬝ᵥ F.generator ρ + D ρ * ((N : ℤ) * d - 1) =
          (N : ℤ) * (a ⬝ᵥ F.generator ρ + D ρ * d) - (m ⬝ᵥ F.generator ρ + D ρ) := by ring
      rw [hid]
      by_cases hρ : ρ ∈ Z
      · rw [(Finset.mem_filter.mp hρ).2, hm.1 ρ (hZ ρ hρ)]
        simp
      · have h0 : 1 ≤ a ⬝ᵥ F.generator ρ + D ρ * d := by
          have hne : a ⬝ᵥ F.generator ρ + D ρ * d ≠ 0 := fun h =>
            hρ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have := hpos ρ
          omega
        have h1 : (N : ℤ) * 1 ≤ (N : ℤ) * (a ⬝ᵥ F.generator ρ + D ρ * d) :=
          mul_le_mul_of_nonneg_left h0 (by omega)
        linarith [hle_e ρ]
  refine ⟨⟨σ, hσ⟩, m, hm, N, ⟨_, hymem⟩, by omega, Subtype.ext ?_⟩
  show N • ((a, d) : (Fin n → ℤ) × ℤ) = (m, 1) + (N • a - m, (N : ℤ) * d - 1)
  rw [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, nsmul_eq_mul (n := N) (a := d)]
  exact ⟨by abel, by ring⟩

variable (k : Type u) [Field k]

/-- The monomials of positive degree generate the irrelevant ideal of the section ring `k[S_D]`. -/
theorem irrelevant_le_span_single :
    (HomogeneousIdeal.irrelevant (F.sectionGrading k D)).toIdeal ≤
      Ideal.span (Set.range fun x : {x : F.sectionMonoid D // 0 < F.sectionDeg D x} =>
        single (x : F.sectionMonoid D) (1 : k)) := by
  rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
  intro a ha
  obtain ⟨i, hi, ha⟩ := Set.mem_iUnion₂.mp ha
  rw [SetLike.mem_coe] at ha
  rw [SetLike.mem_coe, ← sum_coeff_single a, Finsupp.sum]
  refine sum_mem fun x hx => ?_
  have hdeg : F.sectionDeg D x = i := (mem_gradeBy_iff _ _ _ a).mp ha (Finset.mem_coe.mpr hx)
  have e : single x (a.coeff x) = single 0 (a.coeff x) * single x (1 : k) := by
    rw [single_mul_single, zero_add, mul_one]
  rw [e]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨x, by rw [hdeg]; exact hi⟩, rfl⟩)

/-- **The sets `D₊(s_σ)` cover `Proj k[S_D]`.** Let `Σ` be a complete fan and `D` a strictly convex integral divisor. Then each point of `Proj k[S_D]` lies in the open set `D₊(s_σ)` of a cone `σ` with a vertex `m_σ`, where `s_σ = (m_σ, 1)` (Cox, Little and Schenck, proof of Theorem 7.1.13). -/
theorem exists_mem_basicOpen_vertexElem (hF : F.IsComplete) (hD : F.IsStrictlyConvex D)
    (y : F.sectionProj k D) :
    ∃ (σ : F.Cone) (m : Fin n → ℤ) (h : F.IsVertex D σ.1 m),
      y ∈ Proj.basicOpen (F.sectionGrading k D) (single (vertexElem h) (1 : k)) := by
  obtain ⟨⟨x, hx⟩, hy⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((Proj.iSup_basicOpen_eq_top (F.sectionGrading k D) _ (irrelevant_le_span_single k)).ge
      (Set.mem_univ y))
  rw [sectionDeg_apply] at hx
  obtain ⟨σ, m, h, N, z, hN, hxz⟩ := hD.exists_nsmul_eq_vertexElem_add hF x (by omega)
  have hy' : y ∈ Proj.basicOpen (F.sectionGrading k D) (single x (1 : k) ^ N) := by
    rw [Proj.basicOpen_pow _ _ _ hN]
    exact hy
  refine ⟨σ, m, h, Proj.basicOpen_mono _ _ _ ⟨single z (1 : k), ?_⟩ hy'⟩
  rw [single_pow, one_pow, hxz, single_mul_single, mul_one]

/-! ## The vertex charts on the overlaps -/

variable {σ σ' : PointedCone ℝ (NR n)} {m m' : Fin n → ℤ}

/-- **The vertex chart pulls `D₊(s_σ')` back to a basic open set.** Let `m_σ` and `m_σ'` be vertices of `D` at two cones `σ` and `σ'`. The vertex chart `U_σ ⟶ Proj k[S_D]` pulls the open set `D₊(s_σ')` back to the open set of `U_σ` where `χ^(m_σ' - m_σ)` does not vanish. -/
theorem vertexChart_preimage_basicOpen (hσ : σ ∈ F.cones) (h : F.IsVertex D σ m)
    (hσ' : σ' ∈ F.cones) (h' : F.IsVertex D σ' m') :
    vertexChart k hσ h ⁻¹ᵁ Proj.basicOpen (F.sectionGrading k D) (single (vertexElem h') (1 : k)) =
      PrimeSpectrum.basicOpen (single (vertexProj hσ h.1 (vertexElem h')) (1 : k)) := by
  have hmem : single (vertexElem h') (1 : k) ^ 1 ∈ F.sectionGrading k D (1 • 1) := by
    simpa using single_vertexElem_mem k hσ' h'
  have e : (Spec.map (vertexAwayEquiv k hσ h).toCommRingCatIso.hom ≫
      Proj.awayι (F.sectionGrading k D) (single (vertexElem h) (1 : k))
        (single_vertexElem_mem k hσ h) one_pos) ⁻¹ᵁ
        Proj.basicOpen (F.sectionGrading k D) (single (vertexElem h') (1 : k)) =
      PrimeSpectrum.basicOpen (single (vertexProj hσ h.1 (vertexElem h')) (1 : k)) := by
    rw [Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen (𝒜 := F.sectionGrading k D)
      (single_vertexElem_mem k hσ h) one_pos (single_vertexElem_mem k hσ' h') one_pos,
      SpecMap_preimage_basicOpen]
    congr 1
    refine ((vertexAwayChart hσ h).awayTo_mk (k := k) 1 _ hmem).trans ?_
    rw [pow_one, AwayMonoidChart.dehomogenize_single]
    rfl
  exact e

/-- **The overlap lies in the chart of the intersection.** Let `m_σ` and `m_σ'` be vertices of `D` at two cones `σ` and `σ'` of the fan. The open set of `U_σ` where `χ^(m_σ' - m_σ)` does not vanish lies in the chart `U_{σ ∩ σ'}`. Let `m₀ ∈ S_σ` cut out the face `σ ∩ σ'` of `σ`. Then `N (m_σ' - m_σ) - m₀` lies in `S_σ` for a large `N`: on a ray of `σ ∩ σ'` both terms vanish, and on another ray of `σ` the first term is at least `N`. -/
theorem basicOpen_subset_range_affineToricMap (hσ : σ ∈ F.cones) (h : F.IsVertex D σ m)
    (hσ' : σ' ∈ F.cones) (h' : F.IsVertex D σ' m') :
    (PrimeSpectrum.basicOpen (single (vertexProj hσ h.1 (vertexElem h')) (1 : k)) :
        Set (PrimeSpectrum (AddMonoidAlgebra k (dualMonoid σ)))) ⊆
      Set.range (affineToricMap k (inf_le_left : σ ⊓ σ' ≤ σ)) := by
  obtain ⟨m₀, hm₀, hτ, -⟩ :=
    exists_dualMonoid_eq_sup_of_isFaceOf (F.rational σ hσ) (F.inter_face σ hσ σ' hσ')
  set w := vertexProj hσ h.1 (vertexElem h') with hw
  have hwc : (w : Fin n → ℤ) = m' - m := by
    simp only [hw, vertexProj_coe, vertexElem_coe, one_smul]
  have hd0 : 0 ≤ F.vertexLiftDeg m₀ := Finset.sum_nonneg fun ρ _ => abs_nonneg _
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = F.vertexLiftDeg m₀ + 1 :=
    ⟨(F.vertexLiftDeg m₀).toNat + 1, by omega⟩
  have hy : N • (w : Fin n → ℤ) - m₀ ∈ dualMonoid σ := by
    refine (F.mem_dualMonoid_iff_generator hσ _).mpr fun ρ hρ => ?_
    rw [sub_dotProduct, smul_dotProduct, nsmul_eq_mul, hwc, sub_dotProduct, h.1 ρ hρ]
    have habs : |m₀ ⬝ᵥ F.generator ρ| ≤ F.vertexLiftDeg m₀ :=
      Finset.single_le_sum (f := fun ρ : F.Ray => |m₀ ⬝ᵥ F.generator ρ|)
        (fun ρ _ => abs_nonneg _) (Finset.mem_univ ρ)
    have hle' := le_abs_self (m₀ ⬝ᵥ F.generator ρ)
    by_cases hρ' : ρ.1 ≤ σ'
    · have h0 : m₀ ⬝ᵥ F.generator ρ = 0 := by
        have hu := ((hτ (toNR (F.generator ρ))).mp (Submodule.mem_inf.mpr
          ⟨hρ (F.toNR_generator_mem ρ), hρ' (F.toNR_generator_mem ρ)⟩)).2
        rw [pairing_toNR] at hu
        exact_mod_cast hu
      rw [h'.1 ρ hρ', h0]
      simp
    · have h1 := h'.2 ρ hρ'
      have h2 : (N : ℤ) * 1 ≤ (N : ℤ) * (m' ⬝ᵥ F.generator ρ - -D ρ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by omega)
      linarith
  have e : single w (1 : k) ^ N = single ⟨m₀, hm₀⟩ (1 : k) * single ⟨_, hy⟩ (1 : k) := by
    rw [single_pow, one_pow, single_mul_single, mul_one]
    congr 1
    apply Subtype.ext
    show N • (w : Fin n → ℤ) = m₀ + (N • (w : Fin n → ℤ) - m₀)
    abel
  intro p hp
  have hp' : p ∈ PrimeSpectrum.basicOpen (single w (1 : k) ^ N) := by
    rw [PrimeSpectrum.basicOpen_pow _ _ (by omega)]
    exact hp
  rw [e] at hp'
  have key : (p : ↥(affineToric k σ)) ∈
      Set.range (affineToricMap k (inf_le_left : σ ⊓ σ' ≤ σ)) := by
    rw [opensRange_affineToricMap k (F.rational σ hσ) hm₀ hτ inf_le_left]
    exact PrimeSpectrum.basicOpen_mul_le_left _ _ hp'
  exact key

/-! ## The morphism `X_Σ ⟶ Proj k[S_D]` is an isomorphism -/

/-- Each point of `X_Σ` lies in the chart `U_σ` of a cone `σ` with a vertex of `D`, for a strictly convex divisor `D`. -/
theorem exists_toricChart_eq_vertex (hD : F.IsStrictlyConvex D) (a : F.toricVariety k) :
    ∃ (σ : F.Cone) (m : Fin n → ℤ) (_ : F.IsVertex D σ.1 m) (y : affineToric k σ.1),
      F.toricChart k σ y = a := by
  obtain ⟨τ, y, rfl⟩ := F.exists_toricChart_eq k a
  let v := hD.vertexAbove τ
  refine ⟨⟨v.cone, v.mem⟩, v.vertex, v.isVertex, affineToricMap k v.le y, ?_⟩
  have e := Scheme.Hom.comp_apply (affineToricMap k v.le) (F.toricChart k ⟨v.cone, v.mem⟩) y
  rw [F.affineToricMap_toricChart k (τ := τ) (σ := ⟨v.cone, v.mem⟩) v.le] at e
  exact e.symm

/-- On the chart of a face `τ ≤ σ`, the vertex chart of `σ` is the morphism `X_Σ ⟶ Proj k[S_D]`. -/
theorem affineToricMap_vertexChart (hD : F.IsStrictlyConvex D) {τ σ : F.Cone} (hle : τ.1 ≤ σ.1)
    (h : F.IsVertex D σ.1 m) :
    affineToricMap k hle ≫ vertexChart k σ.2 h = F.toricChart k τ ≫ toricVarietyToProj k hD := by
  rw [← toricChart_toricVarietyToProj_vertex k hD σ h, ← F.affineToricMap_toricChart k hle,
    Category.assoc]

/-- **The morphism `X_Σ ⟶ Proj k[S_D]` is injective**, for a strictly convex integral divisor `D`. Two points with the same image lie in the charts of two cones `σ` and `σ'` with vertices. The first point lies in the preimage of `D₊(s_σ')`, so in the chart `U_{σ ∩ σ'}`. The vertex chart of `σ'` is injective, so the two points agree. -/
theorem injective_toricVarietyToProj (hD : F.IsStrictlyConvex D) :
    Function.Injective (toricVarietyToProj k hD) := by
  intro a b hab
  obtain ⟨σ, m, h, y, rfl⟩ := exists_toricChart_eq_vertex k hD a
  obtain ⟨σ', m', h', y', rfl⟩ := exists_toricChart_eq_vertex k hD b
  have e₁ := Scheme.Hom.comp_apply (F.toricChart k σ) (toricVarietyToProj k hD) y
  have e₂ := Scheme.Hom.comp_apply (F.toricChart k σ') (toricVarietyToProj k hD) y'
  rw [toricChart_toricVarietyToProj_vertex k hD σ h] at e₁
  rw [toricChart_toricVarietyToProj_vertex k hD σ' h'] at e₂
  have hab' : vertexChart k σ.2 h y = vertexChart k σ'.2 h' y' := e₁.trans (hab.trans e₂.symm)
  have hy : y ∈ vertexChart k σ.2 h ⁻¹ᵁ
      Proj.basicOpen (F.sectionGrading k D) (single (vertexElem h') (1 : k)) := by
    show vertexChart k σ.2 h y ∈ Proj.basicOpen (F.sectionGrading k D) (single (vertexElem h') 1)
    rw [hab', ← opensRange_vertexChart k σ'.2 h']
    exact Scheme.Hom.mem_opensRange.mpr ⟨y', rfl⟩
  rw [vertexChart_preimage_basicOpen k σ.2 h σ'.2 h'] at hy
  obtain ⟨z, rfl⟩ := basicOpen_subset_range_affineToricMap k σ.2 h σ'.2 h' hy
  refine (F.toricChart_eq_toricChart_iff k).mpr
    ⟨Cone.inf σ σ', inf_le_left, inf_le_right, z, rfl, ?_⟩
  apply (vertexChart k σ'.2 h').isOpenEmbedding.injective
  have d₁ := Scheme.Hom.comp_apply
    (affineToricMap k (inf_le_left : (Cone.inf σ σ').1 ≤ σ.1)) (vertexChart k σ.2 h) z
  have d₂ := Scheme.Hom.comp_apply
    (affineToricMap k (inf_le_right : (Cone.inf σ σ').1 ≤ σ'.1)) (vertexChart k σ'.2 h') z
  rw [affineToricMap_vertexChart k hD (τ := Cone.inf σ σ') (σ := σ) inf_le_left h] at d₁
  rw [affineToricMap_vertexChart k hD (τ := Cone.inf σ σ') (σ := σ') inf_le_right h'] at d₂
  exact d₂.symm.trans (d₁.trans hab')

/-- **The morphism `X_Σ ⟶ Proj k[S_D]` is surjective**, for a complete fan and a strictly convex integral divisor `D`. The sets `D₊(s_σ)` cover `Proj k[S_D]`, and each is the image of a chart. -/
theorem surjective_toricVarietyToProj (hF : F.IsComplete) (hD : F.IsStrictlyConvex D) :
    Function.Surjective (toricVarietyToProj k hD) := by
  intro y
  obtain ⟨σ, m, h, hy⟩ := exists_mem_basicOpen_vertexElem k hF hD y
  rw [← opensRange_vertexChart k σ.2 h] at hy
  obtain ⟨z, rfl⟩ := Scheme.Hom.mem_opensRange.mp hy
  refine ⟨F.toricChart k σ z, ?_⟩
  have e := Scheme.Hom.comp_apply (F.toricChart k σ) (toricVarietyToProj k hD) z
  rw [toricChart_toricVarietyToProj_vertex k hD σ h] at e
  exact e.symm

set_option backward.isDefEq.respectTransparency.types false in
/-- The morphism `X_Σ ⟶ Proj k[S_D]` is an open immersion, for a strictly convex integral divisor `D`. It is injective, and it is an open immersion on each chart. -/
theorem isOpenImmersion_toricVarietyToProj (hD : F.IsStrictlyConvex D) :
    IsOpenImmersion (toricVarietyToProj k hD) :=
  IsOpenImmersion.of_openCover_source _ (Scheme.IsLocallyDirected.openCover (F.chartFunctor k))
    (injective_toricVarietyToProj k hD) fun τ => by
      change IsOpenImmersion (F.toricChart k τ ≫ toricVarietyToProj k hD)
      exact isOpenImmersion_toricChart_toricVarietyToProj k hD τ

/-- **`X_Σ ≅ Proj k[S_D]`.** Let `Σ` be a complete fan and `D` a strictly convex integral torus-invariant divisor. Then the morphism `X_Σ ⟶ Proj k[S_D]` glued from the vertex charts is an isomorphism (Cox, Little and Schenck, Theorem 7.1.13). -/
theorem isIso_toricVarietyToProj (hF : F.IsComplete) (hD : F.IsStrictlyConvex D) :
    IsIso (toricVarietyToProj k hD) := by
  have := isOpenImmersion_toricVarietyToProj k hD
  refine isIso_of_isOpenImmersion_of_opensRange_eq_top _ (eq_top_iff.mpr fun y _ => ?_)
  exact Scheme.Hom.mem_opensRange.mpr (surjective_toricVarietyToProj k hF hD y)

/-- The isomorphism `X_Σ ≅ Proj k[S_D]`, for a complete fan and a strictly convex integral divisor `D`. -/
def toricVarietyIsoProj (hF : F.IsComplete) (hD : F.IsStrictlyConvex D) :
    F.toricVariety k ≅ F.sectionProj k D :=
  have := isIso_toricVarietyToProj k hF hD
  asIso (toricVarietyToProj k hD)

/-- **A toric variety with a strictly convex divisor is proper.** Let `Σ` be a complete fan with a strictly convex integral torus-invariant divisor `D`. Then `X_Σ → Spec k` is proper. It is `X_Σ ≅ Proj k[S_D] → Spec k`, and `Proj k[S_D]` is proper over `k` by step B3a. -/
theorem isProper_toricVarietyHom_of_isStrictlyConvex (hF : F.IsComplete)
    (hD : F.IsStrictlyConvex D) : IsProper (F.toricVarietyHom k) := by
  rw [← toricVarietyToProj_sectionProjStr k hF hD]
  have := isIso_toricVarietyToProj k hF hD
  exact (MorphismProperty.cancel_left_of_respectsIso @IsProper _ _).mpr
    (F.isProper_sectionProjStr k hF D)

/-- **The toric variety of a projective fan is `Proj k[S_D]`.** Let `Σ` be a projective fan. Then there is a strictly convex integral torus-invariant divisor `D`, and the morphism `X_Σ ⟶ Proj k[S_D]` over `k` glued from the vertex charts is an isomorphism (Cox, Little and Schenck, Theorem 7.1.13). -/
theorem IsProjectiveFan.exists_isIso_toricVarietyToProj (h : F.IsProjectiveFan) :
    ∃ (D : F.TDivisor ℤ) (hD : F.IsStrictlyConvex D), IsIso (toricVarietyToProj k hD) ∧
      toricVarietyToProj k hD ≫ F.sectionProjStr k h.1 D = F.toricVarietyHom k := by
  obtain ⟨D, hD⟩ := h.exists_isStrictlyConvex
  exact ⟨D, hD, isIso_toricVarietyToProj k h.1 hD, toricVarietyToProj_sectionProjStr k h.1 hD⟩

/-- **The toric variety of a projective fan is proper over `k`** (Cox, Little and Schenck, Theorem 7.1.13 and Theorem 3.4.6). This is the converse of step B1 for a projective fan. -/
theorem IsProjectiveFan.isProper_toricVarietyHom (h : F.IsProjectiveFan) :
    IsProper (F.toricVarietyHom k) := by
  obtain ⟨D, hD⟩ := h.exists_isStrictlyConvex
  exact isProper_toricVarietyHom_of_isStrictlyConvex k h.1 hD

end MinimalModel.Toric.Fan
