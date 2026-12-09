/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.ConicFree
import MinimalModel.Surface.SurfaceMMP

/-!
# The contraction of a conic bundle

Let `X` be a smooth projective surface over an algebraically closed field `k`, with no `(-1)`-curve, on which `K` is not nef. In the conic bundle case of the nef threshold, step E4, part 2 (`MinimalModel.Surface.exists_isFree_of_conicBundle`) gives a free divisor `M` with `M² = 0`, `h⁰(M) ≥ 2`, and `K · C < 0` for each curve `C` with `M · C = 0`. This file contracts `M`.

* The named hypothesis H4 gives a contraction `f : X → Y` of `M`. It contracts a curve `C` exactly when `M · C = 0` (`MinimalModel.Surface.isContracted_iff_dot_eq_zero`).
* The base `Y` has dimension less than two. Suppose `dim Y ≥ 2`. Take a member `E` of `|M|`. Each component `P` of `E` has `M · P = 0`, since `M` is nef and `M · E = M² = 0`. So `f` maps `P` to a closed point. Let `W` be the complement in `Y` of these finitely many closed points. Each prime divisor of `Y` lies in `W`, since a closed point of `Y` has coheight `dim Y ≥ 2`. Let `φ` be a section of `M`, and `φ'` the section with divisor `E - M`. Then `φ / φ'` is regular on `f⁻¹(W)`, so it is a function on `W`, by the Hartogs property of `X` and since `f` is an isomorphism on sections. By the Hartogs property of `Y`, it is a function on all of `Y`, and so a constant. So `h⁰(M) ≤ 1`, a contradiction (`MinimalModel.Surface.mem_span_singleton_of_isClosed_image`). This needs no local intersection multiplicity.
* The contraction is extremal, by step E4, part 1.
* So `X` is a Mori fibre space once `-K` is ample over `Y` (`MinimalModel.PairModel.isMoriFibreSpace_of_isFree`). This is the relative Kleiman criterion for an extremal contraction on which `K` is negative. It is not one of the named hypotheses, and the theorems take it as the explicit hypothesis `hRA`.

The main theorems are `MinimalModel.PairModel.isMoriFibreSpace_of_conicBundle` for the conic bundle case of the nef threshold, and `MinimalModel.Surface.minimalModel_of_relativeKleiman`, which proves S12 from H1 to H6, Castelnuovo's theorem, the hypothesis `hRA`, and the choice of an ample divisor `H` outside the third case of the nef threshold.

This is step E4, part 3, of milestone S5.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

namespace MinimalModel

variable {k : Type u} [Field k]

namespace Surface

/-! ## The curves that the contraction of a free divisor contracts -/

/-- Let `f` contract exactly the curves `C` with intersection number `M · C = 0`, for a Cartier divisor `M` on a smooth projective surface. Then `f` contracts `C` exactly when `M · C = 0` in the intersection data. From the named hypothesis H6. -/
theorem isContracted_iff_dot_eq_zero [IsAlgClosed k] (h6 : IntersectionNumberBasics k)
    {X : NormalVariety k} (hX : IsProjective X) (hS : X.IsSmooth) (hd : X.dim = 2)
    (I : IntersectionData X) {M : Divisor ℤ X} (hM : IsCartier M) {Z : Scheme.{u}}
    {f : X.toScheme ⟶ Z} (hiff : ∀ C : Curve X, IsContracted f C ↔ IsIntersectionNumber M C 0)
    (C : Curve X) : IsContracted f C ↔ I.dot M.toReal C = 0 := by
  rw [hiff]
  constructor
  · intro h
    rw [IntersectionData.dot_eq_of_isIntersectionNumber h6 hX hS hd I hM h, Int.cast_zero]
  · intro h
    obtain ⟨d, hd', hdot⟩ := I.dot_cartier M hM C
    rw [h] at hdot
    have hd0 : d = 0 := by exact_mod_cast hdot.symm
    rwa [hd0] at hd'

/-! ## The dimension of the base -/

/-- Let `f : X → Y` be a morphism of normal varieties that is an isomorphism on sections, with `X` proper and `dim Y ≥ 2`. Let `φ'` be a nonzero rational function such that `f` maps each component of `D + div φ'` to a closed point. Then each section of `D` is a multiple of `φ'`. Let `W` be the complement of the images of the components. Each prime divisor of `Y` lies in `W`. For a section `φ`, the function `φ / φ'` is regular on `f⁻¹(W)`, so it comes from a function on `W`. By the Hartogs property of `Y`, that function extends to all of `Y`. So `φ / φ'` is a global function on `X`, and so a constant. -/
theorem mem_span_singleton_of_isClosed_image [IsAlgClosed k] {X Y : NormalVariety k}
    (hX : IsProper X.str) (f : X.toScheme ⟶ Y.toScheme) (hf : ∀ U, IsIso (f.app U))
    (hY : 2 ≤ Y.dim) {D : Divisor ℤ X} {φ' : FF X} (h0 : φ' ≠ 0)
    (hcl : ∀ P ∈ (D + divisorOf φ').support, IsClosed ({f.base P.1} : Set Y.toScheme))
    {φ : FF X} (hφ : φ ∈ sections D) : φ ∈ Submodule.span k {φ'} := by
  classical
  by_cases hφ0 : φ = 0
  · rw [hφ0]
    exact Submodule.zero_mem _
  have hφD := (mem_sections_iff.mp hφ).resolve_left hφ0
  set E := D + divisorOf φ' with hE
  set S : Set Y.toScheme := ⋃ P ∈ E.support, {f.base P.1} with hS
  have hSc : IsClosed S := isClosed_biUnion_finset fun P hP => hcl P hP
  have hclosed : ∀ y ∈ S, IsClosed ({y} : Set Y.toScheme) := by
    intro y hy
    obtain ⟨P, hP, hy⟩ := Set.mem_iUnion₂.mp hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact hcl P hP
  let W : Y.toScheme.Opens := ⟨Sᶜ, hSc.isOpen_compl⟩
  -- Each prime divisor of `Y` lies in `W`.
  have hW : ∀ Q : PrimeDivisor Y, Q.1 ∈ W := by
    intro Q hQ
    have h := Y.isClosed_singleton_iff_coheight_eq_dim.mp (hclosed Q.1 hQ)
    rw [Q.2] at h
    have : Y.dim = 1 := by exact_mod_cast h.symm
    omega
  -- The generic point of `Y` lies in `W`.
  have hWne : Nonempty W := by
    refine ⟨⟨genericPoint Y.toScheme, fun hη => ?_⟩⟩
    have h := Y.isClosed_singleton_iff_coheight_eq_dim.mp (hclosed _ hη)
    have hmax : IsMax (genericPoint Y.toScheme) := fun b _ =>
      Scheme.le_iff_specializes.mpr ((genericPoint_spec Y.toScheme).specializes (Set.mem_univ b))
    rw [hmax.coheight_eq_zero] at h
    have : Y.dim = 0 := by exact_mod_cast h.symm
    omega
  have hbij : ∀ U, Function.Bijective (f.app U) := fun U =>
    (ConcreteCategory.isIso_iff_bijective _).mp (hf U)
  -- The preimage of `W` is not empty, since `Γ(Y, W)` is not zero.
  have hpre : Nonempty (f ⁻¹ᵁ W) := by
    by_contra hne
    have hU : ¬ (f ⁻¹ᵁ W : Set X.toScheme).Nonempty := fun h => hne h.to_subtype
    have hbot : f ⁻¹ᵁ W = ⊥ := SetLike.coe_injective (Set.not_nonempty_iff_eq_empty.mp hU)
    have : Subsingleton Γ(X.toScheme, f ⁻¹ᵁ W) :=
      CommRingCat.subsingleton_of_isTerminal (X.toScheme.sheaf.isTerminalOfEqEmpty hbot)
    have : Subsingleton Γ(Y.toScheme, W) := (hbij W).1.subsingleton
    exact false_of_nontrivial_of_subsingleton Γ(Y.toScheme, W)
  -- The function `φ / φ'` is regular on `f⁻¹(W)`.
  have hord : ∀ Q : PrimeDivisor X, Q.1 ∈ f ⁻¹ᵁ W → 0 ≤ ordAt (φ * φ'⁻¹) Q := by
    intro Q hQ
    have hQE : E Q = 0 := by
      by_contra hne
      exact hQ (Set.mem_iUnion₂.mpr ⟨Q, Finsupp.mem_support_iff.mpr hne, Set.mem_singleton _⟩)
    rw [hE, Finsupp.add_apply, divisorOf_apply] at hQE
    rw [ordAt_mul_of_ne_zero hφ0 (inv_ne_zero h0), ordAt_inv h0]
    have := hφD Q
    omega
  obtain ⟨s, hs⟩ := exists_germToFunctionField_eq_of_ordAt_nonneg (X := X) (f ⁻¹ᵁ W) hord
  obtain ⟨a, ha⟩ := (hbij W).2 s
  -- The function on `W` extends to `Y`.
  have : Nonempty (⊤ : Y.toScheme.Opens) := ⟨⟨genericPoint Y.toScheme, trivial⟩⟩
  obtain ⟨t, ht⟩ := exists_germToFunctionField_eq_of_ordAt_nonneg (X := Y) ⊤
    (f := Y.toScheme.germToFunctionField W a) fun Q _ =>
      ordAt_germToFunctionField_nonneg W a Q (hW Q)
  have hta : Y.toScheme.presheaf.map (homOfLE le_top : W ⟶ ⊤).op t = a := by
    apply Scheme.germToFunctionField_injective Y.toScheme W
    rw [← ht]
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  -- So `φ / φ'` is a global function on `X`.
  have : Nonempty (⊤ : X.toScheme.Opens) := ⟨⟨genericPoint X.toScheme, trivial⟩⟩
  have hglob : X.toScheme.germToFunctionField ⊤ (f.appTop t) = φ * φ'⁻¹ := by
    rw [← hs, ← ha, ← hta]
    have hnat := ConcreteCategory.congr_hom (f.naturality (homOfLE le_top : W ⟶ ⊤).op) t
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
    rw [hnat]
    exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm
  have hmem : φ * φ'⁻¹ ∈ sections (0 : Divisor ℤ X) := mem_sections_zero_iff.mpr ⟨_, hglob⟩
  rw [sections_zero_eq_span_one hX, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  rw [Submodule.mem_span_singleton]
  refine ⟨c, ?_⟩
  rw [Algebra.smul_def, mul_one] at hc
  rw [Algebra.smul_def, hc, mul_assoc, inv_mul_cancel₀ h0, mul_one]

end Surface

open Surface

/-! ## The Mori fibre space -/

/-- The base of the contraction of a free divisor with `h⁰ ≥ 2` and self-intersection zero is a curve or a point. Let `X` be a smooth projective surface, `M` a nef divisor with `M² = 0` and `h⁰(M) ≥ 2`, and `f : X → Y` a contraction that contracts a curve `C` exactly when `M · C = 0`. Then `dim Y < dim X`. Suppose `dim Y ≥ 2`. The components of a member of `|M|` meet `M` trivially, so `f` maps them to closed points. Then each section of `M` is a multiple of one section (`MinimalModel.Surface.mem_span_singleton_of_isClosed_image`), so `h⁰(M) ≤ 1`. From the named hypotheses H1, H3 and H6. -/
theorem PairModel.dim_lt_of_isFree [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h3 : SurfaceIntersectionForm k) (h6 : IntersectionNumberBasics k) (A : PairModel k)
    (hA : A.IsSmoothSurface) {M : Divisor ℤ A.X} (hMM : inter A.I M.toReal M.toReal = 0)
    (hnef : IsNef A.I M.toReal) (hM2 : 2 ≤ h0 M) {Y : NormalVariety k}
    (f : A.X.toScheme ⟶ Y.toScheme) (hcon : IsContraction f)
    (hc : ∀ C : Curve A.X, IsContracted f C ↔ A.I.dot M.toReal C = 0) : Y.dim < A.X.dim := by
  have hS := hA.1
  have hd := hA.2.1
  have hX := A.projective
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hS
  have hsingle : ∀ P : PrimeDivisor A.X, IsCartier (Finsupp.single P (1 : ℤ)) := fun P => hcart _
  have hsymm := (h3 A hA).1
  rw [hd]
  by_contra hY
  push Not at hY
  -- A member `E = M + div φ'` of `|M|`.
  have : FiniteDimensional k (sections M) :=
    Module.finite_of_finrank_pos (by unfold h0 at hM2; omega)
  obtain ⟨φ', hφ'0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp
    (show 0 < Module.finrank k (sections M) by unfold h0 at hM2; omega)
  have h0' : (φ' : FF A.X) ≠ 0 := fun h => hφ'0 (Subtype.ext h)
  have hE0 : 0 ≤ M + divisorOf (φ' : FF A.X) := Surface.nonneg_add_divisorOf φ'.2 h0'
  have hEM : inter A.I M.toReal (M + divisorOf (φ' : FF A.X)).toReal = 0 := by
    rw [Surface.inter_eq_of_isPrincipal_sub A.I h6 hX hS hd hsingle hsymm M.toReal
      ⟨φ', Surface.isDivOn_add_divisorOf_sub h0'⟩, hMM]
  -- `f` maps each component of `E` to a closed point.
  have hcl : ∀ P ∈ (M + divisorOf (φ' : FF A.X)).support,
      IsClosed ({f.base P.1} : Set Y.toScheme) := by
    intro P hP
    have hP1 : height P.1 = 1 := (NormalVariety.coheight_eq_one_iff_height_eq_one hd).mp P.2
    have hle := Surface.mul_dot_le_inter A.I hnef hE0 hP1
    rw [hEM] at hle
    have hge := hnef ⟨P.1, hP1⟩
    have hEP : (1 : ℝ) ≤ ((M + divisorOf (φ' : FF A.X)) P : ℤ) := by
      have h := Finsupp.le_def.mp hE0 P
      rw [Finsupp.zero_apply] at h
      have := Finsupp.mem_support_iff.mp hP
      exact_mod_cast (by omega : 1 ≤ (M + divisorOf (φ' : FF A.X)) P)
    exact (hc ⟨P.1, hP1⟩).mpr (le_antisymm (by nlinarith) hge)
  -- So `h⁰(M) ≤ 1`.
  have hle : sections M ≤ Submodule.span k {(φ' : FF A.X)} := fun φ hφ =>
    Surface.mem_span_singleton_of_isClosed_image hX.1 f hcon.2 hY h0' hcl hφ
  have h1' : h0 M ≤ 1 := by
    unfold h0
    calc Module.finrank k (sections M)
        ≤ Module.finrank k (Submodule.span k {(φ' : FF A.X)}) :=
          Submodule.finrank_mono hle
      _ = 1 := finrank_span_singleton h0'
  omega

/-- The contraction of a free divisor of self-intersection zero. Let `X` be a smooth projective surface with an ample divisor `H` and no `(-1)`-curve. Let `M` be a free nef divisor with `M² = 0`, `H · M > 0` and `h⁰(M) ≥ 2`, such that some curve `C₀` has `M · C₀ = 0` and `K · C < 0` for each curve `C` with `M · C = 0`. Then `X` is a Mori fibre space, once `-K` is ample over each extremal contraction of a smooth projective surface on which `K` is negative (the hypothesis `hRA`, the relative Kleiman criterion). The contraction is the one of `M` from H4. Its base has dimension less than two, since `h⁰(M) ≥ 2` (`MinimalModel.PairModel.dim_lt_of_isFree`). From the named hypotheses H1, H2, H3, H4 and H6. -/
theorem PairModel.isMoriFibreSpace_of_isFree [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k) (h4 : FreeContraction k)
    (h6 : IntersectionNumberBasics k)
    (hRA : ∀ (B : PairModel k) (Y : NormalVariety k) (f : B.X.toScheme ⟶ Y.toScheme),
      B.IsSmoothSurface → f ≫ Y.str = B.X.str → IsContraction f →
        IsExtremalContraction B.I f → (∀ C, IsContracted f C → B.I.dot B.P.KΔ C < 0) →
          IsRAmpleOver (-B.P.KΔ) f)
    (A : PairModel k) (hA : A.IsSmoothSurface) (hno : A.HasNoMinusOneCurve)
    {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str) {M : Divisor ℤ A.X} (hfree : IsFree M)
    (hMM : inter A.I M.toReal M.toReal = 0) (hHM : 0 < inter A.I H.toReal M.toReal)
    (hK : ∀ C : Curve A.X, A.I.dot M.toReal C = 0 → A.I.dot A.P.KΔ C < 0)
    (hC₀ : ∃ C₀ : Curve A.X, A.I.dot M.toReal C₀ = 0) (hnef : IsNef A.I M.toReal)
    (hM2 : 2 ≤ h0 M) : IsMoriFibreSpace A := by
  have hS := hA.1
  have hd := hA.2.1
  have hX := A.projective
  obtain ⟨Y, f, hcomp, hcon, -, hiff, -⟩ := h4 A.X hX M hfree
  have hc := Surface.isContracted_iff_dot_eq_zero h6 hX hS hd A.I hfree.1 hiff
  obtain ⟨C₀, hC₀⟩ := hC₀
  have hext := A.isExtremalContraction_of_isotropic h1 h2 h3 h6 hA hno hH hMM hHM hK f
    (fun C h => (hc C).mp h) ((hc C₀).mpr hC₀)
  exact ⟨Y, f, hcomp, hcon, A.dim_lt_of_isFree h1 h3 h6 hA hMM hnef hM2 f hcon hc, hext,
    hRA A Y f hA hcomp hcon hext fun C h => hK C ((hc C).mp h)⟩

/-- The conic bundle case of the nef threshold is a Mori fibre space. Let `X` be a smooth projective surface with an ample divisor `H` and no `(-1)`-curve. Let `L = v H + u K` with `u, v > 0` be nef with `L² = 0`, `H · L > 0` and `K · L < 0`. Then `X` is a Mori fibre space, once the relative Kleiman criterion `hRA` holds. From the named hypotheses H1, H2, H3, H4 and H6. -/
theorem PairModel.isMoriFibreSpace_of_conicBundle [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k) (h4 : FreeContraction k)
    (h6 : IntersectionNumberBasics k)
    (hRA : ∀ (B : PairModel k) (Y : NormalVariety k) (f : B.X.toScheme ⟶ Y.toScheme),
      B.IsSmoothSurface → f ≫ Y.str = B.X.str → IsContraction f →
        IsExtremalContraction B.I f → (∀ C, IsContracted f C → B.I.dot B.P.KΔ C < 0) →
          IsRAmpleOver (-B.P.KΔ) f)
    (A : PairModel k) (hA : A.IsSmoothSurface) (hno : A.HasNoMinusOneCurve)
    {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hLn : IsNef A.I ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal)
    (hLL : inter A.I ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal
      ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal = 0)
    (hHL : 0 < inter A.I H.toReal ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal)
    (hKL : inter A.I A.P.K.K.toReal ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal < 0) :
    IsMoriFibreSpace A := by
  obtain ⟨M, hfree, hMM, hHM, hML, hC₀, hnef, hM2⟩ :=
    Surface.exists_isFree_of_conicBundle h1 h2 h3 h6 A hA hH hLn hLL hHL hKL
  exact A.isMoriFibreSpace_of_isFree h1 h2 h3 h4 h6 hRA hA hno hH hfree hMM hHM
    (fun C hC => Surface.dot_KΔ_neg_of_dot_eq_zero h1 h6 A hA hH hu hv ((hML C).mp hC)) hC₀
    hnef hM2

/-- A smooth projective surface with no `(-1)`-curve, on which `K` is not nef, is a Mori fibre space, for each ample divisor `H` outside the third case of the nef threshold: no `v H + u K` with `u, v > 0` is zero on all curves. The first case of the nef threshold is a `(-1)`-curve, and the second is the conic bundle case. This uses the relative Kleiman criterion `hRA`. From the named hypotheses H1, H2, H3, H4 and H6. -/
theorem PairModel.isMoriFibreSpace_of_not_isMinimal [IsAlgClosed k]
    (h1 : RegularSurfacePoints k) (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k)
    (h4 : FreeContraction k) (h6 : IntersectionNumberBasics k)
    (hRA : ∀ (B : PairModel k) (Y : NormalVariety k) (f : B.X.toScheme ⟶ Y.toScheme),
      B.IsSmoothSurface → f ≫ Y.str = B.X.str → IsContraction f →
        IsExtremalContraction B.I f → (∀ C, IsContracted f C → B.I.dot B.P.KΔ C < 0) →
          IsRAmpleOver (-B.P.KΔ) f)
    (A : PairModel k) (hA : A.IsSmoothSurface) (hno : A.HasNoMinusOneCurve)
    (hK : ¬ IsMinimal A) {H : Divisor ℤ A.X} (hH : IsRelAmple H A.X.str)
    (hH3 : ∀ u v : ℕ, 0 < u → 0 < v →
      ∃ C : Curve A.X, A.I.dot ((v : ℤ) • H + (u : ℤ) • A.P.K.K).toReal C ≠ 0) :
    IsMoriFibreSpace A := by
  have hKΔ : A.P.KΔ = A.P.K.K.toReal := by rw [Pair.KΔ, hA.2.2, add_zero]
  have hKn : ¬ IsNef A.I A.P.K.K.toReal := by
    rw [← hKΔ]
    exact hK
  rcases Surface.nefThreshold_cases h1 h2 h3 h6 A hA hH hKn with
    ⟨E, hE, hEE, hKE⟩ | ⟨u, v, hu, hv, hLn, hLL, hHL, hKL⟩ | ⟨u, v, hu, hv, hL⟩
  · exact absurd hKE (hno E hE hEE)
  · exact A.isMoriFibreSpace_of_conicBundle h1 h2 h3 h4 h6 hRA hA hno hH hu hv hLn hLL hHL hKL
  · obtain ⟨C, hC⟩ := hH3 u v hu hv
    exact absurd (hL C) hC

namespace Surface

/-- The minimal model program for smooth projective surfaces S12, from the named hypotheses H1 to H6, Castelnuovo's theorem S10, and two more hypotheses. The first is the relative Kleiman criterion `hRA`: `-K` is ample over each extremal contraction of a smooth projective surface on which `K` is negative. The second, `hH3`, chooses an ample divisor outside the third case of the nef threshold, on each surface with no `(-1)`-curve, with Picard number at least two, on which `K` is not nef. -/
theorem minimalModel_of_relativeKleiman [IsAlgClosed k] [CharZero k]
    (h1 : RegularSurfacePoints k) (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k)
    (h4 : FreeContraction k) (h5 : KleimanCriterion k) (h6 : IntersectionNumberBasics k)
    (hC : Castelnuovo k)
    (hRA : ∀ (B : PairModel k) (Y : NormalVariety k) (f : B.X.toScheme ⟶ Y.toScheme),
      B.IsSmoothSurface → f ≫ Y.str = B.X.str → IsContraction f →
        IsExtremalContraction B.I f → (∀ C, IsContracted f C → B.I.dot B.P.KΔ C < 0) →
          IsRAmpleOver (-B.P.KΔ) f)
    (hH3 : ∀ B : PairModel k, B.IsSmoothSurface → B.HasNoMinusOneCurve → ¬ IsMinimal B →
      2 ≤ Module.finrank ℝ B.I.N₁ → ∃ H : Divisor ℤ B.X, IsRelAmple H B.X.str ∧
        ∀ u v : ℕ, 0 < u → 0 < v →
          ∃ C : Curve B.X, B.I.dot ((v : ℤ) • H + (u : ℤ) • B.P.K.K).toReal C ≠ 0) :
    SurfaceMMP k :=
  minimalModel_of_conicBundle h1 h5 h6 hC fun B hB hno hK hρ => by
    obtain ⟨H, hH, hH3'⟩ := hH3 B hB hno hK hρ
    exact B.isMoriFibreSpace_of_not_isMinimal h1 h2 h3 h4 h6 hRA hB hno hK hH hH3'

end Surface

end MinimalModel
