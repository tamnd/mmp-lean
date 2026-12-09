/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.ContractionCanonical
import MinimalModel.Surface.ContractionPicard

/-!
# Relatively minimal surfaces

A smooth projective surface is relatively minimal when it has no `(-1)`-curve: no curve `E` with `E² = -1` and `K · E = -1`. This file proves that each smooth projective surface has a birational morphism onto a relatively minimal one (Hartshorne, Algebraic Geometry, Theorem V.5.8). The proof contracts the `(-1)`-curves one by one with Castelnuovo's theorem (S10, `MinimalModel.Castelnuovo`). Each contraction lowers the Picard number by one (step C3), so the process ends.

* `MinimalModel.PairModel.HasNoMinusOneCurve`: the pair model has no `(-1)`-curve.
* `MinimalModel.isIso_morphismRestrict_of_le`: a morphism that is an isomorphism over an open set is one over each smaller open set.
* `MinimalModel.Surface.IsCurveContraction.isBirationalHom_comp`: the contraction of a curve followed by a proper birational morphism is birational.
* `MinimalModel.Surface.IsCurveContraction.pairModel_isSmoothSurface`: the pair model on the target of the contraction of a curve on a smooth surface is a smooth surface.
* `MinimalModel.Surface.relativelyMinimal`: each smooth projective surface has a proper birational morphism onto a smooth projective surface with no `(-1)`-curve.
* `MinimalModel.Surface.minimalModel_of_isMoriFibreSpace`: the minimal model program for smooth projective surfaces (S12), when each smooth projective surface with no `(-1)`-curve and a canonical divisor that is not nef is a Mori fibre space.

The theorem takes Castelnuovo's theorem `MinimalModel.Castelnuovo` as a hypothesis, the statement that step D6 proves. It also takes H1 (`RegularSurfacePoints`) and H6 (`IntersectionNumberBasics`). This is step E6 of milestone S5.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-- A pair model has no `(-1)`-curve: no prime divisor `E` has `E² = -1` and `K · E = -1`. A smooth projective surface with this property is relatively minimal (Hartshorne, Algebraic Geometry, V.5). -/
def PairModel.HasNoMinusOneCurve (A : PairModel k) : Prop :=
  ∀ (E : PrimeDivisor A.X) (hE : height E.1 = 1),
    A.I.dot (Divisor.toReal (Finsupp.single E 1)) ⟨E.1, hE⟩ = -1 →
      A.I.dot A.P.KΔ ⟨E.1, hE⟩ ≠ -1

/-- A morphism that is an isomorphism over an open set `U` is an isomorphism over each open set `V ≤ U`. -/
theorem isIso_morphismRestrict_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens} (hVU : V ≤ U)
    (h : IsIso (f ∣_ U)) : IsIso (f ∣_ V) := by
  have h' : IsIso ((f ∣_ U) ∣_ (U.ι ⁻¹ᵁ V)) :=
    IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme) h _
  have hUV : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hVU]
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict f U (U.ι ⁻¹ᵁ V) ≪≫ morphismRestrictEq f hUV)).mp h'

namespace Surface

namespace IsCurveContraction

variable {X Y : NormalVariety k} {f : X.toScheme ⟶ Y.toScheme} {E : PrimeDivisor X}
  {p : Y.toScheme} (hf : IsCurveContraction f E p)

include hf

/-- The contraction of a curve followed by a proper birational morphism `g : Y → Z` is birational. The morphism `g` is an isomorphism over a nonempty open set `U`, and `f` is an isomorphism away from the closed point `p`. So `f ≫ g` is an isomorphism over `U` minus the closed point `g p`. This open set contains the generic point of `Z`, because a closed point of `Z` is not its generic point when `Z` has positive dimension. -/
theorem isBirationalHom_comp {Z : NormalVariety k} (hZ : Z.dim ≠ 0) (g : Y.toScheme ⟶ Z.toScheme)
    [IsProper g] (hg : IsBirationalHom g) : IsBirationalHom (f ≫ g) := by
  obtain ⟨U, ⟨z, hz⟩, hU⟩ := hg
  have hq : IsClosed ({g.base p} : Set Z.toScheme) := by
    rw [← Set.image_singleton]
    exact g.isClosedMap _ hf.isClosed
  let W : Z.toScheme.Opens := U ⊓ ⟨{g.base p}ᶜ, hq.isOpen_compl⟩
  have hηU : genericPoint Z.toScheme ∈ U :=
    ((genericPoint_spec Z.toScheme).mem_open_set_iff U.isOpen).mpr ⟨z, trivial, hz⟩
  have hηp : genericPoint Z.toScheme ≠ g.base p := by
    intro h
    rw [← h] at hq
    have h0 := Scheme.isClosed_singleton_iff_height_eq_zero.mp hq
    have h1 : coheight (genericPoint Z.toScheme) = 0 :=
      Order.coheight_eq_zero.mpr fun y _ => Scheme.le_iff_specializes.mpr (genericPoint_specializes y)
    have h2 := Z.height_add_coheight (genericPoint Z.toScheme)
    rw [h0, h1, add_zero] at h2
    exact hZ (by exact_mod_cast h2.symm)
  refine ⟨W, ⟨_, hηU, hηp⟩, ?_⟩
  rw [morphismRestrict_comp]
  have hgW : IsIso (g ∣_ W) := isIso_morphismRestrict_of_le g inf_le_left hU
  have hfW : IsIso (f ∣_ g ⁻¹ᵁ W) := by
    refine isIso_morphismRestrict_of_le f ?_ hf.isIso
    intro y hy h
    exact hy.2 (congrArg g.base h)
  exact IsIso.comp_isIso' hfW hgW

/-- The push of a pair with no boundary has no boundary. -/
theorem pushPair_Δ_eq_zero {P : Pair X} (hP : P.Δ = 0) (hYC : ∀ D : Divisor ℤ Y, IsCartier D) :
    (hf.pushPair P hYC).Δ = 0 :=
  Finsupp.ext fun Q => by
    show hf.push P.Δ Q = 0
    rw [hf.push_apply, hP, Finsupp.coe_zero, Pi.zero_apply]

end IsCurveContraction

/-- The pair model on the target of the contraction of a curve on a smooth surface with no boundary is a smooth surface, when the target is smooth. -/
theorem IsCurveContraction.pairModel_isSmoothSurface {Y : NormalVariety k} {p : Y.toScheme}
    (A : PairModel k) (hA : A.IsSmoothSurface) {f : A.X.toScheme ⟶ Y.toScheme}
    {E : PrimeDivisor A.X} (hf : IsCurveContraction f E p) (hYS : Y.IsSmooth)
    (hYC : ∀ D : Divisor ℤ Y, IsCartier D) (hY : IsProjective Y) :
    (hf.pairModel A.P A.I hYC hY).IsSmoothSurface :=
  ⟨hYS, hf.dim_Y, hf.pushPair_Δ_eq_zero hA.2.2 hYC⟩

/-- Each smooth projective surface `X` has a proper birational morphism onto a smooth projective surface with no `(-1)`-curve (Hartshorne, Algebraic Geometry, Theorem V.5.8). The proof is by induction on the Picard number, the dimension of `N₁(X)`. When `X` has a `(-1)`-curve `E`, Castelnuovo's theorem contracts `E` to a smooth projective surface `Y`, and `N₁(Y)` has one dimension less than `N₁(X)` (step C3). Castelnuovo's theorem `MinimalModel.Castelnuovo` is a hypothesis: step D6 proves it. -/
theorem relativelyMinimal [IsAlgClosed k] [CharZero k] (h1 : RegularSurfacePoints k)
    (h6 : IntersectionNumberBasics k) (hC : Castelnuovo k) (A : PairModel k)
    (hA : A.IsSmoothSurface) :
    ∃ B : PairModel k, B.IsSmoothSurface ∧ B.HasNoMinusOneCurve ∧
      ∃ f : A.X.toScheme ⟶ B.X.toScheme, f ≫ B.X.str = A.X.str ∧ IsProper f ∧
        IsBirationalHom f := by
  suffices h : ∀ n : ℕ, ∀ A : PairModel k, Module.finrank ℝ A.I.N₁ = n → A.IsSmoothSurface →
      ∃ B : PairModel k, B.IsSmoothSurface ∧ B.HasNoMinusOneCurve ∧
        ∃ f : A.X.toScheme ⟶ B.X.toScheme, f ≫ B.X.str = A.X.str ∧ IsProper f ∧
          IsBirationalHom f from h _ A rfl hA
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn hA
  by_cases hm : A.HasNoMinusOneCurve
  · exact ⟨A, hA, hm, 𝟙 _, Category.id_comp _, inferInstance,
      ⟨⊤, ⟨genericPoint A.X.toScheme, trivial⟩, inferInstance⟩⟩
  simp only [PairModel.HasNoMinusOneCurve, not_forall, not_not] at hm
  obtain ⟨E, hE, hEE, hKE⟩ := hm
  obtain ⟨Y, f, hYS, hYd, hYp, hcomp, hprop, p, hp, hfE, hpre, hiso⟩ :=
    hC A hA E hE hEE hKE
  have hf : IsCurveContraction f E p :=
    ⟨hA.2.1, hYd, hcomp, hprop, hp, hfE, hpre, hiso⟩
  have hXC : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hA.2.1).1 hA.1
  have hYC : ∀ D : Divisor ℤ Y, IsCartier D := (h1 Y hYd).1 hYS
  have hE2 : A.I.dot (Finsupp.single E 1) hf.exceptionalCurve ≠ 0 := by
    have hc : hf.exceptionalCurve = ⟨E.1, hE⟩ := Subtype.ext rfl
    have hs : (Finsupp.single E (1 : ℝ) : Divisor ℝ A.X) = Divisor.toReal (Finsupp.single E 1) := by
      rw [Divisor.toReal, Finsupp.mapRange_single, Int.cast_one]
    rw [hc, hs, hEE]
    norm_num
  have hrk := hf.finrank_N₁ h6 A.projective hA.1 A.I hYC hXC hE2
  obtain ⟨B, hB, hBm, (g : Y.toScheme ⟶ B.X.toScheme), hgc, hgp, hgb⟩ :=
    ih (Module.finrank ℝ (hf.intersectionData A.I hYC).N₁) (by omega)
      (hf.pairModel A.P A.I hYC hYp) rfl
      (IsCurveContraction.pairModel_isSmoothSurface A hA hf hYS hYC hYp)
  have hBd : B.X.dim ≠ 0 := by
    rw [hB.2.1]
    norm_num
  have hgc' : g ≫ B.X.str = Y.str := hgc
  have : IsProper f := hprop
  have : @IsProper Y.toScheme B.X.toScheme g := hgp
  refine ⟨B, hB, hBm, f ≫ g, ?_, inferInstance, hf.isBirationalHom_comp hBd g hgb⟩
  rw [Category.assoc, hgc']
  exact hcomp

/-- The minimal model program for smooth projective surfaces (S12, `MinimalModel.SurfaceMMP`), from a hypothesis on the relatively minimal surfaces. Assume that each smooth projective surface with no `(-1)`-curve whose canonical divisor is not nef is a Mori fibre space: a conic bundle over a curve or a surface of Picard number one (Hartshorne V.5, KM98 Theorem 1.29). Then each smooth projective surface has a proper birational morphism onto a smooth projective surface that is minimal or a Mori fibre space. The proof applies `MinimalModel.Surface.relativelyMinimal` and then the hypothesis. Steps E4 and E5 are to prove the hypothesis. -/
theorem minimalModel_of_isMoriFibreSpace [IsAlgClosed k] [CharZero k] (h1 : RegularSurfacePoints k)
    (h6 : IntersectionNumberBasics k) (hC : Castelnuovo k)
    (hM : ∀ B : PairModel k, B.IsSmoothSurface → B.HasNoMinusOneCurve → ¬ IsMinimal B →
      IsMoriFibreSpace B) :
    SurfaceMMP k := by
  intro A hA
  obtain ⟨B, hB, hBm, f, hfc, hfp, hfb⟩ := relativelyMinimal h1 h6 hC A hA
  refine ⟨B, hB, f, hfc, hfp, hfb, ?_⟩
  by_cases h : IsMinimal B
  · exact Or.inl h
  · exact Or.inr (hM B hB hBm h)

end Surface

end MinimalModel
