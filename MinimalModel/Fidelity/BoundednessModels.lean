/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.BCHMModels
import MinimalModel.Fidelity.Centre
import MinimalModel.Fidelity.PositiveNegative
import MinimalModel.Statements.Boundedness

/-!
# Fidelity: the checks F2, F3 and F4 of S53, S54 and S55

Checks F2, F3 and F4 of spec 06.3 for three statements of milestone S1 from family F: BAB S53 (`BAB`), the index conjecture S54 (`IndexConj`) and the cone conjecture S55 (`ConeConj`).

* Over the spectrum of a field each point is the image of an isomorphism from the spectrum of its residue field (`isIso_fromSpecResidueField_of_field`), so the fibre of a morphism to `Spec K` is the whole scheme (`isIso_fiberι_of_field`, `exists_iso_fiber_of_field`).
* F2 for S53: the point with the pair `(Spec k, 0)` is `ε`-lc for each `ε`, with `-(K + Δ)` nef and big, and it is the fibre of the identity of the point over its closed point (`pointModel_bab`). F3 for S53: without the bound on the number of families, each projective variety is a fibre of its structure morphism, so the variant holds for free (`babUnbounded`). The finiteness of the family carries the content.
* A variety of dimension zero has no prime divisor (`isEmpty_primeDivisor_of_dim_eq_zero`). F2 for S54: S54 holds in dimension zero with `N = 1` (`indexConj_zero`), and the point meets its hypotheses (`pointPair_indexConj_hypotheses`). F3 for S54: with `N (K + Δ) ∼_ℝ 0` in place of `N (K + Δ) ∼ 0`, the conclusion holds for free with `N = 1` (`indexConjReal`). So the conclusion that `N (K + Δ)` is integral and principal carries the content.
* F2 for S55: on a variety with no prime divisor and no curve, the space of classes is a point, and the whole space is a rational polyhedral fundamental domain for both actions (`coneConjConclusion_of_isEmpty`). The point meets the hypotheses and the conclusion (`pointModel_coneConj`).
-/

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace MinimalModel

/-! ## Fibres over the spectrum of a field -/

section Fibre

/-- Over the spectrum of a field, the map from the spectrum of the residue field at a point is an isomorphism. -/
theorem isIso_fromSpecResidueField_of_field {K : Type u} [Field K] (x : Spec (CommRingCat.of K)) :
    IsIso ((Spec (CommRingCat.of K)).fromSpecResidueField x) := by
  have := x.isPrime
  have h : CommRingCat.ofHom (algebraMap (CommRingCat.of K) x.asIdeal.ResidueField) =
      (Ideal.algEquivResidueFieldOfField x.asIdeal).toRingEquiv.toCommRingCatIso.hom := by
    ext a
    simp [Ideal.algEquivResidueFieldOfField_apply]
  have : IsIso (CommRingCat.ofHom (algebraMap (CommRingCat.of K) x.asIdeal.ResidueField)) := by
    rw [h]
    infer_instance
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
  infer_instance

/-- The fibre of a morphism to the spectrum of a field, over each point, is the whole scheme. -/
theorem isIso_fiberι_of_field {K : Type u} [Field K] {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of K))
    (t : Spec (CommRingCat.of K)) : IsIso (f.fiberι t) := by
  have := isIso_fromSpecResidueField_of_field t
  show IsIso (Limits.pullback.fst f ((Spec (CommRingCat.of K)).fromSpecResidueField t))
  infer_instance

/-- Each scheme over the spectrum of a field is its own fibre over each point, by an isomorphism over the scheme. -/
theorem exists_iso_fiber_of_field {K : Type u} [Field K] {Y Z : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of K)) (t : Spec (CommRingCat.of K)) (g : Y ⟶ Z) :
    ∃ e : Y ≅ f.fiber t, e.hom ≫ f.fiberι t ≫ g = g := by
  have := isIso_fiberι_of_field f t
  exact ⟨(asIso (f.fiberι t)).symm, by simp only [Iso.symm_hom, asIso_inv, IsIso.inv_hom_id_assoc]⟩

end Fibre

/-! ## S53 -/

section BAB

variable (k : Type u) [Field k]

/-- Each point of the point is closed. -/
theorem pointVariety_isClosed_singleton (t : (pointVariety k).toScheme) :
    IsClosed ({t} : Set (pointVariety k).toScheme) := by
  rw [show ({t} : Set (pointVariety k).toScheme) = Set.univ from
    Set.eq_univ_of_forall fun x => Subsingleton.elim x t]
  exact isClosed_univ

/-- The pair `(Spec k, 0)` is `ε`-lc for each `ε`: it has no prime divisor and no divisorial valuation. -/
theorem pointPair_isEpsLc (ε : ℝ) : IsEpsLc ε (pointPair k) :=
  ⟨fun Q => isEmptyElim Q, fun v hv => absurd hv (pointVariety_not_isDivisorial k v)⟩

/-- F2 for S53: the point with the pair `(Spec k, 0)` has dimension `0`, is `ε`-lc for each `ε`, and has `-(K + Δ)` nef and big. It is the fibre of the identity of the point, which is projective, over its closed point, by an isomorphism over `k`. -/
theorem pointModel_bab (ε : ℝ) :
    ((pointModel k).X.dim = 0 ∧ IsEpsLc ε (pointModel k).P ∧
      IsNef (pointModel k).I (-(pointModel k).P.KΔ) ∧ IsBig (-(pointModel k).P.KΔ)) ∧
    ∃ π : (pointVariety k).toScheme ⟶ (pointVariety k).toScheme,
      (π ≫ (pointVariety k).str = (pointVariety k).str ∧ IsProjectiveHom (X := pointVariety k) π) ∧
      ∃ t : (pointVariety k).toScheme, IsClosed ({t} : Set (pointVariety k).toScheme) ∧
        ∃ e : (pointModel k).X.toScheme ≅ π.fiber t,
          e.hom ≫ π.fiberι t ≫ (pointVariety k).str = (pointModel k).X.str := by
  have : IsEmpty (PrimeDivisor (pointModel k).X) :=
    inferInstanceAs (IsEmpty (PrimeDivisor (pointVariety k)))
  have : IsEmpty (Curve (pointModel k).X) := inferInstanceAs (IsEmpty (Curve (pointVariety k)))
  exact ⟨⟨pointVariety_dim k, pointPair_isEpsLc k ε, fun C => isEmptyElim C,
      ⟨0, 0, isAmple_of_isEmpty (X := pointVariety k) (pointVariety_isProjective k) 0, le_rfl,
        rLinEquiv_of_isEmpty _ _⟩⟩,
    (pointVariety k).str, ⟨Category.comp_id _, pointVariety_isProjective k⟩,
    genericPoint (pointVariety k).toScheme, pointVariety_isClosed_singleton k _,
    exists_iso_fiber_of_field (K := k) (pointVariety k).str _ (pointVariety k).str⟩

/-- S53 without the bound on the number of families: each `X` of the statement is the fibre of some projective morphism of normal varieties over a closed point. -/
def BABUnbounded : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∀ A : PairModel k, A.X.dim = d → IsEpsLc ε A.P →
    IsNef A.I (-A.P.KΔ) → IsBig (-A.P.KΔ) →
      ∃ (V T : NormalVariety k) (π : V.toScheme ⟶ T.toScheme),
        (π ≫ T.str = V.str ∧ IsProjectiveHom (X := V) π) ∧
        ∃ t : T.toScheme, IsClosed ({t} : Set T.toScheme) ∧
          ∃ e : A.X.toScheme ≅ π.fiber t, e.hom ≫ π.fiberι t ≫ V.str = A.X.str

/-- F3 for S53: the variant without the bound on the number of families holds for free. Each projective `X` is the fibre of its structure morphism `X → Spec k` over the closed point. -/
theorem babUnbounded : BABUnbounded k := by
  intro d ε _ A _ _ _ _
  exact ⟨A.X, pointVariety k, A.X.str, ⟨Category.comp_id _, A.projective⟩,
    genericPoint (pointVariety k).toScheme, pointVariety_isClosed_singleton k _,
    exists_iso_fiber_of_field (K := k) A.X.str _ A.X.str⟩

end BAB

/-! ## S54 -/

section Index

variable {k : Type u} [Field k]

/-- A variety of dimension zero has no prime divisor: the coheight of each point is at most the Krull dimension, which is finite, so it is zero. -/
theorem isEmpty_primeDivisor_of_dim_eq_zero {X : NormalVariety k} (hX : X.dim = 0) :
    IsEmpty (PrimeDivisor X) := by
  refine ⟨fun c => ?_⟩
  have h := coheight_le_topologicalKrullDim (X := X) c.1
  have hne := X.topologicalKrullDim_ne_top
  rw [c.2] at h
  unfold NormalVariety.dim at hX
  generalize topologicalKrullDim X.toScheme = d at h hX hne
  induction d using WithBot.recBotCoe with
  | bot => simp at h
  | coe n =>
    induction n using ENat.recTopCoe with
    | top => exact hne rfl
    | coe j =>
      simp only [WithBot.unbotD_coe, ENat.toNat_natCast] at hX
      subst hX
      norm_num at h

variable (k)

/-- F2 for S54: the index conjecture holds in dimension zero, with `N = 1`. A variety of dimension zero has no prime divisor, so `K + Δ = 0`. -/
theorem indexConj_zero [IsAlgClosed k] [CharZero k] : IndexConj k 0 := by
  intro I _ _
  refine ⟨1, one_pos, fun X P _ hd _ _ _ => ?_⟩
  have := isEmpty_primeDivisor_of_dim_eq_zero hd
  exact ⟨0, isPrincipal_of_isEmpty 0, Finsupp.ext fun Q => isEmptyElim Q⟩

/-- F2 for S54: the pair `(Spec k, 0)` meets the hypotheses of S54 in dimension zero, for each set `I`. -/
theorem pointPair_indexConj_hypotheses (I : Set ℝ) :
    IsProjective (pointVariety k) ∧ (pointVariety k).dim = 0 ∧ IsKlt (pointPair k) ∧
      (pointPair k).Δ.CoeffsIn (insert 0 I) ∧ RLinEquiv (pointPair k).KΔ 0 :=
  ⟨pointVariety_isProjective k, pointVariety_dim k, pointPair_isKlt k, fun Q => isEmptyElim Q,
    rLinEquiv_of_isEmpty _ _⟩

/-- S54 with `N (K + Δ) ∼_ℝ 0` in place of `N (K + Δ) ∼ 0`. -/
def IndexConjReal [IsAlgClosed k] [CharZero k] (n : ℕ) : Prop :=
  ∀ I : Set ℝ, I.Finite → I ⊆ Set.Icc 0 1 ∩ Set.range ((↑) : ℚ → ℝ) →
    ∃ N : ℕ, 0 < N ∧ ∀ (X : NormalVariety k) (P : Pair X), IsProjective X → X.dim = n →
      IsKlt P → P.Δ.CoeffsIn (insert 0 I) → RLinEquiv P.KΔ 0 → RLinEquiv ((N : ℝ) • P.KΔ) 0

/-- F3 for S54: the variant with `∼_ℝ` in the conclusion holds for free, with `N = 1`. -/
theorem indexConjReal [IsAlgClosed k] [CharZero k] (n : ℕ) : IndexConjReal k n := by
  intro I _ _
  refine ⟨1, one_pos, fun X P _ _ _ _ h => ?_⟩
  rw [Nat.cast_one, one_smul]
  exact h

end Index

/-! ## S55 -/

section Cone

variable {k : Type u} [Field k]

/-- The conclusion of S55 for the model `A`. -/
def ConeConjConclusion (A : PairModel k) : Prop :=
  (∃ F, IsRatPolyCone A.I F ∧
      (∀ z, z ∈ effNefCone A.I ↔ ∃ g, IsAutOf A.P g ∧ z ∈ autPull A.I g F) ∧
      ∀ g, IsAutOf A.P g → (interiorN1 A.I F ∩ autPull A.I g (interiorN1 A.I F)).Nonempty →
        AutActsTrivially A.I g) ∧
    (∃ F, IsRatPolyCone A.I F ∧
      (∀ z, z ∈ effMovCone A.I ↔ ∃ σ, IsPsAutOf A.P σ ∧ z ∈ psAutPull A.I σ F) ∧
      ∀ σ, IsPsAutOf A.P σ → (interiorN1 A.I F ∩ psAutPull A.I σ (interiorN1 A.I F)).Nonempty →
        PsAutActsTrivially A.I σ)

/-- S55 is the statement that each model that meets its hypotheses has its conclusion. -/
theorem coneConj_iff [IsAlgClosed k] [CharZero k] :
    ConeConj k ↔ ∀ A : PairModel k, IsQFactorial A.X → IsKlt A.P → (∀ C, A.I.dot A.P.KΔ C = 0) →
      ConeConjConclusion A :=
  Iff.rfl

/-- With no curves, the space of classes is a point, the cone spanned by no divisor. -/
theorem isRatPolyCone_univ_of_isEmpty {X : NormalVariety k} [IsEmpty (Curve X)]
    (I : IntersectionData X) : IsRatPolyCone I Set.univ := by
  refine ⟨0, Fin.elim0, fun j => j.elim0, Eq.symm (Set.eq_univ_of_forall fun z => ?_)⟩
  rw [Set.mem_setOf_eq]
  exact ⟨Fin.elim0, fun j => j.elim0, funext fun C => isEmptyElim C⟩

/-- On a variety with no prime divisor and no curve, the conclusion of S55 holds with the whole space of classes, which is a point, as the fundamental domain of both actions. -/
theorem coneConjConclusion_of_isEmpty (A : PairModel k) [IsEmpty (PrimeDivisor A.X)]
    [IsEmpty (Curve A.X)] : ConeConjConclusion A := by
  have hz : ∀ z w : Curve A.X → ℝ, z = w := fun z w => funext fun C => isEmptyElim C
  have he : ∀ z, z ∈ effCone A.I := fun z => ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, hz _ _⟩
  refine ⟨⟨Set.univ, isRatPolyCone_univ_of_isEmpty A.I, fun z => ⟨fun _ => ⟨Iso.refl _,
      ⟨Category.id_comp _, fun Q => isEmptyElim Q⟩, 0, 0, isRCartier_of_isEmpty (X := A.X) 0,
      Set.mem_univ _, fun Q => isEmptyElim Q, hz _ _⟩,
    fun _ => ⟨⟨0, isRCartier_of_isEmpty (X := A.X) 0, fun C => isEmptyElim C, hz _ _⟩, he z⟩⟩,
    fun _ _ _ _ _ _ _ => hz _ _⟩,
    ⟨Set.univ, isRatPolyCone_univ_of_isEmpty A.I, fun z => ⟨fun _ => ⟨AlgEquiv.refl,
      ⟨⟨fun P => isEmptyElim P, fun Q => isEmptyElim Q⟩, fun P => isEmptyElim P⟩, 0, 0,
      isRCartier_of_isEmpty (X := A.X) 0, Set.mem_univ _, fun P => isEmptyElim P, hz _ _⟩,
    fun _ => ⟨subset_closure ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, hz _ _⟩, he z⟩⟩,
    fun _ _ _ _ _ _ _ => hz _ _⟩⟩

variable (k)

/-- F2 for S55: the point is `ℚ`-factorial, `(Spec k, 0)` is klt with `K + Δ` numerically trivial, and the conclusion of S55 holds. -/
theorem pointModel_coneConj :
    (IsQFactorial (pointModel k).X ∧ IsKlt (pointModel k).P ∧
      ∀ C, (pointModel k).I.dot (pointModel k).P.KΔ C = 0) ∧ ConeConjConclusion (pointModel k) :=
  have : IsEmpty (PrimeDivisor (pointModel k).X) := inferInstanceAs (IsEmpty (PrimeDivisor (pointVariety k)))
  have : IsEmpty (Curve (pointModel k).X) := inferInstanceAs (IsEmpty (Curve (pointVariety k)))
  ⟨⟨isQFactorial_of_isEmpty (X := pointVariety k), pointPair_isKlt k, fun C => isEmptyElim C⟩,
    coneConjConclusion_of_isEmpty (pointModel k)⟩

end Cone

end MinimalModel
