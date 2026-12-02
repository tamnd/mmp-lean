/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.FoundationsF2
import Mathlib.Topology.Sheaves.Skyscraper

/-!
# A false variant of S02: vanishing in degree zero

This file gives check F3 for S02 (`MinimalModel.KawamataViehweg`). The variant `KawamataViehwegAllDegrees` asks for the vanishing of `H^i(π⁻¹ W, 𝒪_X(N))` for each `i ≥ 0`, and not only for `i > 0`. It is false on the point `Spec k`, with the data of the instance `pointPair_kawamataViehweg_hypotheses` of F2 (`not_kawamataViehwegAllDegrees`).

## The proof

* Let `V` be an open set of `X` that contains the generic point `η`. The map `toSkyscraperFF` sends the presheaf `divisorialPresheaf D V` to the skyscraper sheaf at `η` with the value `k(X)`. On an open set that contains `η` it is the inclusion of the sections in `k(X)`.
* The skyscraper presheaf is a sheaf, so this map factors through the sheafification `𝒪_V(D)`. Thus a nonzero section `φ` of the presheaf over `V` gives a nonzero section of `𝒪_V(D)` over `V`.
* The open set `V` is the terminal object of the opens of `V`, so `H⁰(V, 𝒪_V(D))` is the group of sections of `𝒪_V(D)` over `V` (`Sheaf.H.equiv₀`). Thus `H⁰` is not zero (`nontrivial_H_zero_divisorialSheaf`).
* On the point, the function `1` is a section of `𝒪(0)`, because the point has no prime divisor.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

section Skyscraper

open scoped Classical

variable {X : NormalVariety k} (D : Divisor ℤ X) (V : X.toScheme.Opens) (p : TopCat.of V)

/-- The component at `W` of the map `toSkyscraperFF`. On an open set that contains `p` it is the inclusion of the sections in `k(X)`. On the other open sets the target is a terminal object. -/
def toSkyscraperFFApp (W : (Opens V)ᵒᵖ) :
    (divisorialPresheaf D V).obj W ⟶
      (skyscraperPresheaf (X := TopCat.of V) p (AddCommGrpCat.of (FF X))).obj W :=
  if h : p ∈ W.unop then
    AddCommGrpCat.ofHom (divisorialSections D (Subtype.val '' (W.unop : Set V))).subtype ≫
      eqToHom (ite_eq_left h).symm
  else ((ite_eq_right h).symm.ndrec terminalIsTerminal).from _

/-- On an open set `W` that contains `p`, the component `toSkyscraperFFApp` is the inclusion of the sections in `k(X)`. -/
theorem toSkyscraperFFApp_of_mem {W : (Opens V)ᵒᵖ} (h : p ∈ W.unop) :
    toSkyscraperFFApp D V p W =
      AddCommGrpCat.ofHom (divisorialSections D (Subtype.val '' (W.unop : Set V))).subtype ≫
        eqToHom (ite_eq_left h).symm :=
  dite_eq_left h

/-- The map from the presheaf `divisorialPresheaf D V` to the skyscraper sheaf at the point `p` with the value `k(X)`. -/
def toSkyscraperFF :
    divisorialPresheaf D V ⟶ skyscraperPresheaf (X := TopCat.of V) p (AddCommGrpCat.of (FF X)) where
  app := toSkyscraperFFApp D V p
  naturality W W' i := by
    show _ ≫ toSkyscraperFFApp D V p W' = toSkyscraperFFApp D V p W ≫ _
    by_cases hW' : p ∈ W'.unop
    · have hW : p ∈ W.unop := leOfHom i.unop hW'
      have hcomp : (divisorialPresheaf D V).map i ≫
          AddCommGrpCat.ofHom (divisorialSections D (Subtype.val '' (W'.unop : Set V))).subtype =
          AddCommGrpCat.ofHom (divisorialSections D (Subtype.val '' (W.unop : Set V))).subtype := by
        ext x
        rfl
      rw [toSkyscraperFFApp_of_mem D V p hW', toSkyscraperFFApp_of_mem D V p hW]
      simp only [skyscraperPresheaf_map, dite_eq_left hW']
      refine (Category.assoc _ _ _).symm.trans ((eq_whisker hcomp _).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      exact whisker_eq _ (eqToHom_trans _ _).symm
    · exact ((ite_eq_right hW').symm.ndrec terminalIsTerminal).hom_ext _ _

/-- On an open set `W` that contains `p`, the map `toSkyscraperFF` is the inclusion of the sections in `k(X)`. -/
theorem toSkyscraperFF_app_of_mem {W : (Opens V)ᵒᵖ} (h : p ∈ W.unop) :
    (toSkyscraperFF D V p).app W =
      AddCommGrpCat.ofHom (divisorialSections D (Subtype.val '' (W.unop : Set V))).subtype ≫
        eqToHom (ite_eq_left h).symm :=
  toSkyscraperFFApp_of_mem D V p h

/-- On an open set `W` that contains `p`, the map `toSkyscraperFF` sends a nonzero section to a nonzero element. -/
theorem toSkyscraperFF_app_ne_zero {W : (Opens V)ᵒᵖ} (h : p ∈ W.unop)
    {x : divisorialSections D (Subtype.val '' (W.unop : Set V))} (hx : (x : FF X) ≠ 0) :
    ((toSkyscraperFF D V p).app W).hom x ≠ 0 := by
  rw [toSkyscraperFF_app_of_mem D V p h]
  intro h0
  apply hx
  apply (ConcreteCategory.bijective_of_isIso (eqToHom (ite_eq_left h).symm :
    AddCommGrpCat.of (FF X) ⟶ _)).1
  rw [map_zero]
  exact h0

/-- Let `V` be an open set of `X` that contains the generic point. If a nonzero rational function `φ` is a section of `𝒪_X(D)` over `V`, then `H⁰(V, 𝒪_X(D))` is not zero. -/
theorem nontrivial_H_zero_divisorialSheaf {D : Divisor ℤ X} {V : X.toScheme.Opens}
    (hV : genericPoint X.toScheme ∈ V) {φ : FF X} (hφ : φ ≠ 0)
    (hmem : φ ∈ divisorialSections D (V : Set X.toScheme)) :
    Nontrivial (Sheaf.H (divisorialSheaf D V) 0 : Type u) := by
  let p : TopCat.of V := ⟨genericPoint X.toScheme, hV⟩
  have hp : p ∈ (op (⊤ : Opens V)).unop := Opens.mem_top p
  have hQ : Presheaf.IsSheaf (Opens.grothendieckTopology V)
      (skyscraperPresheaf (X := TopCat.of V) p (AddCommGrpCat.of (FF X))) :=
    skyscraperPresheaf_isSheaf (X := TopCat.of V) p (AddCommGrpCat.of (FF X))
  have hT : Limits.IsTerminal (⊤ : Opens V) :=
    Limits.IsTerminal.ofUniqueHom (fun _ => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)
  let x : divisorialSections D (Subtype.val '' ((⊤ : Opens V) : Set V)) :=
    ⟨φ, divisorialSections_anti D (by rintro _ ⟨y, -, rfl⟩; exact y.2) hmem⟩
  let s : (divisorialSheaf D V).obj.obj (op ⊤) :=
    ((toSheafify (Opens.grothendieckTopology V) (divisorialPresheaf D V)).app (op ⊤)).hom x
  have hs : s ≠ 0 := by
    intro h0
    refine toSkyscraperFF_app_ne_zero D V p hp (x := x) hφ ?_
    have h1 : ((toSheafify (Opens.grothendieckTopology V) (divisorialPresheaf D V) ≫
        sheafifyLift (Opens.grothendieckTopology V) (toSkyscraperFF D V p) hQ).app (op ⊤)).hom x =
        ((toSkyscraperFF D V p).app (op ⊤)).hom x := by
      rw [toSheafify_sheafifyLift]
    rw [← h1]
    change ((sheafifyLift (Opens.grothendieckTopology V) (toSkyscraperFF D V p) hQ).app
      (op ⊤)).hom s = 0
    rw [h0]
    exact map_zero _
  refine ⟨⟨(Sheaf.H.equiv₀ (divisorialSheaf D V) hT).symm s, 0, fun h => hs ?_⟩⟩
  rw [← (Sheaf.H.equiv₀ (divisorialSheaf D V) hT).apply_symm_apply s, h, map_zero]

end Skyscraper

section Point

variable (k) in
/-- S02 with the vanishing of `H^i(π⁻¹ W, 𝒪_X(N))` for each `i ≥ 0`, and not only for `i > 0`. The hypotheses are the ones of `KawamataViehweg`. This variant is false (`not_kawamataViehwegAllDegrees`). -/
def KawamataViehwegAllDegrees [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ (X : NormalVariety k) (P : Pair X), IsKlt P → P.IsRationalBoundary →
    ∀ (U : Scheme.{u}) (g : U ⟶ Spec (CommRingCat.of k)) (π : X.toScheme ⟶ U),
      LocallyOfFiniteType g → π ≫ g = X.str → IsProjectiveHom (X := X) π →
      ∀ N : Divisor ℤ X, IsQCartier N.toRat → ∀ M : Divisor ℚ X, IsQCartier M →
        IsNefRel M.ratToReal π → IsBigRel M.ratToReal π →
        IsNumTrivialRel (N.toReal - P.KΔ - M.ratToReal) π →
        ∀ W : U.Opens, IsAffineOpen W → ∀ i : ℕ,
          Subsingleton (Sheaf.H (divisorialSheaf N (π ⁻¹ᵁ W)) i : Type u)

variable (k) in
/-- F3 for S02: the variant `KawamataViehwegAllDegrees` is false. Take the point `Spec k` with the data of `pointPair_kawamataViehweg_hypotheses`, the affine open set `W = Spec k` and `i = 0`. The function `1` is a section of `𝒪(0)` over the point, because the point has no prime divisor. So `H⁰` is not zero. -/
theorem not_kawamataViehwegAllDegrees [IsAlgClosed k] [CharZero k] :
    ¬ KawamataViehwegAllDegrees k := fun h => by
  obtain ⟨hklt, hrat, hlft, hcomp, hproj, hN, hM, hnef, hbig, hnum⟩ :=
    pointPair_kawamataViehweg_hypotheses k
  have hsub := h (pointVariety k) (pointPair k) hklt hrat (Spec (CommRingCat.of k)) (𝟙 _)
    (pointVariety k).str hlft hcomp hproj 0 hN 0 hM hnef hbig hnum ⊤ (isAffineOpen_top _) 0
  have hV : genericPoint (pointVariety k).toScheme ∈ (pointVariety k).str ⁻¹ᵁ ⊤ := by
    exact trivial
  have := nontrivial_H_zero_divisorialSheaf (D := (0 : Divisor ℤ (pointVariety k))) hV
    (one_ne_zero : (1 : FF (pointVariety k)) ≠ 0)
    (AddSubgroup.subset_closure (Set.mem_ofPred.mpr ⟨one_ne_zero, fun P => isEmptyElim P⟩))
  obtain ⟨y, hy⟩ := exists_ne (0 : Sheaf.H (divisorialSheaf (0 : Divisor ℤ (pointVariety k))
    ((pointVariety k).str ⁻¹ᵁ ⊤)) 0)
  exact hy (Subsingleton.elim _ _)

end Point

end MinimalModel
