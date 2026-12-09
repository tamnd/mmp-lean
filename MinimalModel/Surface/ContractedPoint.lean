/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.CastelnuovoContraction

/-!
# The local ring at the contracted point

Let `f : X → Y` be a proper morphism from a normal variety with `f_* 𝒪_X = 𝒪_Y`, and let `E` be a prime divisor of `X` whose closure is the fibre of `f` over a point `p`. This file describes the functions on `Y` near `p` as rational functions on `X`. This is the first part of step 3 of the proof of Castelnuovo's theorem (Hartshorne, Algebraic Geometry, Theorem V.5.7), where the local ring of `Y` at `p` is the ring of functions on `X` that are regular along `E`.

* A rational function with no pole at the prime divisors through a point `z` has no pole on an open neighbourhood of `z` (`MinimalModel.Surface.exists_open_ordAt_nonneg`).
* A rational function `g` on `X` with no pole at the prime divisors that meet the closure of `E` comes from a function `s` on an open neighbourhood `V` of `p` (`MinimalModel.Surface.exists_section_of_ordAt_nonneg`). The function `g` has no pole on an open set `W` that contains the closure of `E`. Since `f` is a closed map, `V = Y \ f(X \ W)` is open, and it contains `p` since the fibre over `p` is in `W`. By Hartogs, `g` is a section on `f⁻¹ V ⊆ W`, so `g = f^* s` since `f_* 𝒪_X = 𝒪_Y`.
* Conversely, the pullback of a function on an open neighbourhood of `p` has no pole at the prime divisors that meet the closure of `E` (`MinimalModel.Surface.ordAt_nonneg_of_section`).
* With the contraction of step D3 (`MinimalModel.PairModel.exists_contraction_localRing`).

This is step D4 of milestone S5.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

namespace Surface

/-- On a normal variety, a rational function with no pole at the prime divisors through a point `z` has no pole at the prime divisors that meet some open neighbourhood of `z`. -/
theorem exists_open_ordAt_nonneg (z : X.toScheme) {g : FF X}
    (h : ∀ Q : PrimeDivisor X, Q.1 ⤳ z → 0 ≤ ordAt g Q) :
    ∃ U : X.toScheme.Opens, z ∈ U ∧ ∀ Q : PrimeDivisor X, Q.1 ∈ U → 0 ≤ ordAt g Q := by
  obtain ⟨s, hs⟩ := exists_algebraMap_stalk_eq_of_ordAt_nonneg z h
  obtain ⟨U, hzU, t, rfl⟩ := X.toScheme.presheaf.exists_germ_eq s
  have : Nonempty U := ⟨⟨z, hzU⟩⟩
  refine ⟨U, hzU, fun Q hQ => ?_⟩
  rw [← hs, Scheme.algebraMap_germ_eq_germToFunctionField _ hzU t]
  exact ordAt_germToFunctionField_nonneg U t Q hQ

variable {Y : Scheme.{u}} (f : X.toScheme ⟶ Y)

/-- Let `f : X → Y` be a universally closed morphism from a normal variety with `f_* 𝒪_X = 𝒪_Y`. Let `E` be a prime divisor of `X` whose closure is the fibre of `f` over `p`. Let `g` be a rational function on `X` with no pole at the prime divisors that meet the closure of `E`. Then `g` is the pullback of a function `s` on an open neighbourhood `V` of `p`: the germ of `f^* s` at each point of `f⁻¹ V` is `g`. -/
theorem exists_section_of_ordAt_nonneg [UniversallyClosed f]
    (hf : ∀ U : Y.Opens, IsIso (f.app U)) {E : PrimeDivisor X} {p : Y}
    (hfib : f.base ⁻¹' {p} = closure {E.1}) {g : FF X}
    (h : ∀ Q : PrimeDivisor X, (∃ z ∈ closure ({E.1} : Set X.toScheme), Q.1 ⤳ z) →
      0 ≤ ordAt g Q) :
    ∃ V : Y.Opens, p ∈ V ∧ ∃ s : Γ(Y, V), ∀ (x : X.toScheme) (hx : x ∈ f ⁻¹ᵁ V),
      algebraMap _ (FF X) (X.toScheme.presheaf.germ (f ⁻¹ᵁ V) x hx (f.app V s)) = g := by
  -- The open set on which `g` has no pole.
  set S : Set X.toScheme :=
    {y | ∃ U : X.toScheme.Opens, y ∈ U ∧ ∀ Q : PrimeDivisor X, Q.1 ∈ U → 0 ≤ ordAt g Q}
  have hSo : IsOpen S := isOpen_iff_forall_mem_open.mpr fun y ⟨U, hyU, hU⟩ =>
    ⟨U, fun y' hy' => ⟨U, hy', hU⟩, U.isOpen, hyU⟩
  have hES : closure {E.1} ⊆ S := fun z hz =>
    exists_open_ordAt_nonneg z fun Q hQ => h Q ⟨z, hz, hQ⟩
  have hSord : ∀ Q : PrimeDivisor X, Q.1 ∈ S → 0 ≤ ordAt g Q := fun Q ⟨U, hQU, hU⟩ => hU Q hQU
  -- The open neighbourhood `V = Y \ f(X \ S)` of `p`.
  let V : Y.Opens := ⟨(f.base '' Sᶜ)ᶜ, (f.isClosedMap _ hSo.isClosed_compl).isOpen_compl⟩
  have hfE : f.base E.1 = p := by
    have h1 : E.1 ∈ closure ({E.1} : Set X.toScheme) := subset_closure rfl
    rw [← hfib] at h1
    exact h1
  have hpV : p ∈ V := by
    rintro ⟨w, hw, hwp⟩
    have h1 : w ∈ f.base ⁻¹' {p} := hwp
    rw [hfib] at h1
    exact hw (hES h1)
  have hVS : ∀ x ∈ f ⁻¹ᵁ V, x ∈ S := fun x hx => by
    by_contra hxS
    exact hx ⟨x, hxS, rfl⟩
  have hEV : E.1 ∈ f ⁻¹ᵁ V := show f.base E.1 ∈ V from hfE ▸ hpV
  have : Nonempty (f ⁻¹ᵁ V) := ⟨⟨E.1, hEV⟩⟩
  obtain ⟨t, ht⟩ :=
    exists_germToFunctionField_eq_of_ordAt_nonneg (f ⁻¹ᵁ V) fun Q hQ => hSord Q (hVS Q.1 hQ)
  obtain ⟨s, hs⟩ := (ConcreteCategory.bijective_of_isIso (f.app V)).2 t
  refine ⟨V, hpV, s, fun x hx => ?_⟩
  rw [hs, Scheme.algebraMap_germ_eq_germToFunctionField _ hx t, ht]

/-- Let `f : X → Y` be a morphism from a normal variety, and let `E` be a prime divisor of `X` whose closure is the fibre of `f` over `p`. Let `s` be a function on an open neighbourhood `V` of `p`, and let `g` be the germ of `f^* s` at the points of `f⁻¹ V`. Then `g` has no pole at the prime divisors that meet the closure of `E`. -/
theorem ordAt_nonneg_of_section {E : PrimeDivisor X} {p : Y}
    (hfib : f.base ⁻¹' {p} = closure {E.1}) {V : Y.Opens} (hpV : p ∈ V) (s : Γ(Y, V))
    {g : FF X} (hg : ∀ (x : X.toScheme) (hx : x ∈ f ⁻¹ᵁ V),
      algebraMap _ (FF X) (X.toScheme.presheaf.germ (f ⁻¹ᵁ V) x hx (f.app V s)) = g)
    (Q : PrimeDivisor X) (hQ : ∃ z ∈ closure ({E.1} : Set X.toScheme), Q.1 ⤳ z) :
    0 ≤ ordAt g Q := by
  obtain ⟨z, hz, hQz⟩ := hQ
  have hz' : z ∈ f.base ⁻¹' {p} := by rw [hfib]; exact hz
  have hzV : z ∈ f ⁻¹ᵁ V := show f.base z ∈ V from (Set.mem_singleton_iff.mp hz') ▸ hpV
  have hQV : Q.1 ∈ f ⁻¹ᵁ V := hQz.mem_open (f ⁻¹ᵁ V).isOpen hzV
  have : Nonempty (f ⁻¹ᵁ V) := ⟨⟨Q.1, hQV⟩⟩
  rw [← hg Q.1 hQV, Scheme.algebraMap_germ_eq_germToFunctionField _ hQV]
  exact ordAt_germToFunctionField_nonneg _ _ Q hQV

end Surface

/-- Castelnuovo's contraction and the local ring at the contracted point (Hartshorne, Algebraic Geometry, proof of Theorem V.5.7). Let `A` be a pair model over an algebraically closed field `k` of characteristic zero that is a smooth surface, with the hypotheses H1, H2, H3, H4 and H6. Let `E` be a prime divisor of `A` with `E² = -1` and `K · E = -1`. Then there is a contraction `f : X → Y` onto a normal projective variety that contracts `E` and no other curve, with `f(E)` a closed point `p` whose fibre is the closure of `E`. A rational function `g` on `X` is the pullback of a function on an open neighbourhood of `p` if and only if `g` has no pole at the prime divisors that meet the closure of `E`. -/
theorem PairModel.exists_contraction_localRing [IsAlgClosed k] [CharZero k]
    (h1 : RegularSurfacePoints k) (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k)
    (h4 : FreeContraction k) (h6 : IntersectionNumberBasics k) (A : PairModel k)
    (hA : A.IsSmoothSurface) (E : PrimeDivisor A.X) (hE : height E.1 = 1)
    (hEE : A.I.dot (Divisor.toReal (Finsupp.single E 1)) ⟨E.1, hE⟩ = -1)
    (hKE : A.I.dot A.P.KΔ ⟨E.1, hE⟩ = -1) :
    ∃ (Y : NormalVariety k) (f : A.X.toScheme ⟶ Y.toScheme), f ≫ Y.str = A.X.str ∧
      IsContraction f ∧ IsProjective Y ∧
      (∀ C : Curve A.X, IsContracted f C ↔ C = ⟨E.1, hE⟩) ∧
      ∃ (p : Y.toScheme) (_ : IsClosed ({p} : Set Y.toScheme)), f.base E.1 = p ∧
        f.base ⁻¹' {p} = closure {E.1} ∧ ∀ g : FF A.X,
          (∃ V : Y.toScheme.Opens, p ∈ V ∧ ∃ s : Γ(Y.toScheme, V),
            ∀ (x : A.X.toScheme) (hx : x ∈ f ⁻¹ᵁ V),
              algebraMap _ (FF A.X) (A.X.toScheme.presheaf.germ (f ⁻¹ᵁ V) x hx (f.app V s)) = g) ↔
          ∀ Q : PrimeDivisor A.X, (∃ z ∈ closure ({E.1} : Set A.X.toScheme), Q.1 ⤳ z) →
            0 ≤ ordAt g Q := by
  obtain ⟨Y, f, hcomp, hcon, hYp, hiff, p, hp, hfE, hfib⟩ :=
    PairModel.exists_contraction h1 h2 h3 h4 h6 A hA E hE hEE hKE
  have : IsProper f := hcon.1.1
  refine ⟨Y, f, hcomp, hcon, hYp, hiff, p, hp, hfE, hfib, fun g => ⟨?_, ?_⟩⟩
  · rintro ⟨V, hpV, s, hg⟩
    exact Surface.ordAt_nonneg_of_section f hfib hpV s hg
  · exact Surface.exists_section_of_ordAt_nonneg f hcon.2 hfib

end MinimalModel
