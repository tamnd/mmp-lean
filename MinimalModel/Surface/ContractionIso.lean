/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.ContractedPoint
import MinimalModel.Surface.CurveContraction

/-!
# The contraction is an isomorphism off the contracted point

Let `f : X → Y` be a proper morphism from a normal surface with `f_* 𝒪_X = 𝒪_Y`. Assume that `f` contracts a curve `E` to a closed point `p` and contracts no other curve. This file shows that `f` is an isomorphism over `Y \ {p}`. This is the part of step 3 of the proof of Castelnuovo's theorem (Hartshorne, Algebraic Geometry, Theorem V.5.7) that needs no local algebra at `p`.

* Each point of a fibre of `f` over a closed point `y ≠ p` is a closed point (`MinimalModel.Surface.isClosed_singleton_of_map_eq`). A curve in the fibre would be a contracted curve other than `E`, and the generic point is not in the fibre since it specializes to `E`.
* So the fibre over `y` is finite (`MinimalModel.Surface.finite_preimage_singleton`): it is a closed subset of a noetherian space whose irreducible components have closed generic points.
* So `f` is quasi-finite at each point that does not map to `p` (`MinimalModel.Surface.quasiFiniteAt_of_map_ne`). For a closed point this follows from the finite fibre. Each other point specializes to a closed point that does not map to `p`, and the quasi-finite locus is open.
* So `f` is finite over `Y \ {p}`, since it is proper there, hence affine. An affine morphism `g` with `g_* 𝒪 = 𝒪` is an isomorphism, by a check on an affine cover (`MinimalModel.Surface.isIso_morphismRestrict_compl`).
* With the contraction of step D3, `Y` is a surface and `f` contracts `E` in the sense of `MinimalModel.Surface.IsCurveContraction`. If the maximal ideal of the local ring of `Y` at `p` has two generators, then H1 makes `Y` smooth (`MinimalModel.PairModel.exists_contraction_isIso`).

This is a part of steps D5 and D6 of milestone S5 that needs no new hypothesis.
-/

universe u

open AlgebraicGeometry CategoryTheory Order Topology

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

namespace Surface

variable {Y : Scheme.{u}} (f : X.toScheme ⟶ Y)

/-- Let `f` be a morphism from a normal surface that contracts no curve other than `E`. Then each point of the fibre of `f` over a closed point `y` other than `f(E)` is a closed point. -/
theorem isClosed_singleton_of_map_eq (hX : X.dim = 2) {E : Curve X}
    (hiff : ∀ C : Curve X, IsContracted f C → C = E) {y : Y} (hy : IsClosed ({y} : Set Y))
    (hEy : f.base E.1 ≠ y) {z : X.toScheme} (hz : f.base z = y) :
    IsClosed ({z} : Set X.toScheme) := by
  have hsum : height z + coheight z = 2 := by
    have h := X.height_add_coheight z
    rw [hX] at h
    exact_mod_cast h
  have hh : height z ≠ ⊤ := fun h => by simp [h] at hsum
  have hc : coheight z ≠ ⊤ := fun h => by simp [h] at hsum
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hh
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hc
  have hnm : n + m = 2 := by
    rw [← hn, ← hm] at hsum
    exact_mod_cast hsum
  have hn2 : n ≤ 2 := by omega
  interval_cases n
  · rw [Scheme.isClosed_singleton_iff_height_eq_zero]
    simpa using hn.symm
  · have hz1 : height z = 1 := by simpa using hn.symm
    have hC : IsContracted f ⟨z, hz1⟩ := by
      change IsClosed {f.base z}
      rw [hz]
      exact hy
    have hzE : z = E.1 := congrArg Subtype.val (hiff _ hC)
    exact absurd (hzE ▸ hz) hEy
  · have hm0 : m = 0 := by omega
    subst hm0
    have hmax : IsMax z := coheight_eq_zero.mp (by simpa using hm.symm)
    have h1 : z ⤳ genericPoint X.toScheme := hmax (genericPoint_specializes z)
    have h2 : f.base z ⤳ f.base E.1 :=
      (h1.trans (genericPoint_specializes E.1)).map f.continuous
    rw [hz] at h2
    exact absurd (h2.mem_closed hy (Set.mem_singleton y)) hEy

/-- Let `f` be a morphism from a normal surface that contracts no curve other than `E`. Then the fibre of `f` over a closed point other than `f(E)` is finite. -/
theorem finite_preimage_singleton (hX : X.dim = 2) {E : Curve X}
    (hiff : ∀ C : Curve X, IsContracted f C → C = E) {y : Y} (hy : IsClosed ({y} : Set Y))
    (hEy : f.base E.1 ≠ y) : (f.base ⁻¹' {y}).Finite := by
  have : IsNoetherian X.toScheme :=
    { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }
  obtain ⟨S, hSf, hSc, hSi, hS⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible (hy.preimage f.continuous)
  rw [hS]
  refine hSf.sUnion fun t ht => ?_
  obtain ⟨x, hx⟩ := QuasiSober.sober (hSi t ht) (hSc t ht)
  have hxy : f.base x = y := by
    have hmem : x ∈ ⋃₀ S := Set.mem_sUnion_of_mem hx.mem ht
    rw [← hS] at hmem
    exact hmem
  have hcl := isClosed_singleton_of_map_eq f hX hiff hy hEy hxy
  have htx : t = {x} := by
    rw [← (hx : closure {x} = t), hcl.closure_eq]
  rw [htx]
  exact Set.finite_singleton x

/-- Let `f` be a proper morphism from a normal surface that maps a curve `E` to a closed point `p` and contracts no other curve. Then `f` is quasi-finite at each point that does not map to `p`. -/
theorem quasiFiniteAt_of_map_ne [IsProper f] (hX : X.dim = 2) {E : Curve X}
    (hiff : ∀ C : Curve X, IsContracted f C → C = E) {p : Y} (hp : IsClosed ({p} : Set Y))
    (hfE : f.base E.1 = p) {x : X.toScheme} (hx : f.base x ≠ p) : f.QuasiFiniteAt x := by
  have : JacobsonSpace X.toScheme := LocallyOfFiniteType.jacobsonSpace X.str
  have hZ : IsLocallyClosed (closure {x} ∩ (f.base ⁻¹' {p})ᶜ) :=
    isClosed_closure.isLocallyClosed.inter
      (hp.preimage f.continuous).isOpen_compl.isLocallyClosed
  obtain ⟨x', ⟨hx'x, hx'p⟩, hx'⟩ :=
    nonempty_inter_closedPoints (Z := closure {x} ∩ (f.base ⁻¹' {p})ᶜ) ⟨x, subset_closure (Set.mem_singleton x), hx⟩ hZ
  have hx'cl : IsClosed ({x'} : Set X.toScheme) := hx'
  have hy' : IsClosed ({f.base x'} : Set Y) := by
    simpa using f.isClosedMap _ hx'cl
  have hEy' : f.base E.1 ≠ f.base x' := by
    rw [hfE]
    exact Ne.symm hx'p
  have hfin := finite_preimage_singleton f hX hiff hy' hEy'
  have hq : f.QuasiFiniteAt x' := by
    have : Finite (f.fiber (f.base x')) :=
      (f.fiberHomeo (f.base x')).finite_iff.mpr hfin.to_subtype
    exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)
  have hmem : x' ∈ f.quasiFiniteLocus := Scheme.Hom.mem_quasiFiniteLocus.mpr hq
  exact Scheme.Hom.mem_quasiFiniteLocus.mp
    ((specializes_iff_mem_closure.mpr hx'x).mem_open f.quasiFiniteLocus.isOpen hmem)

/-- Let `f` be a proper morphism from a normal surface with `f_* 𝒪_X = 𝒪_Y`. Assume that `f` maps a curve `E` to a closed point `p` and contracts no other curve. Then `f` is an isomorphism over `Y \ {p}`. -/
theorem isIso_morphismRestrict_compl [IsProper f] (hX : X.dim = 2)
    (hf : ∀ U : Y.Opens, IsIso (f.app U)) {E : Curve X}
    (hiff : ∀ C : Curve X, IsContracted f C → C = E) {p : Y} (hp : IsClosed ({p} : Set Y))
    (hfE : f.base E.1 = p) : IsIso (f ∣_ ⟨{p}ᶜ, hp.isOpen_compl⟩) := by
  let U : Y.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩
  change IsIso (f ∣_ U)
  have : LocallyQuasiFinite (f ∣_ U) := by
    rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
    ext x
    have hx : f.base ((f ⁻¹ᵁ U).ι x) ≠ p := by
      change f.base x.1 ≠ p
      simpa [U] using x.2
    have := quasiFiniteAt_of_map_ne f hX hiff hp hfE hx
    rw [← Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion, ← morphismRestrict_ι,
      Scheme.Hom.quasiFiniteAt_comp_iff] at this
    simpa
  have : IsFinite (f ∣_ U) := .of_isProper_of_locallyQuasiFinite _
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _)
    fun y => ?_
  obtain ⟨V, hV, hy⟩ := Scheme.exists_isAffineOpen_mem _ y
  refine ⟨V, hy, (isIso_morphismRestrict_iff_isIso_app _ hV).mpr ?_⟩
  have h2 : ∀ {A B : X.toScheme.Opens} (h : A = B),
      IsIso (X.toScheme.presheaf.map (eqToHom h).op) := by
    rintro A B rfl
    simp only [eqToHom_refl, op_id]
    infer_instance
  rw [morphismRestrict_app]
  exact IsIso.comp_isIso' (hf _) (h2 _)

end Surface

/-- A normal variety that is smooth at each point is smooth. -/
theorem NormalVariety.isSmooth_of_forall_isSmoothAt {Y : NormalVariety k}
    (h : ∀ y : Y.toScheme, Y.IsSmoothAt y) : Y.IsSmooth := by
  choose U hU hS using h
  change Smooth Y.str
  have : IsZariskiLocalAtSource @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  exact IsZariskiLocalAtSource.of_iSup_eq_top U
    (top_le_iff.mp fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hU y⟩) hS

/-- Castelnuovo's contraction off the contracted point (Hartshorne, Algebraic Geometry, proof of Theorem V.5.7). Let `A` be a pair model over an algebraically closed field `k` of characteristic zero that is a smooth surface, with the hypotheses H1, H2, H3, H4 and H6. Let `E` be a prime divisor of `A` with `E² = -1` and `K · E = -1`. Then there is a contraction `f : X → Y` onto a normal projective surface that contracts `E` and no other curve. It maps `E` to a closed point `p` whose fibre is the closure of `E`, and it is an isomorphism over `Y \ {p}`. If the maximal ideal of the local ring of `Y` at `p` has two generators, then `Y` is smooth. -/
theorem PairModel.exists_contraction_isIso [IsAlgClosed k] [CharZero k]
    (h1 : RegularSurfacePoints k) (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k)
    (h4 : FreeContraction k) (h6 : IntersectionNumberBasics k) (A : PairModel k)
    (hA : A.IsSmoothSurface) (E : PrimeDivisor A.X) (hE : height E.1 = 1)
    (hEE : A.I.dot (Divisor.toReal (Finsupp.single E 1)) ⟨E.1, hE⟩ = -1)
    (hKE : A.I.dot A.P.KΔ ⟨E.1, hE⟩ = -1) :
    ∃ (Y : NormalVariety k) (f : A.X.toScheme ⟶ Y.toScheme) (p : Y.toScheme),
      Surface.IsCurveContraction f E p ∧ IsContraction f ∧ IsProjective Y ∧
      (∀ C : Curve A.X, IsContracted f C ↔ C = ⟨E.1, hE⟩) ∧
      ((∃ u v : Y.toScheme.presheaf.stalk p,
        IsLocalRing.maximalIdeal (Y.toScheme.presheaf.stalk p) = Ideal.span {u, v}) →
          Y.IsSmooth) := by
  obtain ⟨Y, f, hcomp, hcon, hYp, hiff, p, hp, hfE, hfib⟩ :=
    PairModel.exists_contraction h1 h2 h3 h4 h6 A hA E hE hEE hKE
  obtain ⟨hS, hX, -⟩ := hA
  have : IsProper f := hcon.1.1
  let U : Y.toScheme.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩
  have hiso : IsIso (f ∣_ U) :=
    Surface.isIso_morphismRestrict_compl f hX hcon.2 (E := ⟨E.1, hE⟩)
      (fun C hC => (hiff C).mp hC) hp hfE
  have hne : f.base (genericPoint A.X.toScheme) ≠ p := by
    intro h
    have hmem : genericPoint A.X.toScheme ∈ closure ({E.1} : Set A.X.toScheme) := by
      rw [← hfib]
      exact h
    have heq : E.1 = genericPoint A.X.toScheme :=
      ((specializes_iff_mem_closure.mpr hmem).antisymm (genericPoint_specializes E.1)).eq
    have hc : coheight E.1 = 0 := coheight_eq_zero.mpr fun z _ => by
      rw [heq]
      exact genericPoint_specializes z
    have hc1 := (NormalVariety.coheight_eq_one_iff_height_eq_one hX).mpr hE
    rw [hc] at hc1
    exact zero_ne_one hc1
  have hdim : Y.dim = 2 := by
    rw [← hX]
    exact (NormalVariety.dim_eq_of_isBirationalHom A.X f ⟨U, ⟨_, hne⟩, hiso⟩).symm
  refine ⟨Y, f, p, ⟨hX, hdim, hcomp, this, hp, hfE, hfib, hiso⟩, hcon, hYp, hiff, ?_⟩
  rintro ⟨u, v, huv⟩
  have : Smooth A.X.str := hS
  have hU : Smooth (U.ι ≫ Y.str) := by
    have heq : U.ι ≫ Y.str = inv (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι ≫ A.X.str := by
      rw [← hcomp, ← Category.assoc (f ⁻¹ᵁ U).ι, ← morphismRestrict_ι, Category.assoc,
        IsIso.inv_hom_id_assoc]
    rw [heq]
    infer_instance
  obtain ⟨-, hY2⟩ := h1 Y hdim
  refine NormalVariety.isSmooth_of_forall_isSmoothAt fun y => ?_
  by_cases hyp : y = p
  · subst hyp
    exact hY2 y hp u v huv
  · exact ⟨U, hyp, hU⟩

end MinimalModel
