/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Topology.JacobsonSpace
import MinimalModel.ForMathlib.HeightCoheight

/-!
# Height plus coheight on an integral scheme of finite type over a field

Let `X` be an integral scheme, locally of finite type over a field `k`. This file shows that the points of `X` satisfy `height x + coheight x = dim X` in the specialization order, and that `dim X` is a natural number (`AlgebraicGeometry.height_add_coheight_eq_topologicalKrullDim`, `AlgebraicGeometry.exists_topologicalKrullDim_eq_natCast`). Each nonempty open subscheme of `X` has the same dimension as `X` (`AlgebraicGeometry.topologicalKrullDim_eq_of_isOpenImmersion`).

In the specialization order of a scheme the generic point is the largest point. The height of `x` is the dimension of the closure of `x`, and the coheight of `x` is the dimension of the stalk at `x`.

The proof works on the affine opens. On `Spec A`, for a domain `A` of finite type over `k`, the statement is `PrimeSpectrum.height_add_coheight_of_finiteType` (step A1a). The coheight of a point does not change on an open subscheme. The dimension of `A` is the coheight of a closed point of `X` in `Spec A`, and `X` is a Jacobson space, so two nonempty affine opens share a closed point of `X` and have the same dimension. A chain of points below `x` lies in each open set that contains its smallest point, which bounds the height of `x` in `X` by its height in an affine open.

These are general facts that are not in Mathlib. They can go upstream.
-/

universe u

open CategoryTheory Order Topology TopologicalSpace

namespace AlgebraicGeometry

section Order

variable {X Y : Scheme.{u}}

/-- An open immersion preserves and reflects the specialization order. -/
theorem Scheme.Hom.le_iff_of_isOpenImmersion (g : Y ⟶ X) [IsOpenImmersion g] {a b : Y} :
    g a ≤ g b ↔ a ≤ b :=
  g.isOpenEmbedding.isInducing.specializes_iff

/-- An open immersion preserves and reflects the strict specialization order. -/
theorem Scheme.Hom.lt_iff_of_isOpenImmersion (g : Y ⟶ X) [IsOpenImmersion g] {a b : Y} :
    g a < g b ↔ a < b := by
  simp only [lt_iff_le_not_ge, g.le_iff_of_isOpenImmersion]

/-- An open immersion is strictly monotone in the specialization order. -/
theorem Scheme.Hom.strictMono_of_isOpenImmersion (g : Y ⟶ X) [IsOpenImmersion g] :
    StrictMono g := fun _ _ h => g.lt_iff_of_isOpenImmersion.2 h

/-- A point of a scheme is closed exactly when it is minimal in the specialization order, that is when its height is zero. -/
theorem Scheme.isClosed_singleton_iff_height_eq_zero {x : X} :
    IsClosed ({x} : Set X) ↔ height x = 0 := by
  rw [height_eq_zero]
  constructor
  · intro hx b (hb : x ⤳ b)
    have : b ∈ closure ({x} : Set X) := specializes_iff_mem_closure.mp hb
    rw [hx.closure_eq, Set.mem_singleton_iff] at this
    exact this ▸ le_rfl
  · intro hx
    refine closure_subset_iff_isClosed.mp fun b hb => ?_
    have hxb : x ⤳ b := specializes_iff_mem_closure.mpr hb
    exact Set.mem_singleton_iff.mpr (hxb.antisymm (hx (show b ≤ x from hxb))).eq.symm

/-- The Krull dimension of a scheme is the Krull dimension of its points in the specialization order. -/
theorem Scheme.topologicalKrullDim_eq_krullDim (X : Scheme.{u}) :
    topologicalKrullDim X = krullDim X :=
  @krullDim_eq_of_orderIso _ _ _ (specializationOrder X).toPreorder irreducibleSetEquivPoints

end Order

/-- On `Spec A`, for a domain `A` of finite type over a field `k`, the height and the coheight of a point add up to the dimension of `A`. -/
theorem height_add_coheight_spec (k : Type u) [Field k] (R : CommRingCat.{u}) [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] (y : Spec R) :
    ((height y + coheight y : ℕ∞) : WithBot ℕ∞) = ringKrullDim R := by
  have h := PrimeSpectrum.height_add_coheight_of_finiteType (k := k)
    (OrderDual.ofDual (specOrderIsoPrimeSpectrum R y))
  rw [← height_orderIso (specOrderIsoPrimeSpectrum R) y,
    ← coheight_orderIso (specOrderIsoPrimeSpectrum R) y, ← coheight_ofDual, ← height_ofDual,
    add_comm]
  exact h

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))

/-- The map from `k` to the sections of a scheme `X` over `k` on an open set `V`. -/
noncomputable def Scheme.Hom.toΓOver (V : X.Opens) : k →+* Γ(X, V) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ V (by simp)).hom

/-- If `X` is locally of finite type over `k`, then the sections of `X` on an affine open set are a `k`-algebra of finite type. -/
theorem Scheme.Hom.finiteType_toΓOver [LocallyOfFiniteType f] {V : X.Opens}
    (hV : IsAffineOpen V) : (f.toΓOver V).FiniteType := by
  have h1 : (f.appLE ⊤ V (by simp)).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType f inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ _
  have h2 : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).FiniteType :=
    RingHom.FiniteType.of_surjective _ fun a =>
      ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom a, by simp⟩
  exact h1.comp h2

/-- The point of `Spec Γ(X, V)` that corresponds to a point of an affine open set `V`. It is `IsAffineOpen.primeIdealOf`, seen as a point of the scheme `Spec Γ(X, V)`, so that it carries the specialization order of the scheme rather than the inclusion order of prime ideals. -/
noncomputable def IsAffineOpen.specPoint {Z : Scheme.{u}} {V : Z.Opens} (hV : IsAffineOpen V) (x : V) :
    Spec Γ(Z, V) :=
  hV.primeIdealOf x

@[simp]
theorem IsAffineOpen.fromSpec_specPoint {Z : Scheme.{u}} {V : Z.Opens} (hV : IsAffineOpen V)
    (x : V) : hV.fromSpec (hV.specPoint x) = x.1 :=
  hV.fromSpec_primeIdealOf x

variable [LocallyOfFiniteType f] [IsIntegral X]

include f in
/-- On an affine open set `V`, the height of a point of `V` in `Spec Γ(X, V)` and its coheight in `X` add up to the dimension of `Γ(X, V)`. -/
theorem height_specPoint_add_coheight {V : X.Opens} (hV : IsAffineOpen V) (x : V) :
    ((height (hV.specPoint x) + coheight x.1 : ℕ∞) : WithBot ℕ∞) = ringKrullDim Γ(X, V) := by
  have : Nonempty V := ⟨x⟩
  let := (f.toΓOver V).toAlgebra
  have : Algebra.FiniteType k Γ(X, V) := f.finiteType_toΓOver hV
  rw [← hV.fromSpec_specPoint x, coheight_eq_of_isOpenImmersion]
  exact height_add_coheight_spec k _ _

omit [IsIntegral X] in
include f in
/-- The dimension of the sections on a nonempty affine open set is a natural number. -/
theorem exists_ringKrullDim_eq_natCast {V : X.Opens} (hV : IsAffineOpen V) [Nonempty V] :
    ∃ n : ℕ, ringKrullDim Γ(X, V) = n := by
  let := (f.toΓOver V).toAlgebra
  have : Algebra.FiniteType k Γ(X, V) := f.finiteType_toΓOver hV
  exact Algebra.exists_ringKrullDim_eq_natCast k _

include f in
/-- The dimension of the sections on an affine open set `V` is the coheight of each closed point of `X` in `V`. -/
theorem ringKrullDim_eq_coheight_of_isClosed {V : X.Opens} (hV : IsAffineOpen V) {m : X}
    (hm : m ∈ V) (hc : IsClosed ({m} : Set X)) : ringKrullDim Γ(X, V) = coheight m := by
  have h := height_specPoint_add_coheight f hV ⟨m, hm⟩
  have h0 : height (hV.specPoint ⟨m, hm⟩) = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    have := height_le_height_apply_of_strictMono _ hV.fromSpec.strictMono_of_isOpenImmersion
      (hV.specPoint ⟨m, hm⟩)
    rwa [hV.fromSpec_specPoint, Scheme.isClosed_singleton_iff_height_eq_zero.mp hc] at this
  rw [← h, h0, zero_add]

omit [IsIntegral X] in
include f in
/-- A closed point of `X` in a nonempty open set. -/
theorem exists_isClosed_singleton_mem {V : Set X} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ m ∈ V, IsClosed ({m} : Set X) := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨m, hmV, hm⟩ := nonempty_inter_closedPoints hne hV.isLocallyClosed
  exact ⟨m, hmV, hm⟩

include f in
/-- Two nonempty affine open sets have sections of the same dimension. -/
theorem ringKrullDim_eq_of_isAffineOpen {V W : X.Opens} (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) (hVne : (V : Set X).Nonempty) (hWne : (W : Set X).Nonempty) :
    ringKrullDim Γ(X, V) = ringKrullDim Γ(X, W) := by
  obtain ⟨m, ⟨hmV, hmW⟩, hm⟩ := exists_isClosed_singleton_mem f (V.2.inter W.2)
    (nonempty_preirreducible_inter V.2 W.2 hVne hWne)
  rw [ringKrullDim_eq_coheight_of_isClosed f hV hmV hm,
    ringKrullDim_eq_coheight_of_isClosed f hW hmW hm]

/-- Each point lies in an affine open set. -/
theorem Scheme.exists_isAffineOpen_mem (X : Scheme.{u}) (x : X) :
    ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V := by
  obtain ⟨V, hV, hx, -⟩ :=
    Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (show x ∈ (⊤ : X.Opens) from trivial)
  exact ⟨V, hV, hx⟩

include f in
/-- The height of a point of an affine open set `V` does not depend on `V`. -/
theorem height_specPoint_eq {V W : X.Opens} (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    {x : X} (hxV : x ∈ V) (hxW : x ∈ W) :
    height (hV.specPoint ⟨x, hxV⟩) = height (hW.specPoint ⟨x, hxW⟩) := by
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  obtain ⟨n, hn⟩ := exists_ringKrullDim_eq_natCast f hV
  have hV' := height_specPoint_add_coheight f hV ⟨x, hxV⟩
  have hW' := height_specPoint_add_coheight f hW ⟨x, hxW⟩
  rw [ringKrullDim_eq_of_isAffineOpen f hW hV ⟨x, hxW⟩ ⟨x, hxV⟩, hn] at hW'
  rw [hn] at hV'
  have hV'' : height (hV.specPoint ⟨x, hxV⟩) + coheight x = n := by exact_mod_cast hV'
  have hW'' : height (hW.specPoint ⟨x, hxW⟩) + coheight x = n := by exact_mod_cast hW'
  have hc : coheight x ≠ ⊤ := fun h => by simp [h] at hV''
  exact WithTop.add_right_cancel hc (hV''.trans hW''.symm)

include f in
/-- The height of a point of `X` is its height in each affine open set that contains it. -/
theorem height_eq_height_specPoint {V : X.Opens} (hV : IsAffineOpen V) {x : X}
    (hx : x ∈ V) : height x = height (hV.specPoint ⟨x, hx⟩) := by
  refine le_antisymm (height_le fun p hp => ?_) ?_
  · subst hp
    obtain ⟨W, hW, hhead⟩ := X.exists_isAffineOpen_mem p.head
    have hmem : ∀ i, p i ∈ W := fun i =>
      (show p 0 ≤ p i from p.monotone (Fin.zero_le i)).mem_open W.2 hhead
    let q : LTSeries (Spec Γ(X, W)) :=
      ⟨p.length, fun i => hW.specPoint ⟨p i, hmem i⟩, fun i => by
        change (hW.specPoint ⟨p i.castSucc, hmem _⟩ : Spec Γ(X, W)) <
          hW.specPoint ⟨p i.succ, hmem _⟩
        rw [← hW.fromSpec.lt_iff_of_isOpenImmersion, hW.fromSpec_specPoint,
          hW.fromSpec_specPoint]
        exact p.step i⟩
    calc (p.length : ℕ∞) = q.length := rfl
      _ ≤ height q.last := length_le_height_last
      _ = height (hV.specPoint ⟨p.last, hx⟩) :=
        height_specPoint_eq f hW hV (hmem (Fin.last _)) hx
  · have := height_le_height_apply_of_strictMono _ hV.fromSpec.strictMono_of_isOpenImmersion
      (hV.specPoint ⟨x, hx⟩)
    rwa [hV.fromSpec_specPoint] at this

include f in
/-- The dimension of the sections on an affine open set `V` is the height plus the coheight of each point of `V`. -/
theorem height_add_coheight_eq_ringKrullDim {V : X.Opens} (hV : IsAffineOpen V) {x : X}
    (hx : x ∈ V) : ((height x + coheight x : ℕ∞) : WithBot ℕ∞) = ringKrullDim Γ(X, V) := by
  rw [height_eq_height_specPoint f hV hx]
  exact height_specPoint_add_coheight f hV ⟨x, hx⟩

include f in
/-- On an integral scheme `X` that is locally of finite type over a field, there is a natural number `n` with `height x + coheight x = n` for each point `x`. -/
theorem exists_height_add_coheight_eq :
    ∃ n : ℕ, ∀ x : X, height x + coheight x = n := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨V₀, hV₀, hx₀⟩ := X.exists_isAffineOpen_mem x₀
  have : Nonempty V₀ := ⟨⟨x₀, hx₀⟩⟩
  obtain ⟨n, hn⟩ := exists_ringKrullDim_eq_natCast f hV₀
  refine ⟨n, fun x => ?_⟩
  obtain ⟨V, hV, hx⟩ := X.exists_isAffineOpen_mem x
  have h := height_add_coheight_eq_ringKrullDim f hV hx
  rw [ringKrullDim_eq_of_isAffineOpen f hV hV₀ ⟨x, hx⟩ ⟨x₀, hx₀⟩, hn] at h
  exact_mod_cast h

include f in
/-- The Krull dimension of an integral scheme that is locally of finite type over a field is a natural number. -/
theorem exists_topologicalKrullDim_eq_natCast :
    ∃ n : ℕ, topologicalKrullDim X = n ∧ ∀ x : X, height x + coheight x = n := by
  obtain ⟨n, hn⟩ := exists_height_add_coheight_eq f
  refine ⟨n, ?_, hn⟩
  rw [Scheme.topologicalKrullDim_eq_krullDim, krullDim_eq_iSup_height_add_coheight_of_nonempty]
  simp [hn]

include f in
/-- On an integral scheme that is locally of finite type over a field, the height and the coheight of each point add up to the dimension. -/
theorem height_add_coheight_eq_topologicalKrullDim (x : X) :
    ((height x + coheight x : ℕ∞) : WithBot ℕ∞) = topologicalKrullDim X := by
  obtain ⟨n, hn, h⟩ := exists_topologicalKrullDim_eq_natCast f
  rw [hn, h x]
  rfl

include f in
/-- The dimension of an integral scheme that is locally of finite type over a field is the coheight of each closed point. -/
theorem topologicalKrullDim_eq_coheight_of_isClosed {m : X} (hm : IsClosed ({m} : Set X)) :
    topologicalKrullDim X = coheight m := by
  rw [← height_add_coheight_eq_topologicalKrullDim f m,
    Scheme.isClosed_singleton_iff_height_eq_zero.mp hm, zero_add]

include f in
/-- A nonempty open subscheme of an integral scheme `X`, locally of finite type over a field, has the dimension of `X`. -/
theorem topologicalKrullDim_eq_of_isOpenImmersion {Y : Scheme.{u}} (g : Y ⟶ X)
    [IsOpenImmersion g] [Nonempty Y] : topologicalKrullDim Y = topologicalKrullDim X := by
  have : IsIntegral Y := isIntegral_of_isOpenImmersion g
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace (g ≫ f)
  obtain ⟨m, -, hm⟩ := nonempty_inter_closedPoints (X := Y) Set.univ_nonempty
    isOpen_univ.isLocallyClosed
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hgm : IsClosed ({g m} : Set X) := by
    have : m ∈ g ⁻¹' closedPoints X := by
      rw [g.isOpenEmbedding.preimage_closedPoints]
      exact hm
    exact this
  rw [topologicalKrullDim_eq_coheight_of_isClosed (g ≫ f) hm,
    topologicalKrullDim_eq_coheight_of_isClosed f hgm, coheight_eq_of_isOpenImmersion]

end AlgebraicGeometry
