/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.MonoidAlgebraAway

/-!
# The homogeneous localization of a graded monoid algebra at a singular vertex

Let `M` be a commutative additive monoid with a degree `deg : M →+ ℕ`, and let `k[M]` have the grading by `deg`. Let `s` be an element of degree one, and let `π : M →+ N` be an additive map with `π s = 0`, with a section `ℓ : N → M`. The section need not be additive. Let the degree and `π` together be injective on `M`. Then the degree zero part `k[M]_(s)` of the localization at `s` is the monoid algebra `k[N]` (`AddMonoidAlgebra.AwayMonoidChart.awayEquiv`).

This is the chart of a projective toric variety at a vertex `s` of the polytope that need not be smooth: `N` is the monoid of the lattice points in the cone of the polytope at `s`. The charts of `MinimalModel/ForMathlib/MonoidAlgebraAway.lean` are the case where `N` is free.

The map `k[M]_(s) → k[N]` sends `a / sⁿ` to the image of `a` under `π`. It is injective, because `π` is injective on each graded part. It is surjective, because the element `ℓ n / s^(deg (ℓ n))` goes to `n`.

This is a general fact that is not in Mathlib. It can go upstream.
-/

universe u v w

open HomogeneousLocalization

noncomputable section

namespace AddMonoidAlgebra

variable {k : Type u} [Field k] {M : Type v} [AddCommMonoid M] {deg : M →+ ℕ}

/-- The data of an affine chart of `Proj k[M]` at a vertex: an element `s` of degree one, and an additive map `π : M →+ N` with `π s = 0` and a section `ℓ` (a map, not necessarily additive), such that the degree and `π` are injective on `M`. -/
structure AwayMonoidChart (deg : M →+ ℕ) (N : Type w) [AddCommMonoid N] where
  /-- The element at which the chart localizes. -/
  s : M
  /-- The map to the monoid of the chart. -/
  π : M →+ N
  /-- A section of `π`. It need not be additive. -/
  ℓ : N → M
  deg_s : deg s = 1
  π_s : π s = 0
  π_ℓ : ∀ n, π (ℓ n) = n
  inj : ∀ a b, deg a = deg b → π a = π b → a = b

namespace AwayMonoidChart

variable {N : Type w} [AddCommMonoid N] (c : AwayMonoidChart deg N)

/-- The map `k[M] → k[N]` induced by `π`. -/
def dehomogenize : k[M] →+* k[N] :=
  mapDomainRingHom k c.π

theorem dehomogenize_single (m : M) (a : k) : c.dehomogenize (single m a) = single (c.π m) a := by
  simp [dehomogenize, mapDomain_single]

theorem dehomogenize_s : c.dehomogenize (single c.s (1 : k)) = 1 := by
  rw [dehomogenize_single, c.π_s]
  rfl

/-- The map `dehomogenize` is injective on each graded part. -/
theorem eq_zero_of_dehomogenize_eq_zero {n : ℕ} {a : k[M]} (ha : a ∈ gradeBy k deg n)
    (h : c.dehomogenize a = 0) : a = 0 := by
  have hinj : Set.InjOn c.π (deg ⁻¹' {n}) := fun x hx y hy hxy =>
    c.inj x y (hx.trans hy.symm) hxy
  have h0 : (0 : k[M]).coeff = 0 := rfl
  have h' : Finsupp.mapDomain c.π a.coeff = Finsupp.mapDomain c.π (0 : k[M]).coeff := by
    rw [h0, Finsupp.mapDomain_zero]
    exact congrArg AddMonoidAlgebra.coeff h
  have := Finsupp.mapDomain_injOn _ hinj (fun x hx => ha x hx)
    (fun x hx => absurd hx (by simp)) h'
  ext m
  rw [this]

/-- The element `s` has degree one. -/
theorem single_s_mem : single c.s (1 : k) ∈ gradeBy k deg 1 :=
  single_mem_gradeBy_of_eq deg c.deg_s 1

/-- The map `k[M]_(s) → k[N]` that sends `a / sⁿ` to the image of `a` under `dehomogenize`. -/
def awayTo : Away (gradeBy k deg) (single c.s (1 : k)) →+* k[N] :=
  (Localization.awayLift c.dehomogenize (single c.s 1)
    (by rw [dehomogenize_s]; exact isUnit_one)).comp
    (algebraMap (Away (gradeBy k deg) (single c.s (1 : k))) (Localization.Away (single c.s 1)))

theorem awayTo_mk (n : ℕ) (a : k[M]) (ha : a ∈ gradeBy k deg (n • 1)) :
    c.awayTo (Away.mk (gradeBy k deg) c.single_s_mem n a ha) = c.dehomogenize a := by
  simp only [awayTo, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    Away.val_mk]
  rw [Localization.awayLift_mk c.dehomogenize (single c.s 1) a 1
    (by rw [dehomogenize_s, one_mul]) n, one_pow, mul_one]

/-- The element `ℓ n / s^(deg (ℓ n))` of the chart. -/
def awayMono (n : N) (a : k) : Away (gradeBy k deg) (single c.s (1 : k)) :=
  Away.mk (gradeBy k deg) c.single_s_mem (deg (c.ℓ n)) (single (c.ℓ n) a)
    (single_mem_gradeBy_of_eq deg (by rw [smul_eq_mul, mul_one]) a)

theorem awayTo_awayMono (n : N) (a : k) : c.awayTo (c.awayMono n a) = single n a := by
  rw [awayMono, awayTo_mk, dehomogenize_single, c.π_ℓ]

/-- The map `awayTo` is injective. -/
theorem awayTo_injective : Function.Injective (c.awayTo (k := k)) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (gradeBy k deg) c.single_s_mem x
  rw [awayTo_mk] at hx
  obtain rfl := c.eq_zero_of_dehomogenize_eq_zero ha hx
  apply val_injective
  rw [Away.val_mk, Localization.mk_zero, val_zero]

/-- The map `awayTo` is surjective. -/
theorem awayTo_surjective : Function.Surjective (c.awayTo (k := k)) := by
  intro y
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨x', rfl⟩ := hb
    exact ⟨x + x', map_add _ _ _⟩
  | single n a => exact ⟨c.awayMono n a, c.awayTo_awayMono n a⟩

/-- The ring `k[M]_(s)` of the chart is the monoid algebra `k[N]`. -/
def awayEquiv : Away (gradeBy k deg) (single c.s (1 : k)) ≃+* k[N] :=
  RingEquiv.ofBijective c.awayTo ⟨c.awayTo_injective, c.awayTo_surjective⟩

theorem awayEquiv_apply (x : Away (gradeBy k deg) (single c.s (1 : k))) :
    c.awayEquiv x = c.awayTo x :=
  rfl

/-- The inverse of `awayEquiv` sends `n` to `ℓ n / s^(deg (ℓ n))`. -/
theorem awayEquiv_symm_single (n : N) (a : k) : c.awayEquiv.symm (single n a) = c.awayMono n a := by
  rw [RingEquiv.symm_apply_eq, awayEquiv_apply, awayTo_awayMono]

end AwayMonoidChart

/-! ## Graded maps of monoid algebras -/

/-- A map of monoids that keeps the degree gives a graded map of the monoid algebras. -/
def gradedMapDomain {N : Type w} [AddCommMonoid N] {degN : M →+ ℕ} {degN' : N →+ ℕ} (f : M →+ N)
    (hf : ∀ m, degN' (f m) = degN m) : gradeBy k degN →+*ᵍ gradeBy k degN' where
  toRingHom := mapDomainRingHom k f
  map_mem {i x} hx m hm := by
    classical
    obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hm)
    rw [hf]
    exact hx m' hm'

theorem gradedMapDomain_single {N : Type w} [AddCommMonoid N] {degN : M →+ ℕ} {degN' : N →+ ℕ}
    (f : M →+ N) (hf : ∀ m, degN' (f m) = degN m) (m : M) (a : k) :
    gradedMapDomain f hf (single m a) = single (f m) a := by
  change mapDomainRingHom k f (single m a) = _
  simp [mapDomain_single]

end AddMonoidAlgebra
