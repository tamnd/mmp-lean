/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The homogeneous localizations of a graded monoid algebra

Let `M` be a commutative additive monoid with a degree `deg : M →+ ℕ`, and let `k[M]` have the grading by `deg`. This file gives two general facts on `k[M]`.

* When `0` is the only element of degree zero, the degree zero part of `k[M]` is `k` (`AddMonoidAlgebra.gradingZeroEquiv`).
* Let `s` be an element of degree one, and let `u = (uᵢ)` be a family of additive maps `M →+ ℕ` with `uᵢ s = 0`. Let `gⱼ` be elements of degree one with `uᵢ gⱼ = 1` for `i = j` and `0` otherwise. Let the degree and the maps `uᵢ` together be injective on `M`. Then the degree zero part `k[M]_(s)` of the localization at `s` is the polynomial ring `k[Tᵢ]`, with `Tᵢ = gᵢ / s` (`AddMonoidAlgebra.AwayChart.awayEquiv`).

The second fact gives the affine charts of a projective toric variety: `M` is the monoid of the lattice points in the cone over a lattice polygon, `s` is a vertex, and the maps `uᵢ` are the distances to the two edges at `s`.

The inverse map sends `a / sⁿ` to the image of `a` under `m ↦ ∏ Tᵢ ^ (uᵢ m)`. This map is injective on each graded part, because the degree and the maps `uᵢ` are injective on `M`.

These are general facts that are not in Mathlib. They can go upstream.
-/

universe u v w

open HomogeneousLocalization

noncomputable section

namespace AddMonoidAlgebra

variable {k : Type u} [Field k] {M : Type v} [AddCommMonoid M] (deg : M →+ ℕ)

/-- An element `single m c` with `deg m = n` has degree `n`. -/
theorem single_mem_gradeBy_of_eq {m : M} {n : ℕ} (h : deg m = n) (c : k) :
    single m c ∈ gradeBy k deg n :=
  h ▸ single_mem_gradeBy _ _ _

/-! ## The degree zero part -/

section Zero

variable {deg}

/-- Let `0` be the only element of degree zero. Then an element of degree zero is a constant. -/
theorem eq_single_zero_of_mem_gradeBy_zero (h0 : ∀ m, deg m = 0 → m = 0) {a : k[M]}
    (ha : a ∈ gradeBy k deg 0) : a = single 0 (a.coeff 0) := by
  classical
  ext m
  rw [coeff_single, Finsupp.single_apply]
  split_ifs with hm
  · rw [hm]
  · by_contra hne
    exact hm (h0 m (ha m (Finsupp.mem_support_iff.mpr hne))).symm

/-- Let `0` be the only element of degree zero. Then the map from `k` to the degree zero part is bijective. -/
theorem bijective_algebraMap_gradeBy_zero (h0 : ∀ m, deg m = 0 → m = 0) :
    Function.Bijective (algebraMap k (gradeBy k deg 0)) := by
  refine ⟨fun a b h => ?_, fun p => ⟨p.1.coeff 0, ?_⟩⟩
  · have h' := congrArg (fun q : gradeBy k deg 0 => q.1.coeff 0) h
    simpa [SetLike.GradeZero.coe_algebraMap, coe_algebraMap] using h'
  · ext1
    rw [SetLike.GradeZero.coe_algebraMap, coe_algebraMap, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    exact (eq_single_zero_of_mem_gradeBy_zero h0 p.2).symm

/-- Let `0` be the only element of degree zero. Then the degree zero part is `k`. -/
def gradingZeroEquiv (h0 : ∀ m, deg m = 0 → m = 0) : k ≃+* gradeBy k deg 0 :=
  RingEquiv.ofBijective (algebraMap k (gradeBy k deg 0)) (bijective_algebraMap_gradeBy_zero h0)

end Zero

/-! ## The affine charts -/

/-- The data of an affine chart of `Proj k[M]`: an element `s` of degree one, additive maps `uᵢ` with `uᵢ s = 0`, and elements `gⱼ` of degree one with `uᵢ gⱼ = δᵢⱼ`, such that the degree and the maps `uᵢ` are injective on `M`. -/
structure AwayChart (σ : Type w) [DecidableEq σ] where
  /-- The element at which the chart localizes. -/
  s : M
  /-- The coordinates of the chart, as additive maps on `M`. -/
  u : σ → M →+ ℕ
  /-- The elements `gᵢ` with `gᵢ / s = Tᵢ`. -/
  g : σ → M
  deg_s : deg s = 1
  u_s : ∀ i, u i s = 0
  deg_g : ∀ i, deg (g i) = 1
  u_g : ∀ i j, u i (g j) = if i = j then 1 else 0
  inj : ∀ a b, deg a = deg b → (∀ i, u i a = u i b) → a = b

namespace AwayChart

variable {deg} {σ : Type w} [Fintype σ] [DecidableEq σ] (c : AwayChart deg σ)

/-- The additive map `m ↦ ∑ uᵢ(m) eᵢ` to the exponents of the polynomial ring. -/
def expMap : M →+ (σ →₀ ℕ) :=
  ∑ i, (Finsupp.singleAddHom i).comp (c.u i)

theorem expMap_apply (m : M) (i : σ) : c.expMap m i = c.u i m := by
  simp [expMap, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem expMap_s : c.expMap c.s = 0 := by
  ext i
  rw [expMap_apply, c.u_s, Finsupp.coe_zero, Pi.zero_apply]

theorem expMap_g (j : σ) : c.expMap (c.g j) = Finsupp.single j 1 := by
  ext i
  rw [expMap_apply, c.u_g, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- The map `k[M] → k[Tᵢ]` that sends `m` to `∏ Tᵢ ^ (uᵢ m)`. -/
def dehomogenize : k[M] →+* MvPolynomial σ k :=
  mapDomainRingHom k c.expMap

theorem dehomogenize_single (m : M) (a : k) :
    c.dehomogenize (single m a) = MvPolynomial.monomial (c.expMap m) a := by
  simp [dehomogenize, mapDomain_single, MvPolynomial.monomial]

theorem dehomogenize_s : c.dehomogenize (single c.s (1 : k)) = 1 := by
  rw [dehomogenize_single, expMap_s]
  rfl

/-- The map `dehomogenize` is injective on each graded part. -/
theorem eq_zero_of_dehomogenize_eq_zero {n : ℕ} {a : k[M]} (ha : a ∈ gradeBy k deg n)
    (h : c.dehomogenize a = 0) : a = 0 := by
  have hinj : Set.InjOn c.expMap (deg ⁻¹' {n}) := fun x hx y hy hxy =>
    c.inj x y (hx.trans hy.symm) fun i => by rw [← expMap_apply, ← expMap_apply, hxy]
  have h0 : (0 : k[M]).coeff = 0 := rfl
  have h' : Finsupp.mapDomain c.expMap a.coeff = Finsupp.mapDomain c.expMap (0 : k[M]).coeff := by
    rw [h0, Finsupp.mapDomain_zero]
    exact congrArg AddMonoidAlgebra.coeff h
  have := Finsupp.mapDomain_injOn _ hinj (fun x hx => ha x hx)
    (fun x hx => absurd hx (by simp)) h'
  ext m
  rw [this]

omit [Fintype σ] in
/-- The element `s` has degree one. -/
theorem single_s_mem : single c.s (1 : k) ∈ gradeBy k deg 1 :=
  single_mem_gradeBy_of_eq deg c.deg_s 1

/-- The constants of the chart. -/
def awayConst : k →+* Away (gradeBy k deg) (single c.s (1 : k)) :=
  (algebraMap (gradeBy k deg 0) _).comp (algebraMap k (gradeBy k deg 0))

/-- The coordinate `gᵢ / s` of the chart. -/
def awayCoord (i : σ) : Away (gradeBy k deg) (single c.s (1 : k)) :=
  Away.mk (gradeBy k deg) c.single_s_mem 1 (single (c.g i) 1)
    (single_mem_gradeBy_of_eq deg (by rw [c.deg_g, smul_eq_mul, mul_one]) 1)

/-- The map `k[Tᵢ] → k[M]_(s)` that sends `Tᵢ` to `gᵢ / s`. -/
def awayOfMv : MvPolynomial σ k →+* Away (gradeBy k deg) (single c.s (1 : k)) :=
  MvPolynomial.eval₂Hom c.awayConst c.awayCoord

/-- The map `k[M]_(s) → k[Tᵢ]` that sends `a / sⁿ` to the image of `a` under `dehomogenize`. -/
def awayToMv : Away (gradeBy k deg) (single c.s (1 : k)) →+* MvPolynomial σ k :=
  (Localization.awayLift c.dehomogenize (single c.s 1)
    (by rw [dehomogenize_s]; exact isUnit_one)).comp
    (algebraMap (Away (gradeBy k deg) (single c.s (1 : k))) (Localization.Away (single c.s 1)))

theorem awayToMv_mk (n : ℕ) (a : k[M]) (ha : a ∈ gradeBy k deg (n • 1)) :
    c.awayToMv (Away.mk (gradeBy k deg) c.single_s_mem n a ha) = c.dehomogenize a := by
  simp only [awayToMv, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    Away.val_mk]
  rw [Localization.awayLift_mk c.dehomogenize (single c.s 1) a 1
    (by rw [dehomogenize_s, one_mul]) n, one_pow, mul_one]

theorem awayToMv_awayCoord (i : σ) : c.awayToMv (k := k) (c.awayCoord i) = MvPolynomial.X i := by
  rw [awayCoord, awayToMv_mk, dehomogenize_single, expMap_g]
  rfl

omit [Fintype σ] in
theorem val_awayConst (a : k) :
    (c.awayConst a).val = algebraMap k[M] (Localization.Away (single c.s (1 : k))) (single 0 a) := by
  rw [← Localization.mk_one_eq_algebraMap]
  simp only [awayConst, RingHom.comp_apply, HomogeneousLocalization.algebraMap_eq, fromZeroRingHom]
  congr 1

theorem awayToMv_awayConst (a : k) : c.awayToMv (c.awayConst a) = MvPolynomial.C a := by
  simp only [awayToMv, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    val_awayConst]
  rw [IsLocalization.Away.lift_eq, dehomogenize_single, map_zero]
  rfl

/-- The map `awayToMv` is a left inverse of `awayOfMv`. -/
theorem awayToMv_comp_awayOfMv : (c.awayToMv (k := k)).comp c.awayOfMv = RingHom.id _ := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
  · simp [awayOfMv, awayToMv_awayConst]
  · simp [awayOfMv, awayToMv_awayCoord]

/-- The map `awayToMv` is injective. -/
theorem awayToMv_injective : Function.Injective (c.awayToMv (k := k)) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (gradeBy k deg) c.single_s_mem x
  rw [awayToMv_mk] at hx
  obtain rfl := c.eq_zero_of_dehomogenize_eq_zero ha hx
  apply val_injective
  rw [Away.val_mk, Localization.mk_zero, val_zero]

/-- The ring `k[M]_(s)` of the chart is the polynomial ring `k[Tᵢ]`, with `Tᵢ = gᵢ / s`. -/
def awayEquiv : MvPolynomial σ k ≃+* Away (gradeBy k deg) (single c.s (1 : k)) :=
  RingEquiv.ofBijective c.awayOfMv
    ⟨Function.LeftInverse.injective (g := c.awayToMv)
      (fun p => RingHom.congr_fun c.awayToMv_comp_awayOfMv p),
      fun y => ⟨c.awayToMv y, c.awayToMv_injective (by
        rw [← RingHom.comp_apply, awayToMv_comp_awayOfMv, RingHom.id_apply])⟩⟩

/-- The isomorphism `awayEquiv` sends `Tᵢ` to `gᵢ / s`. -/
theorem awayEquiv_X (i : σ) : c.awayEquiv (k := k) (MvPolynomial.X i) = c.awayCoord i := by
  simp [awayEquiv, awayOfMv]

/-- The isomorphism `awayEquiv` sends a constant `a` to `a`. -/
theorem awayEquiv_C (a : k) : c.awayEquiv (MvPolynomial.C a) = c.awayConst a := by
  simp [awayEquiv, awayOfMv]

/-- The inverse of `awayEquiv` is `awayToMv`. -/
theorem awayEquiv_symm_apply (x : Away (gradeBy k deg) (single c.s (1 : k))) :
    c.awayEquiv.symm x = c.awayToMv x := by
  rw [RingEquiv.symm_apply_eq]
  apply c.awayToMv_injective
  change c.awayToMv x = c.awayToMv (c.awayOfMv (c.awayToMv x))
  rw [← RingHom.comp_apply, awayToMv_comp_awayOfMv, RingHom.id_apply]

end AwayChart

end AddMonoidAlgebra
