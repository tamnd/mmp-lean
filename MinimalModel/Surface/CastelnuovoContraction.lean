/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.ContractingDivisor
import MinimalModel.Surface.Hartogs

/-!
# The contraction of a `(-1)`-curve with H4

Let `X` be a smooth projective surface over an algebraically closed field `k` of characteristic zero, and let `E` be a prime divisor of `X` with `E² = -1` and `K · E = -1`. Step D2 gives a free divisor `M = H + n E`, with `H` free and `n ≥ 1`, such that `M · E = 0` and `M · C > 0` for each curve `C ≠ E`. This file applies H4 to `M`. This is step 2 of the proof of Castelnuovo's theorem (Hartshorne, Algebraic Geometry, Theorem V.5.7).

* H4 gives a contraction `f : X → Y` onto a normal projective variety `Y`. It contracts a curve `C` if and only if `M` and `C` have intersection number `0`. By H6 this holds if and only if `C = E` (`MinimalModel.PairModel.exists_contraction`).
* The image `p = f(E)` is a closed point, and the fibre of `f` over `p` is the closure of `E` (`MinimalModel.Surface.preimage_map_subset_closure`). Let `x` be a point outside the closure of `E` with `f(x) = p`. Since `H` is free, some `H + div τ ≥ 0` misses `x`. By H4, `M = div φ` on `f⁻¹ V` for an open neighbourhood `V` of `p`. Then `g = τ φ` has divisor `H + div τ + n E ≥ 0` on `f⁻¹ V`, so it is a section there. It is a unit at `x` and vanishes along `E`. Since `f_* 𝒪_X = 𝒪_Y`, `g` comes from a function on `V`, which is a unit at `f(x) = p` and not at `f(E) = p`.

This is step D3 of milestone S5.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

namespace Surface

/-- Let `x` be a point of a normal variety, and let `g` be a section on an open set `W` that contains `x`. If the rational function of `g` has order `0` at each prime divisor through `x`, then the germ of `g` at `x` is a unit. -/
theorem isUnit_germ_of_ordAt_eq_zero {W : X.toScheme.Opens} [Nonempty W] {x : X.toScheme}
    (hx : x ∈ W) (t : Γ(X.toScheme, W)) (ht : X.toScheme.germToFunctionField W t ≠ 0)
    (h : ∀ Q : PrimeDivisor X, Q.1 ⤳ x → ordAt (X.toScheme.germToFunctionField W t) Q = 0) :
    IsUnit (X.toScheme.presheaf.germ W x hx t) := by
  set G := X.toScheme.germToFunctionField W t
  have hs : algebraMap _ (FF X) (X.toScheme.presheaf.germ W x hx t) = G :=
    Scheme.algebraMap_germ_eq_germToFunctionField hx t
  obtain ⟨b, hb⟩ := exists_algebraMap_stalk_eq_of_ordAt_nonneg x (f := G⁻¹) fun Q hQ => by
    rw [ordAt_inv ht, h Q hQ, neg_zero]
  refine IsUnit.of_mul_eq_one b (injective_algebraMap_stalk x ?_)
  rw [map_mul, hs, hb, mul_inv_cancel₀ ht, map_one]

/-- Let `X` be a normal variety, and let `f : X → Y` be a morphism with `f_* 𝒪_X = 𝒪_Y`. Let `E` be a prime divisor of `X`, and let `M = H + n E` with `H` free and `n ≥ 1`. Assume that `M = div φ` on `f⁻¹ V` for an open neighbourhood `V` of `f(E)`. Then each point `x` with `f(x) = f(E)` lies in the closure of `E`. -/
theorem preimage_map_subset_closure {Y : Scheme.{u}} (f : X.toScheme ⟶ Y)
    (hf : ∀ U : Y.Opens, IsIso (f.app U)) (E : PrimeDivisor X) {H : Divisor ℤ X} (hH : IsFree H)
    {n : ℕ} (hn : 1 ≤ n) {V : Y.Opens} (hpV : f.base E.1 ∈ V) {φ : FF X}
    (hφ : IsDivOn (H + (n : ℤ) • Finsupp.single E 1) φ (f ⁻¹ᵁ V : Set X.toScheme))
    {x : X.toScheme} (hfx : f.base x = f.base E.1) : x ∈ closure {E.1} := by
  classical
  by_contra hx
  obtain ⟨τ, D, hτ, hD0, hxD⟩ := hH.2 x
  set W : X.toScheme.Opens := f ⁻¹ᵁ V
  have hxW : x ∈ W := show f.base x ∈ V from hfx ▸ hpV
  have hEW : E.1 ∈ W := hpV
  haveI : Nonempty W := ⟨⟨x, hxW⟩⟩
  have hG0 : τ * φ ≠ 0 := mul_ne_zero hτ.1 hφ.1
  -- The divisor of `τ φ` on `W` is `D + n E`.
  have hord : ∀ Q : PrimeDivisor X, Q.1 ∈ W →
      ordAt (τ * φ) Q = D Q + (n : ℤ) * Finsupp.single E (1 : ℤ) Q := by
    intro Q hQ
    rw [ordAt_mul_of_ne_zero hτ.1 hφ.1, ← hτ.2 Q trivial, ← hφ.2 Q hQ]
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    ring
  have hnonneg : ∀ Q : PrimeDivisor X, Q.1 ∈ W → 0 ≤ ordAt (τ * φ) Q := by
    intro Q hQ
    rw [hord Q hQ]
    have h1 : 0 ≤ D Q := hD0 Q
    have h2 : (0 : ℤ) ≤ Finsupp.single E (1 : ℤ) Q := Finsupp.single_nonneg.mpr zero_le_one Q
    positivity
  obtain ⟨t, ht⟩ := exists_germToFunctionField_eq_of_ordAt_nonneg W hnonneg
  -- The section `t` is a unit at `x`.
  have hxt : x ∈ X.toScheme.basicOpen t := by
    refine (X.toScheme.mem_basicOpen t x hxW).mpr
      (isUnit_germ_of_ordAt_eq_zero hxW t (ht ▸ hG0) fun Q hQ => ?_)
    have hQW : Q.1 ∈ W := hQ.mem_open W.isOpen hxW
    have hQE : Q ≠ E := by
      rintro rfl
      exact hx (specializes_iff_mem_closure.mp hQ)
    rw [ht, hord Q hQW, hxD.2 Q hQ, Finsupp.single_eq_of_ne hQE.symm, mul_zero, add_zero]
  -- The section `t` vanishes along `E`.
  have hEt : E.1 ∉ X.toScheme.basicOpen t := by
    intro hE
    have hu := (X.toScheme.mem_basicOpen t E.1 hEW).mp hE
    have h0 := (isUnit_iff_ordAt_eq_zero E.2 hu.ne_zero).mp hu
    rw [Scheme.algebraMap_germ_eq_germToFunctionField hEW t, ht] at h0
    have h1 : ordAt (τ * φ) E = D E + n := by
      rw [hord E hEW, Finsupp.single_eq_same, mul_one]
    have h2 : 0 ≤ D E := hD0 E
    have h3 : ordAt (τ * φ) ⟨E.1, E.2⟩ = ordAt (τ * φ) E := rfl
    omega
  -- The section `t` comes from a function on `V`.
  obtain ⟨s, hs⟩ := (ConcreteCategory.bijective_of_isIso (f.app V)).2 t
  have hpre : f ⁻¹ᵁ Y.basicOpen s = X.toScheme.basicOpen t := by
    rw [Scheme.preimage_basicOpen, hs]
  have hxs : f.base x ∈ Y.basicOpen s := show x ∈ f ⁻¹ᵁ Y.basicOpen s from hpre ▸ hxt
  rw [hfx] at hxs
  exact hEt (hpre ▸ (show E.1 ∈ f ⁻¹ᵁ Y.basicOpen s from hxs))

end Surface

/-- Castelnuovo's contraction, steps 1 and 2 (Hartshorne, Algebraic Geometry, proof of Theorem V.5.7). Let `A` be a pair model over an algebraically closed field `k` of characteristic zero that is a smooth surface, with the hypotheses H1, H2, H3, H4 and H6. Let `E` be a prime divisor of `A` with `E² = -1` and `K · E = -1`. Then there is a contraction `f : X → Y` onto a normal projective variety `Y` over `k` that contracts `E` and no other curve. The image of `E` is a closed point `p`, and the fibre of `f` over `p` is the closure of `E`. -/
theorem PairModel.exists_contraction [IsAlgClosed k] [CharZero k]
    (h1 : RegularSurfacePoints k) (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k)
    (h4 : FreeContraction k) (h6 : IntersectionNumberBasics k) (A : PairModel k)
    (hA : A.IsSmoothSurface) (E : PrimeDivisor A.X) (hE : height E.1 = 1)
    (hEE : A.I.dot (Divisor.toReal (Finsupp.single E 1)) ⟨E.1, hE⟩ = -1)
    (hKE : A.I.dot A.P.KΔ ⟨E.1, hE⟩ = -1) :
    ∃ (Y : NormalVariety k) (f : A.X.toScheme ⟶ Y.toScheme), f ≫ Y.str = A.X.str ∧
      IsContraction f ∧ IsProjective Y ∧
      (∀ C : Curve A.X, IsContracted f C ↔ C = ⟨E.1, hE⟩) ∧
      ∃ (p : Y.toScheme) (_ : IsClosed ({p} : Set Y.toScheme)), f.base E.1 = p ∧
        f.base ⁻¹' {p} = closure {E.1} := by
  obtain ⟨M, hMf, hME, hMpos, H, n, hHf, hn, rfl⟩ :=
    PairModel.exists_isFree_dot_eq_zero h1 h2 h3 h6 A hA E hE hEE hKE
  obtain ⟨hS, hd, -⟩ := hA
  have hC := (h1 A.X hd).1 hS
  obtain ⟨Y, f, hcomp, hcon, hYp, hcontr, hloc⟩ := h4 A.X A.projective _ hMf
  have hiff : ∀ C : Curve A.X, IsContracted f C ↔ C = ⟨E.1, hE⟩ := by
    intro C
    rw [hcontr C]
    constructor
    · intro h0
      have h := A.I.dot_eq_of_isIntersectionNumber h6 A.projective hS hd (hC _) h0
      by_contra hne
      have := hMpos C hne
      rw [h, Int.cast_zero] at this
      exact lt_irrefl 0 this
    · rintro rfl
      obtain ⟨d, hdI, hdot⟩ := A.I.dot_cartier _ (hC _) ⟨E.1, hE⟩
      rw [hME] at hdot
      have hd0 : d = 0 := by exact_mod_cast hdot.symm
      exact hd0 ▸ hdI
  have hp : IsClosed ({f.base E.1} : Set Y.toScheme) := (hiff ⟨E.1, hE⟩).mpr rfl
  refine ⟨Y, f, hcomp, hcon, hYp, hiff, f.base E.1, hp, rfl, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨V, hpV, φ, hφ⟩ := hloc (f.base E.1)
    exact Surface.preimage_map_subset_closure f hcon.2 E hHf hn hpV hφ hx
  · intro hx
    have h := map_mem_closure f.continuous hx (t := {f.base E.1}) fun y hy => by
      rw [Set.mem_singleton_iff.mp hy]
      rfl
    rwa [hp.closure_eq] at h

end MinimalModel
