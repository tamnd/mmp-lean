/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.RiemannInequality
import MinimalModel.Statements.Curves

/-!
# The places of a rational curve

Let `C` be a curve of a normal variety `X` over a field `k`, and let `C` be rational: its function field `κ(C)` is `k(t)` for an element `t` that is transcendental over `k` (`Curve.IsRational`). This file applies `MinimalModel/ForMathlib/RiemannInequality.lean` to the places of `C`.

* The field `κ(C)` is essentially of finite type over `k`, and its transcendence degree is at most one (`Curve.IsRational.essFiniteType_and_trdeg`).
* A place `w` has degree one when each element of its valuation ring is a constant modulo the maximal ideal (`Place.degree_eq_one_of_residue`). Let `k` be algebraically closed of characteristic zero. Then each place of a rational curve has degree one (`Curve.IsRational.degree_eq_one`). Thus the sum of the orders `e w`, each times the degree of `w`, is the sum of the orders (`Curve.IsRational.finsum_mul_degree`).
* The sum of the orders of a nonzero function on a rational curve is zero (`Curve.IsRational.finsum_log_eq_zero`).
* Let `A` be a function on the places with finite support. The Riemann-Roch space `L(A)` is the `k`-subspace of the functions `x` with `w x ≤ exp (A w)` at each place `w` (`Curve.rrSpace`). On a rational curve, `L(A)` has finite dimension, and the dimension is at most `∑ A w + 1` (`Curve.IsRational.finrank_rrSpace_le`).

This is step D1, part 1, of milestone S5.
-/

universe u

open AlgebraicGeometry

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

/-- The residue field of `X` at a point `x` is a `k`-algebra through `X.toResidueField x`. -/
abbrev NormalVariety.residueFieldAlgebra (X : NormalVariety k) (x : X.toScheme) :
    Algebra k (X.toScheme.residueField x) :=
  (X.toResidueField x).toAlgebra

attribute [local instance] NormalVariety.residueFieldAlgebra

/-- The function field of a rational curve is essentially of finite type over `k`, its transcendence degree over `k` is at most one, and it has an element that is transcendental over `k`. -/
theorem Curve.IsRational.essFiniteType_and_trdeg {C : Curve X} (hC : C.IsRational) :
    Algebra.EssFiniteType k (X.toScheme.residueField C.1) ∧
      Algebra.trdeg k (X.toScheme.residueField C.1) ≤ 1 ∧
        ∃ t : X.toScheme.residueField C.1, Transcendental k t := by
  obtain ⟨t, ht, hgen⟩ := hC
  obtain ⟨h1, h2⟩ := essFiniteType_and_trdeg_le_one_of_adjoin_eq_top ht hgen
  exact ⟨h1, h2, t, ht⟩

/-- A place `w` has degree one when each element of its valuation ring is a constant modulo the maximal ideal: for each `a` with `w a ≤ 1` there is `c : k` with `w (a - c) < 1`. -/
theorem Place.degree_eq_one_of_residue {C : Curve X} (w : Place C)
    (h : ∀ a, w.1 a ≤ 1 → ∃ c : k, w.1 (a - X.toResidueField C.1 c) < 1) : w.degree = 1 := by
  classical
  have hc : ∀ c : k, w.1 (X.toResidueField C.1 c) ≤ 1 := fun c => by
    by_cases h0 : c = 0
    · rw [h0, map_zero, map_zero]
      exact zero_le
    · exact (w.2.1 c h0).le
  refine IsGreatest.csSup_eq ⟨⟨fun _ => 1, fun _ => (map_one w.1).le, fun c hc0 => ?_⟩, ?_⟩
  · have h0 : c 0 ≠ 0 := fun h0 => hc0 (funext fun i => by rw [Subsingleton.elim i 0, h0]; rfl)
    rw [Fin.sum_univ_one, mul_one]
    exact w.2.1 _ h0
  · rintro n ⟨a, ha, hlin⟩
    by_contra hn
    replace hn : 1 < n := by omega
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, hn⟩
    have h01 : i0 ≠ i1 := fun h => absurd (congrArg Fin.val h) zero_ne_one
    obtain ⟨l0, hl0⟩ := h (a i0) (ha i0)
    obtain ⟨l1, hl1⟩ := h (a i1) (ha i1)
    by_cases hl : l0 = 0
    · have h1 := hlin (Pi.single i0 (1 : k)) fun h => by simpa using congrFun h i0
      rw [Fintype.sum_eq_single i0 fun j hj => by rw [Pi.single_eq_of_ne hj, map_zero, zero_mul],
        Pi.single_eq_same, map_one, one_mul] at h1
      rw [hl, map_zero, sub_zero, h1] at hl0
      exact lt_irrefl _ hl0
    · have hne : (Pi.single i0 l1 - Pi.single i1 l0 : Fin n → k) ≠ 0 := fun h => hl (by
        have h2 := congrFun h i1
        rw [Pi.sub_apply, Pi.single_eq_of_ne h01.symm, Pi.single_eq_same, zero_sub,
          Pi.zero_apply, neg_eq_zero] at h2
        exact h2)
      have h1 := hlin _ hne
      have hs : ∑ i, X.toResidueField C.1 ((Pi.single i0 l1 - Pi.single i1 l0 : Fin n → k) i) * a i =
          X.toResidueField C.1 l1 * (a i0 - X.toResidueField C.1 l0) -
            X.toResidueField C.1 l0 * (a i1 - X.toResidueField C.1 l1) := by
        simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
        rw [Fintype.sum_eq_single i0 fun j hj => by rw [Pi.single_eq_of_ne hj, map_zero, zero_mul],
          Fintype.sum_eq_single i1 fun j hj => by rw [Pi.single_eq_of_ne hj, map_zero, zero_mul],
          Pi.single_eq_same, Pi.single_eq_same]
        ring
      rw [hs] at h1
      refine absurd h1 (ne_of_lt (Valuation.map_sub_lt _ ?_ ?_))
      · rw [map_mul]
        exact (mul_le_of_le_one_left' (hc l1)).trans_lt hl0
      · rw [map_mul]
        exact (mul_le_of_le_one_left' (hc l0)).trans_lt hl1

/-- The Riemann-Roch space `L(A)` of a function `A` on the places of a curve `C`: the functions `x` on `C` with `w x ≤ exp (A w)` at each place `w`. In additive terms, the order of `x` at `w` is at least `-A w`. -/
abbrev Curve.rrSpace (C : Curve X) (A : Place C → ℤ) :
    Submodule k (X.toScheme.residueField C.1) :=
  Valuation.PlaceOver.rrSpace (k := k) (K := X.toScheme.residueField C.1) A

theorem Curve.mem_rrSpace {C : Curve X} {A : Place C → ℤ} {x : X.toScheme.residueField C.1} :
    x ∈ C.rrSpace A ↔ ∀ w : Place C, w.1 x ≤ WithZero.exp (A w) :=
  Iff.rfl

section AlgClosed

variable [IsAlgClosed k] [CharZero k]

/-- Let `k` be algebraically closed of characteristic zero, and let `C` be a rational curve. Each element of the valuation ring of a place `w` of `C` is a constant modulo the maximal ideal. -/
theorem Curve.IsRational.exists_sub_lt_one {C : Curve X} (hC : C.IsRational) (w : Place C)
    {a : X.toScheme.residueField C.1} (ha : w.1 a ≤ 1) :
    ∃ c : k, w.1 (a - X.toResidueField C.1 c) < 1 := by
  obtain ⟨_, htr, -⟩ := hC.essFiniteType_and_trdeg
  exact Valuation.exists_sub_algebraMap_lt_one_of_trdeg_le_one htr w.1 w.2.1 w.2.2 ha

/-- Let `k` be algebraically closed of characteristic zero. Each place of a rational curve has degree one. -/
theorem Curve.IsRational.degree_eq_one {C : Curve X} (hC : C.IsRational) (w : Place C) :
    w.degree = 1 :=
  w.degree_eq_one_of_residue fun _ ha => hC.exists_sub_lt_one w ha

/-- Let `k` be algebraically closed of characteristic zero, and let `C` be a rational curve. The sum of the orders `e w`, each times the degree of `w`, is the sum of the orders. -/
theorem Curve.IsRational.finsum_mul_degree {C : Curve X} (hC : C.IsRational) (e : Place C → ℤ) :
    ∑ᶠ w, e w * (w.degree : ℤ) = ∑ᶠ w, e w :=
  finsum_congr fun w => by rw [hC.degree_eq_one w, Nat.cast_one, mul_one]

/-- Let `k` be algebraically closed of characteristic zero, and let `C` be a rational curve. A nonzero function `x` on `C` has an order `log (w x)` that is zero at all places `w` but a finite number. -/
theorem Curve.IsRational.finite_support_log {C : Curve X} (hC : C.IsRational)
    {x : X.toScheme.residueField C.1} (hx : x ≠ 0) :
    (Function.support fun w : Place C => WithZero.log (w.1 x)).Finite := by
  obtain ⟨_, htr, -⟩ := hC.essFiniteType_and_trdeg
  exact Valuation.PlaceOver.finite_support_log htr hx

/-- Let `k` be algebraically closed of characteristic zero, and let `C` be a rational curve. The sum of the orders `log (w x)` of a nonzero function `x` on `C` is zero. -/
theorem Curve.IsRational.finsum_log_eq_zero {C : Curve X} (hC : C.IsRational)
    {x : X.toScheme.residueField C.1} (hx : x ≠ 0) :
    ∑ᶠ w : Place C, WithZero.log (w.1 x) = 0 := by
  obtain ⟨_, htr, -⟩ := hC.essFiniteType_and_trdeg
  exact Valuation.PlaceOver.finsum_log_eq_zero htr hx

/-- Let `k` be algebraically closed of characteristic zero, and let `C` be a rational curve. Let `A` have finite support with a negative degree `∑ A w`. Then `L(A) = 0`. -/
theorem Curve.IsRational.rrSpace_eq_bot {C : Curve X} (hC : C.IsRational) {A : Place C → ℤ}
    (hA : (Function.support A).Finite) (hdeg : ∑ᶠ w, A w < 0) : C.rrSpace A = ⊥ := by
  obtain ⟨_, htr, -⟩ := hC.essFiniteType_and_trdeg
  exact Valuation.PlaceOver.rrSpace_eq_bot htr hA hdeg

/-- The Riemann inequality on a rational curve. Let `k` be algebraically closed of characteristic zero, and let `C` be a rational curve. Let `A` have finite support. Then `L(A)` has finite dimension over `k`, and the dimension is at most `∑ A w + 1`. -/
theorem Curve.IsRational.finrank_rrSpace_le {C : Curve X} (hC : C.IsRational) {A : Place C → ℤ}
    (hA : (Function.support A).Finite) :
    FiniteDimensional k (C.rrSpace A) ∧
      Module.finrank k (C.rrSpace A) ≤ ((∑ᶠ w, A w) + 1).toNat := by
  obtain ⟨_, htr, t, ht⟩ := hC.essFiniteType_and_trdeg
  exact Valuation.PlaceOver.finrank_rrSpace_le htr ht hA

end AlgClosed

end MinimalModel
