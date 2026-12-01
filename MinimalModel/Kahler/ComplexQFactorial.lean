/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Kahler.ComplexLineBundle
import MinimalModel.Kahler.ComplexLocalWeil

/-!
# Cartier and `ℚ`-Cartier Weil divisors, and `ℚ`-factorial complex spaces

This file is the second part of layer 3 (the canonical class) of the vocabulary of route R9 (the Kähler setting). It says when a Weil divisor of `MinimalModel/Kahler/ComplexWeilDivisor.lean` is the Weil divisor of a Cartier divisor of `MinimalModel/Kahler/ComplexDivisor.lean`, and when a normal complex space is `ℚ`-factorial in the sense of Höring and Peternell. It does not state S59 `KahlerThreefoldMMP` (Höring-Peternell).

Let `x` be a normal point and `p` a prime ideal of height one of the local ring `𝓞_x`. The prime divisors `Z` through `x` that give `p` are those for which `p` is a minimal prime of the ideal of `Z` at `x`, that is the germ of the zero set of `p` is an irreducible component of the germ of `Z` at `x` (`ReducedComplexSpace.IsAnalyticSubset.exists_components` in `MinimalModel/Kahler/ComplexSpaceComponents.lean`). So the coefficient of a Weil divisor `D` along `p` is the sum of the coefficients `D Z` over these `Z` (`WeilDivisor.germCoeff`). Only finitely many of them are not zero, because `D` is locally finite. The Weil divisor of a Cartier divisor `C` is `D` when, at each normal point, the local Weil divisor `CartierDivisor.localWeil` of `MinimalModel/Kahler/ComplexLocalWeil.lean` has these coefficients (`CartierDivisor.IsWeilDivisorOf`). This is the map `C ↦ ∑ ord_Z(C) Z` of Hartshorne (Algebraic geometry, II.6.11) read at each point. It is given as a relation, so the file does not need that the order along `Z` does not depend on the point and on the component. A germ of a hypersurface at `x` that is not a component of the germ of a prime divisor gets the coefficient zero: the support of a Cartier divisor is an analytic subset, so its order along such a germ is zero.

* `ReducedComplexSpace.germPrimeDivisors X x p`: the prime divisors through `x` such that `p` is a minimal prime of their ideal at `x`.
* `ReducedComplexSpace.WeilDivisor.germCoeff x p`: the coefficient along `p` of a Weil divisor, an additive map.
* `ReducedComplexSpace.CartierDivisor.IsWeilDivisorOf C D`: the Weil divisor of `C` is `D`.
* `ReducedComplexSpace.WeilDivisor.IsCartier D`: `D` is the Weil divisor of a Cartier divisor, so `𝓞_X(D)` is locally free. `ReducedComplexSpace.WeilDivisor.IsQCartier D`: some multiple `m D` with `m > 0` is Cartier.
* `ReducedComplexSpace.IsQFactorial X`: `X` is normal, every Weil divisor is `ℚ`-Cartier, and `X` is `ℚ`-Gorenstein (`MinimalModel/Kahler/ComplexLineBundle.lean`). This is the definition of Höring and Peternell (Minimal models for Kähler threefolds, Invent. Math. 203 (2016), Section 2). The condition on `ω_X` is there because `K_X` need not be a Weil divisor on a compact complex space that is not projective.

The Cartier divisors whose Weil divisor is a given `D` are not shown to be unique up to principal divisors, and the Weil divisor of a Cartier divisor is not shown to exist. The checks F2 and F3 are in `MinimalModel/Fidelity/ComplexQFactorial.lean`.
-/

open TopologicalSpace CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace MinimalModel

namespace ReducedComplexSpace

variable {X : ReducedComplexSpace}

variable (X) in
/-- The prime divisors through `x` such that `p` is a minimal prime of their ideal at `x`, that is the germ of `p` is an irreducible component of their germ at `x`. -/
def germPrimeDivisors (x : X.toLocallyRingedSpace) (p : Ideal (X.toLocallyRingedSpace.presheaf.stalk x)) :
    Set X.PrimeDivisor :=
  {Z | x ∈ Z.1 ∧ p ∈ (X.vanishingIdeal Z.1 x).minimalPrimes}

/-- A Weil divisor has only finitely many prime divisors through a point with a coefficient that is not zero. -/
theorem WeilDivisor.finite_inter_support (D : X.WeilDivisor) (x : X.toLocallyRingedSpace)
    (p : Ideal (X.toLocallyRingedSpace.presheaf.stalk x)) :
    (X.germPrimeDivisors x p ∩ Function.support D.1).Finite := by
  obtain ⟨U, -, hxU, hfin⟩ := D.2 x
  exact hfin.subset fun Z hZ => ⟨hZ.2, x, hZ.1.1, hxU⟩

/-- The coefficient along the prime ideal `p` of the local ring at `x` of a Weil divisor: the sum of its coefficients along the prime divisors through `x` that have the germ of `p` as a component at `x`. -/
def WeilDivisor.germCoeff (x : X.toLocallyRingedSpace)
    (p : Ideal (X.toLocallyRingedSpace.presheaf.stalk x)) : X.WeilDivisor →+ ℤ where
  toFun D := ∑ᶠ Z ∈ X.germPrimeDivisors x p, D.1 Z
  map_zero' := finsum_mem_zero _
  map_add' D E := finsum_mem_add_distrib' (D.finite_inter_support x p) (E.finite_inter_support x p)

theorem WeilDivisor.germCoeff_apply (x : X.toLocallyRingedSpace)
    (p : Ideal (X.toLocallyRingedSpace.presheaf.stalk x)) (D : X.WeilDivisor) :
    WeilDivisor.germCoeff x p D = ∑ᶠ Z ∈ X.germPrimeDivisors x p, D.1 Z :=
  rfl

open scoped Classical in
/-- The coefficient of a prime divisor `Z` along `p` is one when `Z` goes through `x` with the germ of `p` as a component, and zero otherwise. -/
theorem WeilDivisor.germCoeff_ofPrime (x : X.toLocallyRingedSpace)
    (p : Ideal (X.toLocallyRingedSpace.presheaf.stalk x)) (Z : X.PrimeDivisor) :
    WeilDivisor.germCoeff x p (WeilDivisor.ofPrime Z) =
      if Z ∈ X.germPrimeDivisors x p then 1 else 0 := by
  rw [germCoeff_apply, ← finsum_mem_inter_support]
  change ∑ᶠ Z' ∈ X.germPrimeDivisors x p ∩ Function.support (Pi.single Z (1 : ℤ)), _ = _
  rw [Pi.support_single_of_ne one_ne_zero]
  split_ifs with h
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h), finsum_mem_singleton]
    exact WeilDivisor.ofPrime_apply_self Z
  · rw [Set.inter_singleton_eq_empty.mpr h, finsum_mem_empty]

/-- The Weil divisor of the Cartier divisor `C` is `D`: at each normal point `x`, the coefficient of the local Weil divisor of `C` along each prime ideal `p` of height one of the local ring is the coefficient of `D` along `p`. -/
def CartierDivisor.IsWeilDivisorOf (C : X.CartierDivisor) (D : X.WeilDivisor) : Prop :=
  ∀ x (hx : X.IsNormalAt x) (p : X.PrimeDivisorGerm x),
    C.localWeil hx p = WeilDivisor.germCoeff x p.1 D

/-- The Weil divisor of the zero Cartier divisor is zero. -/
theorem CartierDivisor.isWeilDivisorOf_zero : (0 : X.CartierDivisor).IsWeilDivisorOf 0 :=
  fun x hx p => by rw [map_zero, map_zero, Finsupp.zero_apply]

theorem CartierDivisor.IsWeilDivisorOf.add {C C' : X.CartierDivisor} {D D' : X.WeilDivisor}
    (h : C.IsWeilDivisorOf D) (h' : C'.IsWeilDivisorOf D') : (C + C').IsWeilDivisorOf (D + D') :=
  fun x hx p => by rw [map_add, map_add, Finsupp.add_apply, h x hx p, h' x hx p]

theorem CartierDivisor.IsWeilDivisorOf.neg {C : X.CartierDivisor} {D : X.WeilDivisor}
    (h : C.IsWeilDivisorOf D) : (-C).IsWeilDivisorOf (-D) :=
  fun x hx p => by rw [map_neg, map_neg, Finsupp.neg_apply, h x hx p]

theorem CartierDivisor.IsWeilDivisorOf.nsmul {C : X.CartierDivisor} {D : X.WeilDivisor}
    (h : C.IsWeilDivisorOf D) (m : ℕ) : (m • C).IsWeilDivisorOf (m • D) :=
  fun x hx p => by rw [map_nsmul, map_nsmul, Finsupp.smul_apply, h x hx p]

/-- A Weil divisor is Cartier when it is the Weil divisor of a Cartier divisor, that is `𝓞_X(D)` is locally free. -/
def WeilDivisor.IsCartier (D : X.WeilDivisor) : Prop :=
  ∃ C : X.CartierDivisor, C.IsWeilDivisorOf D

/-- A Weil divisor is `ℚ`-Cartier when some multiple `m D` with `m > 0` is Cartier. -/
def WeilDivisor.IsQCartier (D : X.WeilDivisor) : Prop :=
  ∃ m : ℕ, 0 < m ∧ (m • D).IsCartier

theorem WeilDivisor.isCartier_zero : (0 : X.WeilDivisor).IsCartier :=
  ⟨0, CartierDivisor.isWeilDivisorOf_zero⟩

theorem WeilDivisor.IsCartier.add {D D' : X.WeilDivisor} (h : D.IsCartier) (h' : D'.IsCartier) :
    (D + D').IsCartier :=
  let ⟨C, hC⟩ := h
  let ⟨C', hC'⟩ := h'
  ⟨C + C', hC.add hC'⟩

theorem WeilDivisor.IsCartier.neg {D : X.WeilDivisor} (h : D.IsCartier) : (-D).IsCartier :=
  let ⟨C, hC⟩ := h
  ⟨-C, hC.neg⟩

theorem WeilDivisor.IsCartier.nsmul {D : X.WeilDivisor} (h : D.IsCartier) (m : ℕ) :
    (m • D).IsCartier :=
  let ⟨C, hC⟩ := h
  ⟨m • C, hC.nsmul m⟩

/-- A Cartier Weil divisor is `ℚ`-Cartier. -/
theorem WeilDivisor.IsCartier.isQCartier {D : X.WeilDivisor} (h : D.IsCartier) : D.IsQCartier :=
  ⟨1, one_pos, by rw [one_smul]; exact h⟩

theorem WeilDivisor.IsQCartier.add {D D' : X.WeilDivisor} (h : D.IsQCartier) (h' : D'.IsQCartier) :
    (D + D').IsQCartier := by
  obtain ⟨m, hm, hD⟩ := h
  obtain ⟨n, hn, hD'⟩ := h'
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [smul_add, mul_comm m n, mul_smul, mul_comm n m, mul_smul]
  exact (hD.nsmul n).add (hD'.nsmul m)

theorem WeilDivisor.IsQCartier.neg {D : X.WeilDivisor} (h : D.IsQCartier) : (-D).IsQCartier :=
  let ⟨m, hm, hD⟩ := h
  ⟨m, hm, by rw [smul_neg]; exact hD.neg⟩

variable (X) in
/-- A reduced complex space is `ℚ`-factorial when it is normal, every Weil divisor has a multiple that is Cartier, and some reflexive power `ω_X^{[m]}` with `m > 0` is locally free (Höring-Peternell, Section 2). -/
def IsQFactorial : Prop :=
  X.IsNormal ∧ (∀ D : X.WeilDivisor, D.IsQCartier) ∧ X.IsQGorenstein

theorem IsQFactorial.isNormal (h : X.IsQFactorial) : X.IsNormal :=
  h.1

theorem IsQFactorial.isQCartier (h : X.IsQFactorial) (D : X.WeilDivisor) : D.IsQCartier :=
  h.2.1 D

theorem IsQFactorial.isQGorenstein (h : X.IsQFactorial) : X.IsQGorenstein :=
  h.2.2

end ReducedComplexSpace

end MinimalModel
