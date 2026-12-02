/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.Sections

/-!
# A free multiple of an ample divisor

Let `X` be a normal variety over a field `k`. Let `D` be a Cartier divisor of `X` that is ample relative to the structure morphism `X → Spec k`. Then a positive multiple `m D` is free. Each multiple `n m D` with `n > 0` is also free (`MinimalModel.IsRelAmple.exists_isFree`).

The proof has three steps. At each point `x`, the definition of ampleness gives a section of a positive multiple `m_x D`. The nonvanishing locus of this section is an open set that contains `x`. The space `X` is quasi-compact, so finitely many of these open sets cover `X`. Let `m` be the product of the numbers `m_x`. A power of each section is a section of `n m D` with the same nonvanishing locus.

A positive multiple of a relatively ample divisor is relatively ample (`MinimalModel.IsRelAmple.natSMul`). Thus a projective variety has a divisor that is both ample and free (`MinimalModel.IsProjective.exists_isFree`).

This is step A4 of milestone S5.
-/

universe u

open AlgebraicGeometry

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

/-! ## Powers of rational functions -/

/-- The order of a power of a nonzero function is the multiple of the order. -/
theorem ordAt_pow {φ : FF X} (hφ : φ ≠ 0) (n : ℕ) (P : PrimeDivisor X) :
    ordAt (φ ^ n) P = n * ordAt φ P := by
  induction n with
  | zero => rw [pow_zero, ← map_one (algebraMap k (FF X)), ordAt_algebraMap, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ, ordAt_mul_of_ne_zero (pow_ne_zero n hφ) hφ, ih, Nat.cast_succ, add_mul, one_mul]

/-- The divisor of a power of a function is the multiple of its divisor. -/
theorem IsDivOn.pow {D : Divisor ℤ X} {φ : FF X} {U : Set X.toScheme} (h : IsDivOn D φ U)
    (n : ℕ) : IsDivOn ((n : ℤ) • D) (φ ^ n) U :=
  ⟨pow_ne_zero n h.1, fun P hP => by
    rw [Finsupp.smul_apply, smul_eq_mul, h.2 P hP, ordAt_pow h.1]⟩

/-- A multiple of a Cartier divisor is Cartier. -/
theorem IsCartier.natSMul {D : Divisor ℤ X} (h : IsCartier D) (n : ℕ) :
    IsCartier ((n : ℤ) • D) := fun x => by
  obtain ⟨U, hx, φ, hφ⟩ := h x
  exact ⟨U, hx, φ ^ n, hφ.pow n⟩

/-- A positive multiple of a divisor has the same nonvanishing locus as the divisor. -/
theorem nonvanishing_natSMul {n : ℕ} (hn : 0 < n) (E : Divisor ℤ X) (W : Set X.toScheme) :
    nonvanishing ((n : ℤ) • E) W = nonvanishing E W := by
  ext y
  simp only [nonvanishing, Set.mem_setOf_eq, Finsupp.smul_apply, smul_eq_mul, mul_eq_zero,
    Nat.cast_eq_zero, hn.ne', false_or]

/-! ## Multiples of ample divisors -/

/-- A positive multiple of a relatively ample divisor is relatively ample. -/
theorem IsRelAmple.natSMul {Z : Scheme.{u}} {D : Divisor ℤ X} {f : X.toScheme ⟶ Z}
    (h : IsRelAmple D f) {n : ℕ} (hn : 0 < n) : IsRelAmple ((n : ℤ) • D) f := by
  refine ⟨h.1.natSMul n, fun V hV => ⟨h.1.natSMul n, fun x hx => ?_⟩⟩
  obtain ⟨m, hm, φ, E, hdiv, hE, hxE, U, hUa, hU⟩ := (h.2 V hV).2 x hx
  refine ⟨m, hm, φ ^ n, (n : ℤ) • E, ?_, fun P hP => ?_, ?_, U, hUa, ?_⟩
  · rw [smul_comm (m : ℤ) (n : ℤ) D, ← smul_sub]
    exact hdiv.pow n
  · rw [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg n) (hE P hP)
  · rwa [nonvanishing_natSMul hn]
  · rw [nonvanishing_natSMul hn]
    exact hU

/-- Let `D` be an ample divisor and let `x` be a point. Then a positive multiple of `D` has a section whose nonvanishing locus contains an open set around `x`. -/
theorem IsRelAmple.exists_section {D : Divisor ℤ X} (h : IsRelAmple D X.str) (x : X.toScheme) :
    ∃ m : ℕ, 0 < m ∧ ∃ φ : FF X, ∃ E : Divisor ℤ X, IsDivOn (E - (m : ℤ) • D) φ Set.univ ∧
      0 ≤ E ∧ ∃ U : X.toScheme.Opens, x ∈ U ∧ (U : Set X.toScheme) ⊆ nonvanishing E Set.univ := by
  obtain ⟨m, hm, φ, E, hdiv, hE, hxE, U, -, hU⟩ := (h.2 ⊤ (isAffineOpen_top _)).2 x trivial
  refine ⟨m, hm, φ, E, ⟨hdiv.1, fun P _ => hdiv.2 P trivial⟩,
    Finsupp.le_def.mpr fun P => hE P trivial, U, ?_, fun y hy => ?_⟩
  · change x ∈ (U : Set X.toScheme)
    rw [hU]
    exact hxE
  · rw [hU] at hy
    exact ⟨trivial, hy.2⟩

/-- Let `D` be an ample divisor. Then a positive multiple `m D` is free. Each multiple `n m D` with `n > 0` is also free. -/
theorem IsRelAmple.exists_isFree {D : Divisor ℤ X} (h : IsRelAmple D X.str) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, 0 < n → IsFree (((n * m : ℕ) : ℤ) • D) := by
  choose m hm φ E hdiv hE U hxU hU using h.exists_section
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X.toScheme))
    (fun x => (U x).isOpen) fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩
  refine ⟨∏ x ∈ t, m x, Finset.prod_pos fun x _ => hm x, fun n _ => ⟨h.1.natSMul _, fun y => ?_⟩⟩
  obtain ⟨x, hxt, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
  obtain ⟨c, hc⟩ : m x ∣ n * ∏ x ∈ t, m x := Dvd.dvd.mul_left (Finset.dvd_prod_of_mem m hxt) n
  refine ⟨φ x ^ c, (c : ℤ) • E x, ?_, ?_, ⟨trivial, fun P hP => ?_⟩⟩
  · rw [hc, Nat.cast_mul, mul_comm, ← smul_smul, ← smul_sub]
    exact (hdiv x).pow c
  · refine Finsupp.le_def.mpr fun P => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply]
    exact mul_nonneg (Nat.cast_nonneg c) (by simpa using Finsupp.le_def.mp (hE x) P)
  · rw [Finsupp.smul_apply, (hU x hy).2 P hP, smul_zero]

/-- A projective variety has a free ample divisor. -/
theorem IsProjective.exists_isFree (hX : IsProjective X) :
    ∃ D : Divisor ℤ X, IsRelAmple D X.str ∧ IsFree D := by
  obtain ⟨-, D, hD⟩ := hX
  obtain ⟨m, hm, hfree⟩ := hD.exists_isFree
  refine ⟨((1 * m : ℕ) : ℤ) • D, hD.natSMul (by omega), hfree 1 one_pos⟩

end MinimalModel
