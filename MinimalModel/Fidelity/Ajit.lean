/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Fidelity: the finite arithmetic of Ajit's example for S57

The statement S57 (`NotEffectiveNonVanishing4`) is the negation of effective non-vanishing in dimension 4. Its source is Ajit, arXiv:2610.09270 v2, Theorem 1, with the witness `X = E⁴/⟨ρ⟩` of Section 4: `E` is the Fermat cubic curve, `ρ` an automorphism of order 3 of `E` that fixes the origin, `End(E) = ℤ[ζ]` with `ρ ↦ ζ`, and `ϖ = 1 - ζ`. The claim record of the source splits it into the parts AJ1 (the finite data over `𝔽₃` of Section 4.1), AJ2 (the traces, the Hilbert function and the singularities of Propositions 4.1 and 4.2) and AJ3 (Theorem 1 from them). This file checks in Lean the numbers that the paper states in AJ1 and AJ2. It uses only Mathlib: no declaration of the vocabulary of the library appears, and nothing here is about `E`, `E⁴` or `X` as varieties. Experiment E3 checks the same numbers in Python.

Here `ℤ[ζ]` is the ring `ℤ[X]/(X² + X + 1)` (`ZZeta`). The identities in `ζ` are proved in each commutative ring with an element `ζ` such that `ζ² + ζ + 1 = 0`, so they hold in `ZZeta`, in `ℚ(ζ₃)` and in `ℂ`.

What is checked, for AJ1:

* `|𝔽₃⁴| = 81` (`card_F3_four`).
* `W = {(a, b, a + b, a - b)}` has 9 vectors (`card_W`), and `q(t) = t₁² + t₂² + t₃² + t₄²` is zero on `W` (`q_wVec`).
* Each nonzero vector of `W` has exactly one zero coordinate (`card_zeros_wVec`), and each of the 4 positions is the zero coordinate of some nonzero vector of `W` (`exists_zero_wVec`).
* The reduction `ℤ[ζ] → 𝔽₃` with `ζ ↦ 1` has kernel `(ϖ)` (`ker_reduce`). It maps the matrix (4.1) to the matrix of `x ↦ (x₁, x₂, x₁ + x₂, x₁ - x₂)` (`map_isogenyMatrix`, `isogenyMatrix_zero_mulVec`), and this map sends `𝔽₃⁴` onto `W` (`range_reduce_isogenyMatrix_mulVec`).
* The row operations `R₃ - R₁ - R₂` and `R₄ - R₁ + R₂` have determinant 1 and turn (4.1) into `diag(1, 1, ϖ, ϖ)` (`rowOps_mul`, `det_rowOps`), so `det (4.1) = ϖ²` (`det_isogenyMatrix`). In `ℚ(ζ₃)`, the norm of `ϖ²` to `ℚ` is `3² = 9` (`norm_det_isogenyMatrix`).

What is checked, for AJ2:

* `(1 - ζ)² = -3ζ` (`one_sub_sq`, and `one_sub_zeta_sq` in `ZZeta`).
* `81 / (1 - ζ)⁴ = 9ζ` and `81 / (1 - ζ²)⁴ = 9ζ²` in a field where `3 ≠ 0` (`div_one_sub_pow_four`, `div_one_sub_sq_pow_four`). In a ring, the same as `9ζ (1 - ζ)⁴ = 81` (`mul_one_sub_pow_four`).
* For each integer `m`, `(9m⁴ + 81/(1 - ζ)⁴ + 81/(1 - ζ²)⁴) / 3 = 3(m⁴ - 1)` (`average_trace`, and `average_trace_cyclotomic` in `ℚ(ζ₃)`). In a ring, `9m⁴ + 9ζ + 9ζ² = 3 · 3(m⁴ - 1)` (`trace_sum`). At `m = 1` the value is 0 (`average_trace_one`).
* `D⁴ = 72` from the leading term: `3 · 4! = 72`, and `4! · 9 / 3 = 72` from `L⁴ = 4! · 9` and `deg π = 3` (`dFour_eq`).
* On the type `1/3(1, 1, 1, 1)`, the ages of `ρ` and `ρ²` are `4/3` and `8/3` (`age_one`, `age_two`), both more than 1 (`one_lt_age`), no power of `ρ` fixes a hyperplane (`no_pseudoReflection`), and the index `3 / gcd(3, 1 + 1 + 1 + 1)` of (3.6) is 3 (`index_eq`).

What is not checked. The file proves numbers, not the geometry that gives them their meaning in the paper. It does not prove that `End(E) = ℤ[ζ]`, that the fixed locus `F = A^ρ` of `A = E⁴` is `𝔽₃⁴`, that the isogeny `φ` of Section 4.1 has the matrix (4.1), or that the degree of `φ` is the norm of its determinant. It does not prove `h⁰(A, Lᵐ) = 9m⁴` ((3.2) and (3.3)), the holomorphic Lefschetz formula (3.4) that gives the traces, that `h⁰(X, mD)` is the average of the traces (Lemma 3.1, the descent of a linearized line bundle), the Reid-Tai criterion (3.5) that turns the ages into terminal singularities, or the index formula (3.6). So it does not prove `h⁰(X, D) = 0`, `D⁴ = 72` or that `X` is terminal with `3 K_X ∼ 0`; it proves that the arithmetic the paper uses to get them is right. It does not prove AJ3, and it does not prove S57: the Lean vocabulary has no abelian varieties, no quotients by a finite group and no Lefschetz formula. It is not a check F4 of S57: no declaration here mentions `NotEffectiveNonVanishing4` or `EffectiveNonVanishing`.
-/

open Polynomial

noncomputable section

namespace MinimalModel.Ajit

/-! ## AJ1: the plane `W` of `𝔽₃⁴` -/

/-- The vector `(a, b, a + b, a - b)` of `𝔽₃⁴`. -/
def wVec (a b : ZMod 3) : Fin 4 → ZMod 3 := ![a, b, a + b, a - b]

/-- The quadratic form `q(t) = t₁² + t₂² + t₃² + t₄²` on `𝔽₃⁴`. -/
def q (t : Fin 4 → ZMod 3) : ZMod 3 := ∑ i, t i ^ 2

/-- The plane `W = {(a, b, a + b, a - b) : a, b ∈ 𝔽₃}` of Section 4.1. -/
def W : Set (Fin 4 → ZMod 3) := Set.range fun p : ZMod 3 × ZMod 3 => wVec p.1 p.2

/-- AJ1: `|𝔽₃⁴| = 81`. -/
theorem card_F3_four : Fintype.card (Fin 4 → ZMod 3) = 81 := by simp

/-- AJ1: `q` is zero on `W`. -/
theorem q_wVec : ∀ a b : ZMod 3, q (wVec a b) = 0 := by decide

/-- The vector `(a, b, a + b, a - b)` determines `a` and `b`. -/
theorem wVec_injective : Function.Injective fun p : ZMod 3 × ZMod 3 => wVec p.1 p.2 := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [wVec] at h0 h1
  simp_all

/-- AJ1: `W` has 9 vectors. -/
theorem card_W : Nat.card W = 9 := by
  rw [W, Nat.card_range_of_injective wVec_injective, Nat.card_eq_fintype_card]
  simp

/-- AJ1: each nonzero vector of `W` has exactly one zero coordinate. -/
theorem card_zeros_wVec : ∀ a b : ZMod 3, (a, b) ≠ (0, 0) →
    (Finset.univ.filter fun i => wVec a b i = 0).card = 1 := by
  decide

/-- AJ1: each of the 4 positions is a zero coordinate of a nonzero vector of `W`. With `card_zeros_wVec`, it is the only zero coordinate of that vector. -/
theorem exists_zero_wVec : ∀ i : Fin 4, ∃ a b : ZMod 3, (a, b) ≠ (0, 0) ∧ wVec a b i = 0 := by
  decide

/-! ## AJ1: the matrix (4.1) and its row operations -/

section Matrix

variable {R : Type*} [CommRing R]

/-- The matrix (4.1) of Ajit, with `w` in place of `ϖ`. -/
def isogenyMatrix (w : R) : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 1, 1, w, 0; 1, -1, 0, w]

/-- The row operations `R₃ - R₁ - R₂` and `R₄ - R₁ + R₂`, as a matrix. -/
def rowOps : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, 0; 0, 1, 0, 0; -1, -1, 1, 0; -1, 1, 0, 1]

/-- AJ1: the row operations `R₃ - R₁ - R₂` and `R₄ - R₁ + R₂` turn (4.1) into `diag(1, 1, w, w)`. -/
theorem rowOps_mul (w : R) : rowOps * isogenyMatrix w = Matrix.diagonal ![1, 1, w, w] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rowOps, isogenyMatrix, Matrix.mul_apply, Fin.sum_univ_four]

/-- AJ1: the row operations have determinant 1. -/
theorem det_rowOps : (rowOps : Matrix (Fin 4) (Fin 4) R).det = 1 := by
  simp [rowOps, Matrix.det_succ_row_zero, Fin.sum_univ_succ]

/-- AJ1: the determinant of (4.1) is `w²`. -/
theorem det_isogenyMatrix (w : R) : (isogenyMatrix w).det = w ^ 2 := by
  have h := congrArg Matrix.det (rowOps_mul w)
  rw [Matrix.det_mul, det_rowOps, one_mul, Matrix.det_diagonal] at h
  rw [h]
  simp [Fin.prod_univ_four, sq]

/-- AJ1: with `w = 0` over `𝔽₃`, the matrix (4.1) is the map `x ↦ (x₁, x₂, x₁ + x₂, x₁ - x₂)`. -/
theorem isogenyMatrix_zero_mulVec (x : Fin 4 → ZMod 3) :
    (isogenyMatrix (0 : ZMod 3)).mulVec x = wVec (x 0) (x 1) := by
  ext i
  fin_cases i <;> simp [isogenyMatrix, wVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

/-- AJ1: the map `x ↦ (x₁, x₂, x₁ + x₂, x₁ - x₂)` sends `𝔽₃⁴` onto `W`. -/
theorem range_isogenyMatrix_zero_mulVec :
    Set.range (isogenyMatrix (0 : ZMod 3)).mulVec = W := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(x 0, x 1), (isogenyMatrix_zero_mulVec x).symm⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    refine ⟨![a, b, 0, 0], ?_⟩
    rw [isogenyMatrix_zero_mulVec]
    rfl

end Matrix

/-! ## AJ2: identities in `ζ` -/

section Ring

variable {R : Type*} [CommRing R] {ζ : R}

/-- AJ2: if `ζ² + ζ + 1 = 0`, then `(1 - ζ)² = -3ζ`. -/
theorem one_sub_sq (h : ζ ^ 2 + ζ + 1 = 0) : (1 - ζ) ^ 2 = -3 * ζ := by
  linear_combination h

/-- If `ζ² + ζ + 1 = 0`, then `ζ³ = 1`. -/
theorem cube_eq_one (h : ζ ^ 2 + ζ + 1 = 0) : ζ ^ 3 = 1 := by
  linear_combination (ζ - 1) * h

/-- If `ζ² + ζ + 1 = 0`, then `ζ²` has the same property. -/
theorem sq_sq_add (h : ζ ^ 2 + ζ + 1 = 0) : (ζ ^ 2) ^ 2 + ζ ^ 2 + 1 = 0 := by
  linear_combination (ζ ^ 2 - ζ + 1) * h

/-- AJ2, the trace of `ρ` in a ring: if `ζ² + ζ + 1 = 0`, then `9ζ (1 - ζ)⁴ = 81`. -/
theorem mul_one_sub_pow_four (h : ζ ^ 2 + ζ + 1 = 0) : 9 * ζ * (1 - ζ) ^ 4 = 81 := by
  calc 9 * ζ * (1 - ζ) ^ 4 = 9 * ζ * ((1 - ζ) ^ 2) ^ 2 := by ring
    _ = 81 * ζ ^ 3 := by rw [one_sub_sq h]; ring
    _ = 81 := by rw [cube_eq_one h]; ring

/-- AJ2, the sum of the traces in a ring: if `ζ² + ζ + 1 = 0`, then `9m⁴ + 9ζ + 9ζ² = 3 · 3(m⁴ - 1)`. -/
theorem trace_sum (h : ζ ^ 2 + ζ + 1 = 0) (m : R) :
    9 * m ^ 4 + 9 * ζ + 9 * ζ ^ 2 = 3 * (3 * (m ^ 4 - 1)) := by
  linear_combination 9 * h

end Ring

section Field

variable {K : Type*} [Field K] {ζ : K}

/-- If `3 ≠ 0` and `ζ² + ζ + 1 = 0`, then `ζ ≠ 1`. -/
theorem one_sub_ne_zero (h3 : (3 : K) ≠ 0) (h : ζ ^ 2 + ζ + 1 = 0) : 1 - ζ ≠ 0 := by
  intro h1
  obtain rfl : ζ = 1 := (sub_eq_zero.mp h1).symm
  exact h3 (by linear_combination h)

/-- AJ2: `Tr(ρ) = 81 / (1 - ζ)⁴ = 9ζ`, in a field where `3 ≠ 0`. -/
theorem div_one_sub_pow_four (h3 : (3 : K) ≠ 0) (h : ζ ^ 2 + ζ + 1 = 0) :
    81 / (1 - ζ) ^ 4 = 9 * ζ := by
  rw [div_eq_iff (pow_ne_zero 4 (one_sub_ne_zero h3 h)), mul_one_sub_pow_four h]

/-- AJ2: `Tr(ρ²) = 81 / (1 - ζ²)⁴ = 9ζ²`, in a field where `3 ≠ 0`. -/
theorem div_one_sub_sq_pow_four (h3 : (3 : K) ≠ 0) (h : ζ ^ 2 + ζ + 1 = 0) :
    81 / (1 - ζ ^ 2) ^ 4 = 9 * ζ ^ 2 :=
  div_one_sub_pow_four h3 (sq_sq_add h)

/-- AJ2: the average of the traces `(9m⁴ + 81/(1 - ζ)⁴ + 81/(1 - ζ²)⁴) / 3` is `3(m⁴ - 1)`, in a field where `3 ≠ 0`. -/
theorem average_trace (h3 : (3 : K) ≠ 0) (h : ζ ^ 2 + ζ + 1 = 0) (m : K) :
    (9 * m ^ 4 + 81 / (1 - ζ) ^ 4 + 81 / (1 - ζ ^ 2) ^ 4) / 3 = 3 * (m ^ 4 - 1) := by
  rw [div_one_sub_pow_four h3 h, div_one_sub_sq_pow_four h3 h, div_eq_iff h3]
  linear_combination 9 * h

end Field

/-! ## AJ2 in `ℚ(ζ₃)`, and the norm of AJ1 -/

section Cyclotomic

/-- The field `ℚ(ζ₃)`. -/
abbrev L3 : Type := CyclotomicField 3 ℚ

/-- `ℚ(ζ₃)` is the cyclotomic extension of `ℚ` of level 3. Instance search does not find the instance of Mathlib for `L3`, so it is given by name. -/
local instance : IsCyclotomicExtension {3} ℚ L3 :=
  CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero (n := 3) (K := ℚ)

/-- The primitive cube root of unity `ζ₃` of `ℚ(ζ₃)`. -/
abbrev ζ₃ : L3 := IsCyclotomicExtension.zeta 3 ℚ L3

/-- `ζ₃² + ζ₃ + 1 = 0`. -/
theorem zeta3_sq_add : ζ₃ ^ 2 + ζ₃ + 1 = 0 := by
  have := (IsCyclotomicExtension.zeta_spec 3 ℚ L3).geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one] at this
  linear_combination this

/-- AJ2 in `ℚ(ζ₃)`: for each integer `m`, the average of the traces is the integer `3(m⁴ - 1)`. -/
theorem average_trace_cyclotomic (m : ℤ) :
    (9 * (m : L3) ^ 4 + 81 / (1 - ζ₃) ^ 4 + 81 / (1 - ζ₃ ^ 2) ^ 4) / 3 =
      ((3 * (m ^ 4 - 1) : ℤ) : L3) := by
  rw [average_trace (by norm_num) zeta3_sq_add]
  push_cast
  ring

/-- AJ2 in `ℚ(ζ₃)`: at `m = 1` the average of the traces is 0. -/
theorem average_trace_one :
    (9 * (1 : L3) ^ 4 + 81 / (1 - ζ₃) ^ 4 + 81 / (1 - ζ₃ ^ 2) ^ 4) / 3 = 0 := by
  rw [average_trace (by norm_num) zeta3_sq_add]
  ring

/-- AJ1: the norm from `ℚ(ζ₃)` to `ℚ` of the determinant `ϖ²` of (4.1) is `3² = 9`. -/
theorem norm_det_isogenyMatrix : Algebra.norm ℚ (isogenyMatrix (1 - ζ₃)).det = 9 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hn : Algebra.norm ℚ (ζ₃ - 1) = 3 := by
    have := IsCyclotomicExtension.norm_zeta_sub_one_of_prime_ne_two (p := 3) (K := ℚ) (L := L3)
      (cyclotomic.irreducible_rat (by norm_num)) (by norm_num)
    exact_mod_cast this
  rw [det_isogenyMatrix, show (1 - ζ₃) ^ 2 = (ζ₃ - 1) ^ 2 by ring, map_pow, hn]
  norm_num

end Cyclotomic

/-! ## AJ1: the ring `ℤ[ζ]` and the reduction modulo `ϖ` -/

section ZZeta

/-- The ring `ℤ[ζ] = ℤ[X]/(X² + X + 1)`. -/
abbrev ZZeta : Type := AdjoinRoot (X ^ 2 + X + 1 : ℤ[X])

/-- The class `ζ` of `X` in `ℤ[ζ]`. -/
abbrev zeta : ZZeta := AdjoinRoot.root _

/-- `ζ² + ζ + 1 = 0` in `ℤ[ζ]`. -/
theorem zeta_sq_add : zeta ^ 2 + zeta + 1 = 0 := by
  have h := AdjoinRoot.mk_self (f := (X ^ 2 + X + 1 : ℤ[X]))
  rw [map_add, map_add, map_pow, AdjoinRoot.mk_X, map_one] at h
  exact h

/-- AJ2 in `ℤ[ζ]`: `(1 - ζ)² = -3ζ`. -/
theorem one_sub_zeta_sq : (1 - zeta) ^ 2 = -3 * zeta := one_sub_sq zeta_sq_add

/-- AJ2 in `ℤ[ζ]`: `9ζ (1 - ζ)⁴ = 81`. -/
theorem mul_one_sub_zeta_pow_four : 9 * zeta * (1 - zeta) ^ 4 = 81 :=
  mul_one_sub_pow_four zeta_sq_add

/-- The reduction `ℤ[ζ] → 𝔽₃` with `ζ ↦ 1`. -/
def reduce : ZZeta →+* ZMod 3 :=
  AdjoinRoot.lift (Int.castRingHom (ZMod 3)) 1 (by simp; decide)

/-- The reduction maps `ζ` to `1`. -/
theorem reduce_zeta : reduce zeta = 1 := AdjoinRoot.lift_root _

/-- The reduction maps `ϖ = 1 - ζ` to `0`. -/
theorem reduce_varpi : reduce (1 - zeta) = 0 := by simp [reduce_zeta]

/-- `3 = -ζ² ϖ²` in `ℤ[ζ]`, so `3 ∈ (ϖ)`. -/
theorem three_eq : (3 : ZZeta) = -zeta ^ 2 * (1 - zeta) ^ 2 := by
  rw [one_sub_zeta_sq]
  linear_combination (-3) * (zeta - 1) * zeta_sq_add

/-- AJ1: the kernel of the reduction `ℤ[ζ] → 𝔽₃` is the ideal `(ϖ)`. So the reduction is the map modulo `ϖ`. -/
theorem ker_reduce : RingHom.ker reduce = Ideal.span {1 - zeta} := by
  refine le_antisymm ?_ ((Ideal.span_le).mpr (by simpa using reduce_varpi))
  intro x hx
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  have hdvd : X - C 1 ∣ p - C (p.eval 1) := X_sub_C_dvd_sub_C_eval
  obtain ⟨g, hg⟩ := hdvd
  have hmk := congrArg (AdjoinRoot.mk (X ^ 2 + X + 1 : ℤ[X])) hg
  simp only [map_sub, map_mul, AdjoinRoot.mk_X, map_one, eq_intCast,
    map_intCast] at hmk
  have hred : reduce (AdjoinRoot.mk _ p) = ((p.eval 1 : ℤ) : ZMod 3) := by
    simp [reduce, AdjoinRoot.lift_mk, eval₂_at_one]
  rw [RingHom.mem_ker, hred, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  obtain ⟨c, hc⟩ := hx
  have h3 : (3 : ZZeta) ∈ Ideal.span {1 - zeta} :=
    Ideal.mem_span_singleton.mpr ⟨-zeta ^ 2 * (1 - zeta), by rw [three_eq]; ring⟩
  have hp : AdjoinRoot.mk _ p = (AdjoinRoot.mk _ p - ((p.eval 1 : ℤ) : ZZeta)) +
      (3 : ZZeta) * (c : ZZeta) := by
    rw [hc]; push_cast; ring
  rw [hp]
  refine Ideal.add_mem _ (Ideal.mem_span_singleton.mpr ⟨-AdjoinRoot.mk _ g, ?_⟩)
    (Ideal.mul_mem_right _ _ h3)
  rw [hmk]
  ring

/-- AJ1: the reduction modulo `ϖ` of the matrix (4.1) with `ϖ = 1 - ζ` is the matrix of `x ↦ (x₁, x₂, x₁ + x₂, x₁ - x₂)`. -/
theorem map_isogenyMatrix :
    (isogenyMatrix (1 - zeta)).map reduce = isogenyMatrix (0 : ZMod 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [isogenyMatrix, reduce_varpi]

/-- AJ1: the matrix (4.1) modulo `ϖ` sends `𝔽₃⁴` onto `W`. -/
theorem range_reduce_isogenyMatrix_mulVec :
    Set.range ((isogenyMatrix (1 - zeta)).map reduce).mulVec = W := by
  rw [map_isogenyMatrix, range_isogenyMatrix_zero_mulVec]

/-- AJ1 in `ℤ[ζ]`: the determinant of (4.1) is `ϖ²`. -/
theorem det_isogenyMatrix_zeta : (isogenyMatrix (1 - zeta)).det = (1 - zeta) ^ 2 :=
  det_isogenyMatrix _

end ZZeta

/-! ## AJ2: `D⁴` and the singularities -/

/-- AJ2: `D⁴ = 72`, from the leading term `3m⁴ = D⁴ m⁴ / 4!`, and again from `L⁴ = 4! · 9` and `deg π = 3`. -/
theorem dFour_eq : 3 * Nat.factorial 4 = 72 ∧ Nat.factorial 4 * 9 / 3 = 72 := by
  decide

/-- The age `∑ᵢ {j aᵢ / r}` of the `j`-th power of the generator of a cyclic quotient singularity `1/r(a₁, …, aₙ)`. -/
def age (r : ℕ) (a : List ℕ) (j : ℕ) : ℚ :=
  (a.map fun ai => (((j * ai) % r : ℕ) : ℚ) / r).sum

/-- AJ2: on `1/3(1, 1, 1, 1)` the age of `ρ` is `4/3`. -/
theorem age_one : age 3 [1, 1, 1, 1] 1 = 4 / 3 := by
  norm_num [age]

/-- AJ2: on `1/3(1, 1, 1, 1)` the age of `ρ²` is `8/3`. -/
theorem age_two : age 3 [1, 1, 1, 1] 2 = 8 / 3 := by
  norm_num [age]

/-- AJ2: both ages are more than 1. -/
theorem one_lt_age : ∀ j ∈ [1, 2], 1 < age 3 [1, 1, 1, 1] j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  rw [age_one, age_two]
  norm_num

/-- AJ2: no power `ρʲ`, `j = 1, 2`, of `1/3(1, 1, 1, 1)` is a pseudo-reflection: it moves all 4 coordinates. -/
theorem no_pseudoReflection : ∀ j ∈ [1, 2], ([1, 1, 1, 1].filter fun a => (j * a) % 3 ≠ 0).length = 4 := by
  decide

/-- AJ2: the index `r / gcd(r, a₁ + ⋯ + aₙ)` of (3.6) for `1/3(1, 1, 1, 1)` is 3. -/
theorem index_eq : 3 / Nat.gcd 3 (1 + 1 + 1 + 1) = 3 := by
  decide

end MinimalModel.Ajit
