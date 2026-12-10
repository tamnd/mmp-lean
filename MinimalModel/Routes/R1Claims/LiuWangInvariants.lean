/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Route R1: twelve invariants of Totaro's representation (part LW1)

This file checks the part LW1 of the claim record `claims/arXiv-2608-03258.yaml` of tamnd/mmp:
J. Liu and Y. Wang, "A klt generalized pair with infinitely generated canonical ring",
arXiv:2608.03258 v1, Lemma 5.4(1) and Step 2 of its proof, with (2.5), (5.1) and (5.2).

The group `U ≅ 𝔾ₐ⁴` acts on `K[x₁, ..., x₈, y₁, ..., y₈]` by `x_i ↦ x_i` and
`y_i ↦ y_i - t_i x_i`, where `t` runs over the row space `R` of the matrix of Theorem 2.4. For
`c ∈ K⁸` put `F_c = ∑ c_i y_i ∏_{j ≠ i} x_j`, as in (5.1). Lemma 5.4(1) says that the twelve
polynomials `x₁, ..., x₈, F_{c⁽¹⁾}, ..., F_{c⁽⁴⁾}`, with the vectors `c⁽ᵏ⁾` of (5.2), are
invariant under `U` and algebraically independent. The paper works over `ℂ`. The file works
over any field `K`.

The file has three steps.

* Step 1: the map `t` sends `F_c` to `F_c - (∑ c_i t_i) x₁ ⋯ x₈` (`act_invF`). So `F_c` is
  invariant when `c` is orthogonal to the rows (`act_invF_of_orth`).
* Step 2: the vectors `c⁽¹⁾, ..., c⁽⁴⁾` are orthogonal to the rows (`cvec_orth`) and linearly
  independent (`cvec_linearIndependent`).
* Step 3: the twelve invariants are algebraically independent (`algebraicIndependent_twelve`).
  Mathlib has no Jacobian criterion, so the proof uses a substitution instead. Let `L` be the
  field of fractions of `K[x₁, ..., x₈, z₁, ..., z₄]` and `ψ` the map to `L` with `x_i ↦ x_i`
  and `y_i ↦ w_i / ∏_{j ≠ i} x_j`, where `w = (0, 0, 0, z₁, 0, z₂, z₃, z₁ + z₂ + z₃ - z₄)`.
  Then `ψ(F_{c⁽ᵏ⁾}) = z_k`, so `ψ` after the evaluation at the twelve invariants is the
  inclusion of `K[x, z]` in `L`, which is injective.

What is not checked: Lemma 5.4(2), that the twelve invariants generate the ring of invariants,
Totaro's theorem (Theorem 2.4), the bundle of Section 5 and Theorem 1.1. The file checks the
explicit invariants that Proposition 5.5 uses.

## Main results

* `MinimalModel.LiuWang.act_invF_cvec`: the four polynomials `F_{c⁽ᵏ⁾}` are invariant.
* `MinimalModel.LiuWang.algebraicIndependent_twelve`: the twelve invariants are algebraically
  independent.
-/

open MvPolynomial

namespace MinimalModel.LiuWang

variable (K : Type*) [Field K]

/-- The coordinate `x_i` of `K[x_1, ..., x_8, y_1, ..., y_8]`. -/
noncomputable def x (i : Fin 8) : MvPolynomial (Fin 8 ⊕ Fin 8) K := X (Sum.inl i)

/-- The coordinate `y_i` of `K[x_1, ..., x_8, y_1, ..., y_8]`. -/
noncomputable def y (i : Fin 8) : MvPolynomial (Fin 8 ⊕ Fin 8) K := X (Sum.inr i)

/-- The polynomial `F_c = ∑ c_i y_i ∏_{j ≠ i} x_j` of (5.1). -/
noncomputable def invF (c : Fin 8 → K) : MvPolynomial (Fin 8 ⊕ Fin 8) K :=
  ∑ i, C (c i) * y K i * ∏ j ∈ Finset.univ.erase i, x K j

/-- The action (2.5) of `t`: `x_i ↦ x_i` and `y_i ↦ y_i - t_i x_i`. -/
noncomputable def act (t : Fin 8 → K) :
    MvPolynomial (Fin 8 ⊕ Fin 8) K →ₐ[K] MvPolynomial (Fin 8 ⊕ Fin 8) K :=
  aeval (Sum.elim (fun i => x K i) (fun i => y K i - C (t i) * x K i))

/-- Step 1: `t` sends `F_c` to `F_c - (∑ c_i t_i) x_1 ⋯ x_8`. -/
theorem act_invF (t c : Fin 8 → K) :
    act K t (invF K c) = invF K c - C (∑ i, c i * t i) * ∏ j, x K j := by
  have h : ∀ i, C (c i) * (y K i - C (t i) * x K i) * ∏ j ∈ Finset.univ.erase i, x K j
      = C (c i) * y K i * ∏ j ∈ Finset.univ.erase i, x K j - C (c i) * C (t i) * ∏ j, x K j := by
    intro i
    rw [← Finset.mul_prod_erase Finset.univ (x K) (Finset.mem_univ i)]
    ring
  have hx : ∀ j, aeval (Sum.elim (fun i => x K i) (fun i => y K i - C (t i) * x K i)) (x K j)
      = x K j := fun j => by simp [x]
  have hy : ∀ j, aeval (Sum.elim (fun i => x K i) (fun i => y K i - C (t i) * x K i)) (y K j)
      = y K j - C (t j) * x K j := fun j => by simp [y]
  simp only [invF, act, map_sum, map_mul, aeval_C, map_prod, hx, hy, algebraMap_eq]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, Finset.sum_mul]

/-- The vector `t` of Theorem 2.4 for `u = (a, b, c, d)`. -/
def totaroT (a b c d : K) : Fin 8 → K :=
  ![d, c + d, b + d, b + c + d, a + d, a + c + d, a + b + d, a + b + c + d]

/-- The rows of the matrix of Theorem 2.4. -/
def rows : Fin 4 → Fin 8 → K :=
  ![![0, 0, 0, 0, 1, 1, 1, 1], ![0, 0, 1, 1, 0, 0, 1, 1], ![0, 1, 0, 1, 0, 1, 0, 1],
    ![1, 1, 1, 1, 1, 1, 1, 1]]

/-- The vector `t` of Theorem 2.4 is the combination `a r₁ + b r₂ + c r₃ + d r₄` of the rows, so
the vectors `t` form the row space `R`. -/
theorem totaroT_eq (a b c d : K) :
    totaroT K a b c d = a • rows K 0 + b • rows K 1 + c • rows K 2 + d • rows K 3 := by
  funext i
  fin_cases i <;> simp [totaroT, rows] <;> ring

/-- Step 1: if `c` is orthogonal to the four rows, then `F_c` is invariant under `U`. -/
theorem act_invF_of_orth (c : Fin 8 → K) (hc : ∀ r, ∑ i, c i * rows K r i = 0)
    (a b c' d : K) : act K (totaroT K a b c' d) (invF K c) = invF K c := by
  have h : ∑ i, c i * totaroT K a b c' d i = 0 := by
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    have h3 := hc 3
    simp only [rows, Fin.sum_univ_eight] at h0 h1 h2 h3
    simp only [totaroT, Fin.sum_univ_eight]
    simp at h0 h1 h2 h3 ⊢
    linear_combination a * h0 + b * h1 + c' * h2 + d * h3
  rw [act_invF, h, map_zero, zero_mul, sub_zero]

/-- The four vectors `c⁽¹⁾, ..., c⁽⁴⁾` of (5.2). -/
def cvec : Fin 4 → Fin 8 → K :=
  ![![1, -1, -1, 1, 0, 0, 0, 0], ![1, -1, 0, 0, -1, 1, 0, 0], ![1, 0, -1, 0, -1, 0, 1, 0],
    ![1, -1, -1, 1, -1, 1, 1, -1]]

/-- Step 2: each `c⁽ᵏ⁾` is orthogonal to the four rows, so it is in `R^⊥`. -/
theorem cvec_orth (k r : Fin 4) : ∑ i, cvec K k i * rows K r i = 0 := by
  fin_cases k <;> fin_cases r <;> simp [cvec, rows, Fin.sum_univ_eight] <;> ring

/-- Step 2: the vectors `c⁽¹⁾, ..., c⁽⁴⁾` are linearly independent. -/
theorem cvec_linearIndependent : LinearIndependent K (cvec K) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e3 := congrFun hg 3
  have e5 := congrFun hg 5
  have e6 := congrFun hg 6
  have e7 := congrFun hg 7
  simp [Fin.sum_univ_four, cvec] at e3 e5 e6 e7
  have g0 : g 0 = 0 := by linear_combination e3 - e7
  have g1 : g 1 = 0 := by linear_combination e5 - e7
  have g2 : g 2 = 0 := by linear_combination e6 - e7
  intro i
  fin_cases i
  exacts [g0, g1, g2, e7]

/-- Step 1 for the four invariants of (5.2). -/
theorem act_invF_cvec (k : Fin 4) (a b c d : K) :
    act K (totaroT K a b c d) (invF K (cvec K k)) = invF K (cvec K k) :=
  act_invF_of_orth K _ (cvec_orth K k) a b c d

/-- The twelve invariants `x_1, ..., x_8, F_{c⁽¹⁾}, ..., F_{c⁽⁴⁾}` of Lemma 5.4(1). -/
noncomputable def twelve : Fin 8 ⊕ Fin 4 → MvPolynomial (Fin 8 ⊕ Fin 8) K :=
  Sum.elim (x K) (fun k => invF K (cvec K k))

/-- The ring `K[x₁, ..., x₈, z₁, ..., z₄]` of step 3. -/
abbrev RingXZ := MvPolynomial (Fin 8 ⊕ Fin 4) K

/-- The field of fractions of `K[x₁, ..., x₈, z₁, ..., z₄]`. -/
abbrev FieldXZ := FractionRing (RingXZ K)

/-- Step 3: the twelve invariants are algebraically independent over `K`. -/
theorem algebraicIndependent_twelve : AlgebraicIndependent K (twelve K) := by
  rw [algebraicIndependent_iff_injective_aeval]
  let xs : Fin 8 → FieldXZ K := fun i => algebraMap (RingXZ K) (FieldXZ K) (X (Sum.inl i))
  let zs : Fin 4 → FieldXZ K := fun k => algebraMap (RingXZ K) (FieldXZ K) (X (Sum.inr k))
  let w : Fin 8 → FieldXZ K := ![0, 0, 0, zs 0, 0, zs 1, zs 2, zs 0 + zs 1 + zs 2 - zs 3]
  let ψ : MvPolynomial (Fin 8 ⊕ Fin 8) K →ₐ[K] FieldXZ K :=
    aeval (Sum.elim xs (fun i => w i / ∏ j ∈ Finset.univ.erase i, xs j))
  have hinj : Function.Injective (algebraMap (RingXZ K) (FieldXZ K)) :=
    IsFractionRing.injective (RingXZ K) (FieldXZ K)
  have hxs : ∀ j, xs j ≠ 0 := fun j =>
    (map_ne_zero_iff _ hinj).mpr (X_ne_zero _)
  have hP : ∀ i, ∏ j ∈ Finset.univ.erase i, xs j ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mpr fun j _ => hxs j
  have hcomp : ψ.comp (aeval (twelve K)) = IsScalarTower.toAlgHom K (RingXZ K) (FieldXZ K) := by
    apply MvPolynomial.algHom_ext
    rintro (i | k)
    · simp [ψ, twelve, x, xs, IsScalarTower.coe_toAlgHom']
    · simp only [AlgHom.comp_apply, aeval_X, twelve, Sum.elim_inr, invF, map_sum, map_mul,
        map_prod, ψ, y, x, aeval_C, Sum.elim_inl, IsScalarTower.coe_toAlgHom']
      have key : ∀ i, algebraMap K (FieldXZ K) (cvec K k i) *
          (w i / ∏ j ∈ Finset.univ.erase i, xs j) * ∏ j ∈ Finset.univ.erase i, xs j
          = algebraMap K (FieldXZ K) (cvec K k i) * w i := fun i => by
        rw [mul_assoc, div_mul_cancel₀ _ (hP i)]
      simp only [key]
      fin_cases k <;> simp [Fin.sum_univ_eight, cvec, w, zs] <;> ring
  have h : Function.Injective (ψ.comp (aeval (twelve K))) := by
    rw [hcomp, IsScalarTower.coe_toAlgHom']
    exact hinj
  rw [AlgHom.coe_comp] at h
  exact h.of_comp

end MinimalModel.LiuWang
