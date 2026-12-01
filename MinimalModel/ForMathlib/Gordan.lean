/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Int.Lemmas

/-!
# Gordan's lemma

Let `f i : ℤ^κ → ℤ`, for `i` in a finite type `ι`, be additive maps, with `κ` finite. The points `m` of `ℤ^κ` with `f i m ≥ 0` for each `i` form a submonoid (`AddSubmonoid.nonnegLocus f`), and this submonoid is finitely generated (`AddSubmonoid.fg_nonnegLocus`). This is Gordan's lemma: the lattice points of a rational polyhedral cone, given by finitely many integral inequalities, form a finitely generated monoid.

The proof reduces to the version of Gordan's lemma in Mathlib, `AddSubmonoid.fg_eqLocusM`: in a canonically ordered and well-quasi-ordered monoid such as `ℕ^ι × ℕ^κ × ℕ^κ` (Dickson's lemma), the locus where two additive maps agree is finitely generated. We write `m = p - q` with `p, q ∈ ℕ^κ`, and record the values `b i = f i m ≥ 0` in `ℕ^ι`. The triples `(b, p, q)` with `b i = f i (p - q)` for each `i` form such a locus, and its image under `(b, p, q) ↦ p - q` is the submonoid of `f`.

Mathlib has neither this form of Gordan's lemma nor the theorem of Minkowski and Weyl. These are general facts that can go upstream.
-/

namespace AddSubmonoid

variable {ι G : Type*} [AddCommGroup G]

/-- The points of `G` at which each of the additive maps `f i : G → ℤ` is nonnegative. For `G = ℤⁿ` and finitely many maps, these are the lattice points of a rational polyhedral cone. -/
def nonnegLocus (f : ι → G →+ ℤ) : AddSubmonoid G where
  carrier := {m | ∀ i, 0 ≤ f i m}
  add_mem' {a b} ha hb i := by
    rw [map_add]
    exact add_nonneg (ha i) (hb i)
  zero_mem' i := by rw [map_zero]

@[simp]
theorem mem_nonnegLocus {f : ι → G →+ ℤ} {m : G} : m ∈ nonnegLocus f ↔ ∀ i, 0 ≤ f i m :=
  Iff.rfl

/-- More maps cut out a smaller submonoid. -/
theorem nonnegLocus_comp_le {ι' : Type*} (f : ι → G →+ ℤ) (e : ι' → ι) :
    nonnegLocus f ≤ nonnegLocus (f ∘ e) :=
  fun _ hm i => hm (e i)

/-- The submonoid of `f` is saturated: if a positive multiple of `m` is in it, so is `m`. -/
theorem nsmul_mem_nonnegLocus_iff {f : ι → G →+ ℤ} {m : G} {k : ℕ} (hk : k ≠ 0) :
    k • m ∈ nonnegLocus f ↔ m ∈ nonnegLocus f := by
  simp only [mem_nonnegLocus, map_nsmul, nsmul_eq_mul]
  refine forall_congr' fun i => ?_
  have hk' : (0 : ℤ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  exact ⟨fun h => nonneg_of_mul_nonneg_right h hk', fun h => mul_nonneg hk'.le h⟩

/-- **Gordan's lemma**. Let `ι` and `κ` be finite, and let `f i : ℤ^κ → ℤ` be additive maps. Then the monoid of the points `m` of `ℤ^κ` with `f i m ≥ 0` for each `i` is finitely generated. -/
theorem fg_nonnegLocus {κ : Type*} [Finite ι] [Finite κ] (f : ι → (κ → ℤ) →+ ℤ) :
    (nonnegLocus f).FG := by
  let M := (ι → ℕ) × (κ → ℕ) × (κ → ℕ)
  let cκ : (κ → ℕ) →+ (κ → ℤ) := AddMonoidHom.compLeft (Nat.castAddMonoidHom ℤ) κ
  -- `d (b, p, q) = p - q`.
  let d : M →+ (κ → ℤ) :=
    cκ.comp ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)) -
      cκ.comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _))
  -- `F (b, p, q) = b` and `G (b, p, q) = (f i (p - q))ᵢ`.
  let F : M →+ (ι → ℤ) := (AddMonoidHom.compLeft (Nat.castAddMonoidHom ℤ) ι).comp (AddMonoidHom.fst _ _)
  let G : M →+ (ι → ℤ) := AddMonoidHom.pi fun i => (f i).comp d
  have hd : ∀ x : M, d x = fun j => (x.2.1 j : ℤ) - x.2.2 j := fun _ => rfl
  have key : nonnegLocus f = (AddMonoidHom.eqLocusM F G).map d := by
    ext m
    constructor
    · intro hm
      refine ⟨(fun i => (f i m).toNat, fun j => (m j).toNat, fun j => (-m j).toNat), ?_, ?_⟩
      · have hdm : d (fun i => (f i m).toNat, fun j => (m j).toNat, fun j => (-m j).toNat) = m := by
          rw [hd]
          funext j
          exact Int.toNat_sub_toNat_neg (m j)
        change F _ = G _
        funext i
        change ((f i m).toNat : ℤ) = f i (d _)
        rw [hdm, Int.toNat_of_nonneg (hm i)]
      · rw [hd]
        funext j
        exact Int.toNat_sub_toNat_neg (m j)
    · rintro ⟨x, hx, rfl⟩ i
      have hxi : F x i = G x i := congrFun hx i
      change ((x.1 i : ℕ) : ℤ) = f i (d x) at hxi
      rw [← hxi]
      exact Int.natCast_nonneg _
  rw [key]
  exact (AddSubmonoid.fg_eqLocusM F G).map d

end AddSubmonoid
