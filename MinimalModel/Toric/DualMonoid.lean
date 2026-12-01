/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.Fan
import MinimalModel.ForMathlib.Gordan

/-!
# The dual monoid of a cone

The first step of the construction of the toric variety `X_Σ` of a fan (milestone S6, step A1). For a cone `σ` of `N_ℝ = ℝⁿ`, the dual monoid `S_σ = σ^∨ ∩ M` is the monoid of the lattice points `m` of `M = ℤⁿ` with `⟨m, v⟩ ≥ 0` for each `v ∈ σ` (`dualMonoid`). The pairing of `M` and `N_ℝ` is `⟨m, v⟩ = Σ mᵢ vᵢ`, the dot product `toNR m ⬝ᵥ v`. The monoid algebra `k[S_σ]` is the coordinate ring of the affine chart `U_σ` of `X_Σ`. The definitions follow Cox, Little and Schenck, Section 1.2.

## Main results

* `mem_dualMonoid_latticeCone`: for the cone of a finite set `S` of lattice points, `m ∈ S_σ` when `⟨m, u⟩ ≥ 0` for each `u ∈ S`.
* `IsRationalPolyhedral.fg_dualMonoid`, `Fan.fg_dualMonoid`: Gordan's lemma, the dual monoid of a rational polyhedral cone, in particular of a cone of a fan, is finitely generated (Cox, Little and Schenck, Proposition 1.2.17).
* `IsRationalPolyhedral.finiteType_dualMonoid`: so `k[S_σ]` is a finitely generated `k`-algebra.
* `dualMonoid_anti`, `dualMonoid_bot`, `dualMonoid_sup`: a bigger cone has a smaller dual monoid, the dual monoid of the zero cone is `M`, and the dual monoid of `σ + τ` is `S_σ ∩ S_τ`.
* `nsmul_mem_dualMonoid_iff`: the dual monoid is saturated.
-/

namespace MinimalModel.Toric

open scoped Matrix

variable {n : ℕ}

/-- The pairing `m ↦ ⟨m, u⟩ = Σ mᵢ uᵢ` of `M = ℤⁿ` with a lattice point `u` of `N`, as an additive map. -/
def pairingHom (u : Fin n → ℤ) : (Fin n → ℤ) →+ ℤ where
  toFun m := m ⬝ᵥ u
  map_zero' := zero_dotProduct u
  map_add' a b := add_dotProduct a b u

@[simp]
theorem pairingHom_apply (u m : Fin n → ℤ) : pairingHom u m = m ⬝ᵥ u := rfl

/-- The vector of a sum of lattice points is the sum of their vectors. -/
@[simp]
theorem toNR_add (v w : Fin n → ℤ) : toNR (v + w) = toNR v + toNR w := by
  funext i
  simp

/-- The vector of `k • v` is `k • toNR v`. -/
@[simp]
theorem toNR_nsmul (k : ℕ) (v : Fin n → ℤ) : toNR (k • v) = k • toNR v := by
  funext i
  simp

/-- The pairing of two lattice points, computed in `ℝ`, is the pairing in `ℤ`. -/
theorem toNR_dotProduct_toNR (m u : Fin n → ℤ) : toNR m ⬝ᵥ toNR u = ((m ⬝ᵥ u : ℤ) : ℝ) := by
  simp [dotProduct]

/-- The dual monoid `S_σ = σ^∨ ∩ M` of a cone `σ` of `N_ℝ`: the lattice points `m` of `M = ℤⁿ` with `⟨m, v⟩ = Σ mᵢ vᵢ ≥ 0` for each `v ∈ σ`. Its monoid algebra `k[S_σ]` is the coordinate ring of the affine chart `U_σ` of the toric variety. -/
def dualMonoid (σ : PointedCone ℝ (NR n)) : AddSubmonoid (Fin n → ℤ) where
  carrier := {m | ∀ v ∈ σ, 0 ≤ toNR m ⬝ᵥ v}
  add_mem' {a b} ha hb v hv := by
    rw [toNR_add, add_dotProduct]
    exact add_nonneg (ha v hv) (hb v hv)
  zero_mem' v _ := by simp

theorem mem_dualMonoid {σ : PointedCone ℝ (NR n)} {m : Fin n → ℤ} :
    m ∈ dualMonoid σ ↔ ∀ v ∈ σ, 0 ≤ toNR m ⬝ᵥ v :=
  Iff.rfl

/-- A bigger cone has a smaller dual monoid. -/
theorem dualMonoid_anti {σ τ : PointedCone ℝ (NR n)} (h : τ ≤ σ) : dualMonoid σ ≤ dualMonoid τ :=
  fun _ hm v hv => hm v (h hv)

/-- The dual monoid of the zero cone is all of `M`. -/
@[simp]
theorem dualMonoid_bot : dualMonoid (⊥ : PointedCone ℝ (NR n)) = ⊤ := by
  ext m
  simp only [AddSubmonoid.mem_top, iff_true, mem_dualMonoid]
  intro v hv
  rw [(Submodule.mem_bot _).mp hv, dotProduct_zero]

/-- The dual monoid of `σ + τ` is `S_σ ∩ S_τ`. -/
theorem dualMonoid_sup (σ τ : PointedCone ℝ (NR n)) :
    dualMonoid (σ ⊔ τ) = dualMonoid σ ⊓ dualMonoid τ := by
  refine le_antisymm (le_inf (dualMonoid_anti le_sup_left) (dualMonoid_anti le_sup_right)) ?_
  rintro m ⟨hσ, hτ⟩ v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
  rw [dotProduct_add]
  exact add_nonneg (hσ a ha) (hτ b hb)

/-- The dual monoid is saturated: if a positive multiple of `m` is in `S_σ`, so is `m`. -/
theorem nsmul_mem_dualMonoid_iff {σ : PointedCone ℝ (NR n)} {m : Fin n → ℤ} {k : ℕ} (hk : k ≠ 0) :
    k • m ∈ dualMonoid σ ↔ m ∈ dualMonoid σ := by
  refine forall₂_congr fun v _ => ?_
  rw [toNR_nsmul, smul_dotProduct, nsmul_eq_mul]
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  exact ⟨fun h => nonneg_of_mul_nonneg_right h hk', fun h => mul_nonneg hk'.le h⟩

/-- A lattice point `m` is in the dual monoid of the cone of a finite set `S` when `⟨m, u⟩ ≥ 0` for each `u ∈ S`. -/
theorem mem_dualMonoid_latticeCone {S : Finset (Fin n → ℤ)} {m : Fin n → ℤ} :
    m ∈ dualMonoid (latticeCone S) ↔ ∀ u ∈ S, 0 ≤ m ⬝ᵥ u := by
  constructor
  · intro hm u hu
    have h := hm _ (toNR_mem_latticeCone hu)
    rwa [toNR_dotProduct_toNR, Int.cast_nonneg_iff] at h
  · intro hm v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      rw [toNR_dotProduct_toNR, Int.cast_nonneg_iff]
      exact hm u hu
    | zero => simp
    | add x y _ _ hx hy =>
      rw [dotProduct_add]
      exact add_nonneg hx hy
    | smul a x _ hx =>
      rw [← Nonneg.coe_smul, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg a.2 hx

/-- The dual monoid of the cone of `S` is cut out by the pairings with the points of `S`. -/
theorem dualMonoid_latticeCone (S : Finset (Fin n → ℤ)) :
    dualMonoid (latticeCone S) = AddSubmonoid.nonnegLocus fun u : S => pairingHom u.1 := by
  ext m
  rw [mem_dualMonoid_latticeCone, AddSubmonoid.mem_nonnegLocus, Subtype.forall]
  rfl

/-- **Gordan's lemma** for the cone of a finite set of lattice points: its dual monoid is finitely generated. -/
theorem fg_dualMonoid_latticeCone (S : Finset (Fin n → ℤ)) : (dualMonoid (latticeCone S)).FG := by
  rw [dualMonoid_latticeCone]
  exact AddSubmonoid.fg_nonnegLocus _

/-- **Gordan's lemma** (Cox, Little and Schenck, Proposition 1.2.17): the dual monoid `S_σ = σ^∨ ∩ M` of a rational polyhedral cone `σ` is finitely generated. -/
theorem IsRationalPolyhedral.fg_dualMonoid {σ : PointedCone ℝ (NR n)} (h : IsRationalPolyhedral σ) :
    (dualMonoid σ).FG := by
  obtain ⟨S, rfl⟩ := h
  exact fg_dualMonoid_latticeCone S

/-- The dual monoid of a rational polyhedral cone is a finitely generated monoid. -/
theorem IsRationalPolyhedral.addMonoidFG_dualMonoid {σ : PointedCone ℝ (NR n)}
    (h : IsRationalPolyhedral σ) : AddMonoid.FG (dualMonoid σ) :=
  (AddMonoid.fg_iff_addSubmonoid_fg _).mpr h.fg_dualMonoid

/-- The monoid algebra `k[S_σ]` of the dual monoid of a rational polyhedral cone is a finitely generated `k`-algebra. -/
theorem IsRationalPolyhedral.finiteType_dualMonoid (k : Type*) [CommRing k]
    {σ : PointedCone ℝ (NR n)} (h : IsRationalPolyhedral σ) :
    Algebra.FiniteType k (AddMonoidAlgebra k (dualMonoid σ)) :=
  have := h.addMonoidFG_dualMonoid
  inferInstance

/-- **Gordan's lemma** for a fan: the dual monoid of each cone of the fan is finitely generated. -/
theorem Fan.fg_dualMonoid (F : Fan n) {σ : PointedCone ℝ (NR n)} (hσ : σ ∈ F.cones) :
    (dualMonoid σ).FG :=
  (F.rational σ hσ).fg_dualMonoid

end MinimalModel.Toric
