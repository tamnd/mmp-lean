/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.ConeClosed
import MinimalModel.Toric.DualMonoid

/-!
# Faces and the separation lemma

This file is step A2 of milestone S6, the toric variety `X_Σ` of a fan as a scheme. It proves the two facts of convex geometry that the gluing of the affine charts `U_σ = Spec k[S_σ]` needs: Proposition 1.2.13 (each face of a rational polyhedral cone is cut out by a lattice point of the dual cone, and the semigroup of the face is a localization of the semigroup of the cone) and Lemma 1.3.16 (the separation lemma) of Cox, Little and Schenck.

The lattice is `N = ℤⁿ` and its dual is `M = ℤⁿ`, with the pairing `⟨m, u⟩ = Σ mᵢ uᵢ` (`pairing`). For a cone `σ` of `N_ℝ`, `S_σ = σ^∨ ∩ M` is the additive monoid of the lattice points `m` with `⟨m, u⟩ ≥ 0` on `σ` (`dualMonoid`, from `MinimalModel/Toric/DualMonoid.lean`).

## The separation

Let `σ` and `σ'` be rational polyhedral cones that meet in a face `τ = σ ∩ σ'` of each. Then there is a lattice point `m` with `m ≥ 0` on `σ`, `m ≤ 0` on `σ'`, and `τ = σ ∩ m^⊥ = σ' ∩ m^⊥` (`exists_separating_of_isFaceOf`). The proof has two steps.

1. A real form (`exists_linearMap_separating`). For a generator `v` of `σ` outside `τ`, the point `-v` is not in `σ - σ'`: if `-v = a - b`, then `b = a + v ∈ σ ∩ σ' = τ`, and `v ∈ τ` since `τ` is a face of `σ`. Farkas' lemma (`exists_linearMap_of_notMem_hull`) for the finitely generated cone `σ - σ'` gives a form that is nonnegative on `σ`, nonpositive on `σ'` and positive at `v`. In the same way, for a generator `v` of `σ'` outside `τ`, there is such a form that is negative at `v`. The sum of these forms is positive at the generators of `σ` outside `τ`, negative at the generators of `σ'` outside `τ`, and zero on `τ`.
2. Rationality (`exists_int_of_real`). The form of step 1 satisfies finitely many equations `⟨c, z⟩ = 0` and strict inequalities `⟨c, p⟩ > 0` with integral `z` and `p`. Let `b₁, …, b_k` be a basis over `ℚ` of the `ℚ`-span of the coordinates of `c`, and write `cᵢ = Σ_l a_{il} b_l` with `a_{il} ∈ ℚ`. For an integral `z`, `⟨c, z⟩ = Σ_l b_l w_l(z)` with `w_l(z) = Σᵢ a_{il} zᵢ ∈ ℚ`, so `⟨c, z⟩ = 0` gives `w_l(z) = 0` for each `l`, since the `b_l` are independent over `ℚ`. So for each `r ∈ ℝ^k`, the vector `c(r)ᵢ = Σ_l a_{il} r_l` satisfies the equations, and it satisfies the strict inequalities for `r` in an open set that contains `b`. Since `ℚ^k` is dense in `ℝ^k`, there is a rational `r` in the open set, and `c(r)` is rational. Clearing denominators gives an integral vector.

For a face `τ` of `σ`, the pair `σ, τ` meets in `τ`, which is a face of both, so this gives a lattice point `m ∈ S_σ` with `τ = σ ∩ m^⊥` (`exists_mem_dualMonoid_of_isFaceOf`).

## The semigroups

Let `m ∈ S_σ` with `τ = σ ∩ m^⊥`. Then a lattice point `m'` is in `S_τ` exactly when `m' + k m ∈ S_σ` for some `k : ℕ` (`mem_dualMonoid_iff_of_eq_inf_ker`): the pairing of `m` with a generator of `σ` outside `τ` is a positive integer, so at least one. So `S_τ = S_σ + ℕ(-m)` (`dualMonoid_eq_sup_multiples`). For two cones `σ, σ'` of a fan, with `m` from the separation, this gives `S_{σ ∩ σ'} = S_σ + S_σ'` (`Fan.dualMonoid_inf`).

## Main definitions

* `pairing`: the pairing of `M = ℤⁿ` with `N_ℝ`, as a linear form in the second argument. `mem_dualMonoid_iff_pairing` describes `S_σ` with it.

## Main results

* `exists_int_of_real`: a real solution of finitely many integral equations and strict inequalities gives an integral one.
* `exists_separating_of_isFaceOf`, `Fan.exists_separating`: the separation lemma (Cox, Little and Schenck, Lemma 1.3.16).
* `exists_mem_dualMonoid_of_isFaceOf`: each face of a rational polyhedral cone is `σ ∩ m^⊥` for a lattice point `m ∈ S_σ` (Cox, Little and Schenck, Proposition 1.2.13 (a)).
* `isFace_iff_isFaceOf`: the faces of Mathlib of a rational polyhedral cone are exposed.
* `mem_dualMonoid_iff_of_eq_inf_ker`, `dualMonoid_eq_sup_multiples`: `S_τ = S_σ + ℕ(-m)` (Cox, Little and Schenck, Proposition 1.3.16 (b) and the proof of Proposition 1.3.17).
* `dualMonoid_inf_of_isFaceOf`, `Fan.dualMonoid_inf`: `S_{σ ∩ σ'} = S_σ + S_σ'` (Cox, Little and Schenck, Lemma 1.3.16 (c)).
-/

open Finset

namespace MinimalModel.Toric

variable {n : ℕ}

section Rational

/-- A rational vector has a positive multiple that is integral. -/
theorem exists_int_smul_eq (q : Fin n → ℚ) :
    ∃ d : ℚ, 0 < d ∧ ∃ m : Fin n → ℤ, ∀ i, (m i : ℚ) = d * q i := by
  classical
  refine ⟨∏ j, ((q j).den : ℚ), Finset.prod_pos fun j _ => by exact_mod_cast (q j).pos,
    fun i => (q i).num * ∏ j ∈ univ.erase i, ((q j).den : ℤ), fun i => ?_⟩
  rw [← Finset.mul_prod_erase univ (fun j => ((q j).den : ℚ)) (mem_univ i), mul_right_comm,
    Rat.den_mul_eq_num]
  push_cast
  rfl

/-- **Rational points of a real solution set.** Let `c ∈ ℝⁿ` satisfy `Σ cᵢ zᵢ = 0` for `z` in a finite set `Z` of lattice points and `Σ cᵢ pᵢ > 0` for `p` in a finite set `P` of lattice points. Then a lattice point `m` satisfies the same equations and inequalities. The set of solutions is a nonempty open subset of a subspace defined over `ℚ`; the proof finds a rational point in it with a basis over `ℚ` of the span of the coordinates of `c` and the density of `ℚ^k` in `ℝ^k` (see the module docstring). -/
theorem exists_int_of_real (c : Fin n → ℝ) (Z P : Finset (Fin n → ℤ))
    (hZ : ∀ z ∈ Z, ∑ i, c i * z i = 0) (hP : ∀ p ∈ P, 0 < ∑ i, c i * p i) :
    ∃ m : Fin n → ℤ, (∀ z ∈ Z, ∑ i, m i * z i = 0) ∧ ∀ p ∈ P, 0 < ∑ i, m i * p i := by
  classical
  set V := Submodule.span ℚ (Set.range c)
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range c)
  set b := Module.finBasis ℚ V
  set k := Module.finrank ℚ V
  -- the coordinates `a i` of `c i` in the basis `b`
  let a : Fin n → Fin k → ℚ := fun i => b.repr ⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hc : ∀ i, c i = ∑ l, (a i l : ℝ) * (b l : ℝ) := by
    intro i
    have h := congrArg Subtype.val (b.sum_repr ⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def] at h
    exact h.symm
  have hsum : ∀ v : Fin n → ℤ,
      ∑ i, c i * v i = ∑ l, (b l : ℝ) * ((∑ i, a i l * v i : ℚ) : ℝ) := by
    intro v
    simp only [hc, Finset.sum_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  -- the equations hold for each coordinate, since the `b l` are independent over `ℚ`
  have hZ' : ∀ z ∈ Z, ∀ l, (∑ i, a i l * z i : ℚ) = 0 := by
    intro z hz
    have h0 : ∑ l, (∑ i, a i l * z i) • b l = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def, ZeroMemClass.coe_zero]
      rw [← hZ z hz, hsum]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    exact Fintype.linearIndependent_iff.mp b.linearIndependent _ h0
  -- the open set of the coordinates `r` for which the inequalities hold
  let U : Set (Fin k → ℝ) := {r | ∀ p ∈ P, 0 < ∑ l, r l * ((∑ i, a i l * p i : ℚ) : ℝ)}
  have hU : IsOpen U := by
    have : U = ⋂ p ∈ P, {r : Fin k → ℝ | 0 < ∑ l, r l * ((∑ i, a i l * p i : ℚ) : ℝ)} := by
      ext r
      simp [U]
    rw [this]
    exact isOpen_biInter_finset fun p _ => isOpen_lt continuous_const (by fun_prop)
  have hbU : (fun l => (b l : ℝ)) ∈ U := fun p hp => by
    have := hP p hp
    rw [hsum] at this
    exact this
  obtain ⟨r, hr⟩ := (DenseRange.piMap fun _ : Fin k => Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open
    hU ⟨_, hbU⟩
  -- the rational vector with the coordinates `r`
  let q : Fin n → ℚ := fun i => ∑ l, a i l * r l
  have hq : ∀ v : Fin n → ℤ, ∑ i, q i * v i = ∑ l, r l * (∑ i, a i l * v i) := by
    intro v
    simp only [q, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨d, hd, m, hm⟩ := exists_int_smul_eq q
  have hm' : ∀ v : Fin n → ℤ, ((∑ i, m i * v i : ℤ) : ℚ) = d * ∑ i, q i * v i := by
    intro v
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hm i, mul_assoc]
  refine ⟨m, fun z hz => ?_, fun p hp => ?_⟩
  · have h := hm' z
    rw [hq] at h
    simp only [hZ' z hz, mul_zero, Finset.sum_const_zero] at h
    exact_mod_cast h
  · have hpos : 0 < ∑ i, q i * p i := by
      rw [hq]
      have := hr p hp
      simp only [Pi.map_apply] at this
      exact_mod_cast this
    have : (0 : ℚ) < ((∑ i, m i * p i : ℤ) : ℚ) := by
      rw [hm' p]
      exact mul_pos hd hpos
    exact_mod_cast this

end Rational

/-- The pairing `⟨m, u⟩ = Σ mᵢ uᵢ` of a lattice point `m` of `M = ℤⁿ` with a vector `u` of `N_ℝ`, as a linear form in `u`. It is additive in `m`. -/
noncomputable def pairing : (Fin n → ℤ) →+ (NR n →ₗ[ℝ] ℝ) where
  toFun m := linearForm (toNR m)
  map_zero' := LinearMap.ext fun u => by simp
  map_add' m m' := LinearMap.ext fun u => by simp [Finset.sum_add_distrib, add_mul]

theorem pairing_apply (m : Fin n → ℤ) (u : NR n) : pairing m u = ∑ i, (m i : ℝ) * u i := rfl

/-- The pairing of two lattice points is the integer `m ⬝ᵥ v`. -/
theorem pairing_toNR (m v : Fin n → ℤ) : pairing m (toNR v) = ((m ⬝ᵥ v : ℤ) : ℝ) := by
  simp [pairing_apply, dotProduct]

/-- The pairing is the dot product `toNR m ⬝ᵥ u` of `dualMonoid`. -/
theorem pairing_eq_dotProduct (m : Fin n → ℤ) (u : NR n) : pairing m u = toNR m ⬝ᵥ u := rfl

/-- A lattice point `m` is in `S_σ` when `⟨m, u⟩ ≥ 0` for each `u ∈ σ`, with the pairing as a linear form. -/
theorem mem_dualMonoid_iff_pairing {σ : PointedCone ℝ (NR n)} {m : Fin n → ℤ} :
    m ∈ dualMonoid σ ↔ ∀ u ∈ σ, 0 ≤ pairing m u := Iff.rfl

/-- A linear form that is nonnegative on a set is nonnegative on its conic hull. -/
theorem nonneg_of_mem_hull {E : Type*} [AddCommGroup E] [Module ℝ E] {g : E →ₗ[ℝ] ℝ}
    {s : Set E} (h : ∀ x ∈ s, 0 ≤ g x) {x : E} (hx : x ∈ PointedCone.hull ℝ s) : 0 ≤ g x := by
  simpa using le_of_mem_hull (m := 0) (m' := g) (by simpa using h) hx

/-- A linear form that is nonpositive on a set is nonpositive on its conic hull. -/
theorem nonpos_of_mem_hull {E : Type*} [AddCommGroup E] [Module ℝ E] {g : E →ₗ[ℝ] ℝ}
    {s : Set E} (h : ∀ x ∈ s, g x ≤ 0) {x : E} (hx : x ∈ PointedCone.hull ℝ s) : g x ≤ 0 := by
  simpa using le_of_mem_hull (m := g) (m' := 0) (by simpa using h) hx

section Separation

/-- Let `g` be nonnegative on a set `s`. A point `x` of the conic hull of `s` with `g x = 0` is in the conic hull of the points of `s` where `g` vanishes. -/
theorem mem_hull_of_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {g : E →ₗ[ℝ] ℝ}
    {s : Set E} (hs : ∀ x ∈ s, 0 ≤ g x) {x : E} (hx : x ∈ PointedCone.hull ℝ s) (hgx : g x = 0) :
    x ∈ PointedCone.hull ℝ {y | y ∈ s ∧ g y = 0} := by
  have key : 0 ≤ g x ∧ (g x = 0 → x ∈ PointedCone.hull ℝ {y | y ∈ s ∧ g y = 0}) := by
    clear hgx
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨hs y hy, fun h => Submodule.subset_span ⟨hy, h⟩⟩
    | zero => exact ⟨by simp, fun _ => zero_mem _⟩
    | add y z _ _ hy hz =>
      rw [map_add]
      refine ⟨add_nonneg hy.1 hz.1, fun h => add_mem (hy.2 (by linarith [hy.1, hz.1]))
        (hz.2 (by linarith [hy.1, hz.1]))⟩
    | smul a y _ hy =>
      rw [← Nonneg.coe_smul, map_smul, smul_eq_mul]
      refine ⟨mul_nonneg a.2 hy.1, fun h => ?_⟩
      rcases mul_eq_zero.mp h with h0 | h0
      · rw [h0, zero_smul]
        exact zero_mem _
      · exact PointedCone.smul_mem _ a.2 (hy.2 h0)
  exact key.2 hgx

/-- **Farkas' lemma for a difference of cones.** Let `x` be a point that is not of the form `a - b` with `a` in the cone of `S` and `b` in the cone of `S'`. Then a linear form is nonnegative on the cone of `S`, nonpositive on the cone of `S'`, and negative at `x`. -/
theorem exists_linearMap_of_notMem_sub {S S' : Finset (Fin n → ℤ)} {x : NR n}
    (hx : ∀ a ∈ latticeCone S, ∀ b ∈ latticeCone S', x ≠ a - b) :
    ∃ g : NR n →ₗ[ℝ] ℝ, (∀ a ∈ latticeCone S, 0 ≤ g a) ∧ (∀ b ∈ latticeCone S', g b ≤ 0) ∧
      g x < 0 := by
  have hfin : (toNR '' (S : Set (Fin n → ℤ)) ∪ (fun y => -y) '' (toNR '' (S' : Set (Fin n → ℤ)))).Finite :=
    ((S.finite_toSet.image _).union ((S'.finite_toSet.image _).image _))
  have hnot : x ∉ PointedCone.hull ℝ
      (toNR '' (S : Set (Fin n → ℤ)) ∪ (fun y => -y) '' (toNR '' (S' : Set (Fin n → ℤ)))) := by
    have hneg : ∀ z ∈ Submodule.span (Nonneg ℝ)
        ((fun y => -y) '' (toNR '' (S' : Set (Fin n → ℤ)))), -z ∈ latticeCone S' := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨t, ht, rfl⟩ := hy
        rw [neg_neg]
        exact Submodule.subset_span ht
      | zero => rw [neg_zero]; exact zero_mem _
      | add y w _ _ hy hw => rw [neg_add]; exact add_mem hy hw
      | smul a y _ hy => rw [← smul_neg]; exact Submodule.smul_mem _ a hy
    intro h
    rw [PointedCone.hull, Submodule.span_union] at h
    obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.mp h
    exact hx a ha (-z) (hneg z hz) (by rw [sub_neg_eq_add])
  obtain ⟨g, hg, hgx⟩ := exists_linearMap_of_notMem_hull hfin hnot
  refine ⟨g, fun a ha => ?_, fun b hb => ?_, hgx⟩
  · exact nonneg_of_mem_hull (fun y hy => hg y (Or.inl hy)) ha
  · refine nonpos_of_mem_hull (fun y hy => ?_) hb
    have := hg (-y) (Or.inr ⟨y, hy, rfl⟩)
    rw [map_neg] at this
    linarith

/-- **The separation lemma, with a real form.** Let the cones of `S` and `S'` meet in a face `τ` of each. Then there is a linear form that is nonnegative on the cone of `S`, nonpositive on the cone of `S'`, positive at the points of `S` outside `τ` and negative at the points of `S'` outside `τ`. -/
theorem exists_linearMap_separating {S S' : Finset (Fin n → ℤ)}
    (h : (latticeCone S ⊓ latticeCone S').IsFaceOf (latticeCone S))
    (h' : (latticeCone S ⊓ latticeCone S').IsFaceOf (latticeCone S')) :
    ∃ f : NR n →ₗ[ℝ] ℝ, (∀ a ∈ latticeCone S, 0 ≤ f a) ∧ (∀ b ∈ latticeCone S', f b ≤ 0) ∧
      (∀ v ∈ S, toNR v ∉ latticeCone S ⊓ latticeCone S' → 0 < f (toNR v)) ∧
      (∀ v ∈ S', toNR v ∉ latticeCone S ⊓ latticeCone S' → f (toNR v) < 0) := by
  classical
  set τ := latticeCone S ⊓ latticeCone S'
  have H₁ : ∀ v, ∃ g : NR n →ₗ[ℝ] ℝ, (∀ a ∈ latticeCone S, 0 ≤ g a) ∧
      (∀ b ∈ latticeCone S', g b ≤ 0) ∧ (v ∈ S → toNR v ∉ τ → 0 < g (toNR v)) := by
    intro v
    by_cases hv : v ∈ S ∧ toNR v ∉ τ
    · have hv' : toNR v ∈ latticeCone S := toNR_mem_latticeCone hv.1
      obtain ⟨g, h1, h2, h3⟩ := exists_linearMap_of_notMem_sub (S := S) (S' := S')
        (x := -toNR v) fun a ha b hb hab => hv.2 <| by
          have hb' : toNR v + a = b := by
            rw [← sub_eq_zero, show toNR v + a - b = -(-toNR v - (a - b)) by abel, hab, sub_self,
              neg_zero]
          have hτ : toNR v + a ∈ τ := Submodule.mem_inf.mpr ⟨add_mem hv' ha, by rw [hb']; exact hb⟩
          exact h.mem_of_add_mem_left hv' ha hτ
      refine ⟨g, h1, h2, fun _ _ => ?_⟩
      rw [map_neg] at h3
      linarith
    · exact ⟨0, fun _ _ => le_rfl, fun _ _ => le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hv⟩
  have H₂ : ∀ v, ∃ g : NR n →ₗ[ℝ] ℝ, (∀ a ∈ latticeCone S, 0 ≤ g a) ∧
      (∀ b ∈ latticeCone S', g b ≤ 0) ∧ (v ∈ S' → toNR v ∉ τ → g (toNR v) < 0) := by
    intro v
    by_cases hv : v ∈ S' ∧ toNR v ∉ τ
    · have hv' : toNR v ∈ latticeCone S' := toNR_mem_latticeCone hv.1
      obtain ⟨g, h1, h2, h3⟩ := exists_linearMap_of_notMem_sub (S := S) (S' := S')
        (x := toNR v) fun a ha b hb hab => hv.2 <| by
          have ha' : toNR v + b = a := by rw [hab, sub_add_cancel]
          have hτ : toNR v + b ∈ τ := Submodule.mem_inf.mpr ⟨by rw [ha']; exact ha, add_mem hv' hb⟩
          exact h'.mem_of_add_mem_left hv' hb hτ
      exact ⟨g, h1, h2, fun _ _ => h3⟩
    · exact ⟨0, fun _ _ => le_rfl, fun _ _ => le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hv⟩
  choose g₁ hg₁ hg₁' hg₁v using H₁
  choose g₂ hg₂ hg₂' hg₂v using H₂
  have hf : ∀ x, (∑ v ∈ S, g₁ v + ∑ v ∈ S', g₂ v) x = ∑ v ∈ S, g₁ v x + ∑ v ∈ S', g₂ v x :=
    fun x => by simp
  refine ⟨∑ v ∈ S, g₁ v + ∑ v ∈ S', g₂ v, fun a ha => ?_, fun b hb => ?_, fun v hv hvτ => ?_,
    fun v hv hvτ => ?_⟩
  · rw [hf]
    exact add_nonneg (Finset.sum_nonneg fun w _ => hg₁ w a ha)
      (Finset.sum_nonneg fun w _ => hg₂ w a ha)
  · rw [hf]
    exact add_nonpos (Finset.sum_nonpos fun w _ => hg₁' w b hb)
      (Finset.sum_nonpos fun w _ => hg₂' w b hb)
  · have hv' : toNR v ∈ latticeCone S := toNR_mem_latticeCone hv
    rw [hf]
    have h1 : g₁ v (toNR v) ≤ ∑ w ∈ S, g₁ w (toNR v) :=
      Finset.single_le_sum (fun w _ => hg₁ w _ hv') hv
    have h2 : 0 ≤ ∑ w ∈ S', g₂ w (toNR v) := Finset.sum_nonneg fun w _ => hg₂ w _ hv'
    linarith [hg₁v v hv hvτ]
  · have hv' : toNR v ∈ latticeCone S' := toNR_mem_latticeCone hv
    rw [hf]
    have h1 : -g₂ v (toNR v) ≤ ∑ w ∈ S', -g₂ w (toNR v) :=
      Finset.single_le_sum (f := fun w => -g₂ w (toNR v))
        (fun w _ => neg_nonneg.mpr (hg₂' w _ hv')) hv
    rw [Finset.sum_neg_distrib] at h1
    have h2 : ∑ w ∈ S, g₁ w (toNR v) ≤ 0 := Finset.sum_nonpos fun w _ => hg₁' w _ hv'
    linarith [hg₂v v hv hvτ]

/-- **The separation lemma** (Cox, Little and Schenck, Lemma 1.3.16 (a), and Proposition 1.2.13 for `σ' = τ`). Let `σ` and `σ'` be rational polyhedral cones that meet in a face of each. Then there is a lattice point `m ∈ S_σ` with `-m ∈ S_σ'` and `σ ∩ σ' = σ ∩ m^⊥ = σ' ∩ m^⊥`. -/
theorem exists_separating_of_isFaceOf {σ σ' : PointedCone ℝ (NR n)}
    (hσ : IsRationalPolyhedral σ) (hσ' : IsRationalPolyhedral σ') (h : (σ ⊓ σ').IsFaceOf σ)
    (h' : (σ ⊓ σ').IsFaceOf σ') :
    ∃ m : Fin n → ℤ, m ∈ dualMonoid σ ∧ -m ∈ dualMonoid σ' ∧
      (∀ u, u ∈ σ ⊓ σ' ↔ u ∈ σ ∧ pairing m u = 0) ∧
      (∀ u, u ∈ σ ⊓ σ' ↔ u ∈ σ' ∧ pairing m u = 0) := by
  classical
  obtain ⟨S, rfl⟩ := hσ
  obtain ⟨S', rfl⟩ := hσ'
  set τ := latticeCone S ⊓ latticeCone S'
  obtain ⟨f, hf, hf', hfS, hfS'⟩ := exists_linearMap_separating h h'
  -- the form as a vector `c`
  obtain ⟨c, hfc⟩ : ∃ c : Fin n → ℝ, ∀ x, f x = ∑ i, c i * x i :=
    ⟨fun i => f fun j => if i = j then 1 else 0, fun x => by
      rw [LinearMap.pi_apply_eq_sum_univ f x]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]⟩
  have hfv : ∀ v : Fin n → ℤ, f (toNR v) = ∑ i, c i * v i := fun v => by
    rw [hfc]
    rfl
  have hτ0 : ∀ u ∈ τ, f u = 0 := fun u hu => le_antisymm (hf' u hu.2) (hf u hu.1)
  obtain ⟨m, hmZ, hmP⟩ := exists_int_of_real c ((S ∪ S').filter fun v => toNR v ∈ τ)
    (S.filter (fun v => toNR v ∉ τ) ∪ (S'.filter fun v => toNR v ∉ τ).image Neg.neg)
    (fun z hz => by
      rw [Finset.mem_filter] at hz
      rw [← hfv]
      exact hτ0 _ hz.2)
    (fun p hp => by
      rcases Finset.mem_union.mp hp with hp | hp
      · rw [Finset.mem_filter] at hp
        rw [← hfv]
        exact hfS p hp.1 hp.2
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
        rw [Finset.mem_filter] at hv
        have := hfS' v hv.1 hv.2
        rw [hfv] at this
        simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
        linarith)
  -- the integral conditions on the generators
  have hm0 : ∀ v ∈ S ∪ S', toNR v ∈ τ → m ⬝ᵥ v = 0 := fun v hv hvτ =>
    hmZ v (Finset.mem_filter.mpr ⟨hv, hvτ⟩)
  have hmS : ∀ v ∈ S, toNR v ∉ τ → 0 < m ⬝ᵥ v := fun v hv hvτ =>
    hmP v (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hvτ⟩))
  have hmS' : ∀ v ∈ S', toNR v ∉ τ → m ⬝ᵥ v < 0 := fun v hv hvτ => by
    have := hmP (-v) (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hvτ⟩, rfl⟩))
    have h' : m ⬝ᵥ (-v) = -(m ⬝ᵥ v) := dotProduct_neg m v
    change 0 < m ⬝ᵥ (-v) at this
    linarith
  have hmσ : m ∈ dualMonoid (latticeCone S) := mem_dualMonoid_latticeCone.mpr fun v hv => by
    by_cases hvτ : toNR v ∈ τ
    · exact (hm0 v (Finset.mem_union_left _ hv) hvτ).ge
    · exact (hmS v hv hvτ).le
  have hmσ' : -m ∈ dualMonoid (latticeCone S') := mem_dualMonoid_latticeCone.mpr
    fun v hv => by
      rw [neg_dotProduct, neg_nonneg]
      by_cases hvτ : toNR v ∈ τ
      · exact (hm0 v (Finset.mem_union_right _ hv) hvτ).le
      · exact (hmS' v hv hvτ).le
  have hmτ : ∀ u ∈ τ, pairing m u = 0 := fun u hu => by
    refine le_antisymm ?_ (hmσ u hu.1)
    have := mem_dualMonoid_iff_pairing.mp hmσ' u hu.2
    rw [map_neg, LinearMap.neg_apply] at this
    linarith
  refine ⟨m, hmσ, hmσ', fun u => ⟨fun hu => ⟨hu.1, hmτ u hu⟩, fun ⟨hu, hu0⟩ => ?_⟩,
    fun u => ⟨fun hu => ⟨hu.2, hmτ u hu⟩, fun ⟨hu, hu0⟩ => ?_⟩⟩
  · have hs : ∀ x ∈ toNR '' (S : Set (Fin n → ℤ)), 0 ≤ pairing m x := by
      rintro _ ⟨v, hv, rfl⟩
      exact hmσ _ (toNR_mem_latticeCone hv)
    have := mem_hull_of_eq_zero (s := toNR '' (S : Set (Fin n → ℤ))) hs hu hu0
    refine (Submodule.span_le.mpr ?_) this
    rintro _ ⟨⟨v, hv, rfl⟩, hv0⟩
    by_contra hvτ
    rw [pairing_toNR] at hv0
    have := hmS v hv hvτ
    exact absurd (by exact_mod_cast hv0 : m ⬝ᵥ v = 0) this.ne'
  · have hneg : pairing (-m) u = 0 := by
      rw [map_neg, LinearMap.neg_apply, hu0, neg_zero]
    have hs : ∀ x ∈ toNR '' (S' : Set (Fin n → ℤ)), 0 ≤ pairing (-m) x := by
      rintro _ ⟨v, hv, rfl⟩
      exact hmσ' _ (toNR_mem_latticeCone hv)
    have := mem_hull_of_eq_zero (s := toNR '' (S' : Set (Fin n → ℤ))) hs hu hneg
    refine (Submodule.span_le.mpr ?_) this
    rintro _ ⟨⟨v, hv, rfl⟩, hv0⟩
    by_contra hvτ
    rw [pairing_toNR, neg_dotProduct] at hv0
    have := hmS' v hv hvτ
    have h0 : m ⬝ᵥ v = 0 := by
      have : (-(m ⬝ᵥ v) : ℤ) = 0 := by exact_mod_cast hv0
      omega
    exact absurd h0 this.ne

/-- **Each face of a rational polyhedral cone is cut out by a lattice point** (Cox, Little and Schenck, Proposition 1.2.13 (a)). Let `τ` be a face of a rational polyhedral cone `σ`. Then there is a lattice point `m ∈ S_σ` with `τ = σ ∩ m^⊥`. -/
theorem exists_mem_dualMonoid_of_isFaceOf {σ τ : PointedCone ℝ (NR n)}
    (hσ : IsRationalPolyhedral σ) (hτ : τ.IsFaceOf σ) :
    ∃ m ∈ dualMonoid σ, ∀ u, u ∈ τ ↔ u ∈ σ ∧ pairing m u = 0 := by
  have hinf : σ ⊓ τ = τ := inf_eq_right.mpr hτ.le
  obtain ⟨m, hm, -, h1, -⟩ := exists_separating_of_isFaceOf hσ (hσ.of_isFaceOf hτ)
    (by rw [hinf]; exact hτ) (by rw [hinf])
  refine ⟨m, hm, fun u => ?_⟩
  rw [← h1 u, hinf]

/-- **The faces of a rational polyhedral cone are exposed.** For a rational polyhedral cone `σ`, the faces of Mathlib, `PointedCone.IsFaceOf`, are the faces `IsFace` cut out by a supporting hyperplane. -/
theorem isFace_iff_isFaceOf {σ τ : PointedCone ℝ (NR n)} (hσ : IsRationalPolyhedral σ) :
    IsFace τ σ ↔ τ.IsFaceOf σ := by
  refine ⟨IsFace.isFaceOf, fun hτ => ?_⟩
  obtain ⟨m, hm, h⟩ := exists_mem_dualMonoid_of_isFaceOf hσ hτ
  exact ⟨pairing m, hm, h⟩

end Separation

section Semigroup

/-- **The monoid of a face** (Cox, Little and Schenck, Proposition 1.3.16 (b)). Let `σ` be a rational polyhedral cone, `m ∈ S_σ`, and `τ = σ ∩ m^⊥`. A lattice point `m'` is in `S_τ` exactly when `m' + k m ∈ S_σ` for some `k : ℕ`. So `k[S_τ]` is the localization of `k[S_σ]` at `χ^m`. -/
theorem mem_dualMonoid_iff_of_eq_inf_ker {σ τ : PointedCone ℝ (NR n)}
    (hσ : IsRationalPolyhedral σ) {m : Fin n → ℤ} (hm : m ∈ dualMonoid σ)
    (hτ : ∀ u, u ∈ τ ↔ u ∈ σ ∧ pairing m u = 0) {m' : Fin n → ℤ} :
    m' ∈ dualMonoid τ ↔ ∃ k : ℕ, m' + k • m ∈ dualMonoid σ := by
  constructor
  · intro hm'
    obtain ⟨S, rfl⟩ := hσ
    obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ v ∈ S, ((m' ⬝ᵥ v).natAbs : ℤ) ≤ K :=
      ⟨∑ v ∈ S, (m' ⬝ᵥ v).natAbs, fun v hv => by
        exact_mod_cast Finset.single_le_sum (f := fun w => (m' ⬝ᵥ w).natAbs)
          (fun _ _ => Nat.zero_le _) hv⟩
    refine ⟨K, mem_dualMonoid_latticeCone.mpr fun v hv => ?_⟩
    have hmv : 0 ≤ m ⬝ᵥ v := mem_dualMonoid_latticeCone.mp hm v hv
    rw [add_dotProduct, smul_dotProduct, nsmul_eq_mul]
    have hk := hK v hv
    have habs : -(m' ⬝ᵥ v) ≤ ((m' ⬝ᵥ v).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      exact neg_le_abs _
    by_cases hvτ : toNR v ∈ τ
    · have h0 : pairing m (toNR v) = 0 := ((hτ _).mp hvτ).2
      rw [pairing_toNR] at h0
      have h0' : m ⬝ᵥ v = 0 := by exact_mod_cast h0
      have := mem_dualMonoid_iff_pairing.mp hm' _ hvτ
      rw [pairing_toNR] at this
      have h1 : 0 ≤ m' ⬝ᵥ v := by exact_mod_cast this
      rw [h0', mul_zero, add_zero]
      exact h1
    · have h1 : m ⬝ᵥ v ≠ 0 := fun h0 => hvτ ((hτ _).mpr
        ⟨toNR_mem_latticeCone hv, by rw [pairing_toNR, h0, Int.cast_zero]⟩)
      have h2 : 1 ≤ m ⬝ᵥ v := by omega
      nlinarith [mul_nonneg (Int.natCast_nonneg K) (sub_nonneg.mpr h2)]
  · rintro ⟨k, hk⟩ u hu
    obtain ⟨huσ, hu0⟩ := (hτ u).mp hu
    have := mem_dualMonoid_iff_pairing.mp hk u huσ
    rw [map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hu0, smul_zero,
      add_zero] at this
    exact this

/-- **`S_τ = S_σ + ℕ(-m)`** (Cox, Little and Schenck, Proposition 1.3.16 (b)), for a rational polyhedral cone `σ`, `m ∈ S_σ` and `τ = σ ∩ m^⊥`. -/
theorem dualMonoid_eq_sup_multiples {σ τ : PointedCone ℝ (NR n)}
    (hσ : IsRationalPolyhedral σ) {m : Fin n → ℤ} (hm : m ∈ dualMonoid σ)
    (hτ : ∀ u, u ∈ τ ↔ u ∈ σ ∧ pairing m u = 0) :
    dualMonoid τ = dualMonoid σ ⊔ AddSubmonoid.multiples (-m) := by
  ext m'
  rw [AddSubmonoid.mem_sup, mem_dualMonoid_iff_of_eq_inf_ker hσ hm hτ]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, hk, k • -m, (AddSubmonoid.mem_multiples_iff _ _).mpr ⟨k, rfl⟩, by
      rw [smul_neg, add_neg_cancel_right]⟩
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨k, rfl⟩ := (AddSubmonoid.mem_multiples_iff _ _).mp hz
    exact ⟨k, by rwa [smul_neg, neg_add_cancel_right]⟩

/-- Each face `τ` of a rational polyhedral cone `σ` is `σ ∩ m^⊥` for an `m ∈ S_σ` with `S_τ = S_σ + ℕ(-m)` (Cox, Little and Schenck, Proposition 1.3.16 (b)). -/
theorem exists_dualMonoid_eq_sup_of_isFaceOf {σ τ : PointedCone ℝ (NR n)}
    (hσ : IsRationalPolyhedral σ) (hτ : τ.IsFaceOf σ) :
    ∃ m ∈ dualMonoid σ, (∀ u, u ∈ τ ↔ u ∈ σ ∧ pairing m u = 0) ∧
      dualMonoid τ = dualMonoid σ ⊔ AddSubmonoid.multiples (-m) := by
  obtain ⟨m, hm, h⟩ := exists_mem_dualMonoid_of_isFaceOf hσ hτ
  exact ⟨m, hm, h, dualMonoid_eq_sup_multiples hσ hm h⟩

/-- **`S_{σ ∩ σ'} = S_σ + S_σ'`** (Cox, Little and Schenck, Lemma 1.3.16 (c)), for rational polyhedral cones `σ` and `σ'` that meet in a face of each. -/
theorem dualMonoid_inf_of_isFaceOf {σ σ' : PointedCone ℝ (NR n)}
    (hσ : IsRationalPolyhedral σ) (hσ' : IsRationalPolyhedral σ') (h : (σ ⊓ σ').IsFaceOf σ)
    (h' : (σ ⊓ σ').IsFaceOf σ') :
    dualMonoid (σ ⊓ σ') = dualMonoid σ ⊔ dualMonoid σ' := by
  obtain ⟨m, hm, hm', h1, -⟩ := exists_separating_of_isFaceOf hσ hσ' h h'
  refine le_antisymm (fun m' hm'' => ?_)
    (sup_le (dualMonoid_anti inf_le_left) (dualMonoid_anti inf_le_right))
  obtain ⟨k, hk⟩ := (mem_dualMonoid_iff_of_eq_inf_ker hσ hm h1).mp hm''
  exact AddSubmonoid.mem_sup.mpr ⟨_, hk, k • -m, AddSubmonoid.nsmul_mem _ hm' k, by
    rw [smul_neg, add_neg_cancel_right]⟩

end Semigroup

namespace Fan

variable (F : Fan n)

/-- **The separation lemma for a fan** (Cox, Little and Schenck, Lemma 1.3.16 (a)). For two cones `σ` and `σ'` of a fan, there is a lattice point `m ∈ σ^∨ ∩ (-σ')^∨ ∩ M` with `σ ∩ σ' = σ ∩ m^⊥ = σ' ∩ m^⊥`. -/
theorem exists_separating {σ σ' : PointedCone ℝ (NR n)} (hσ : σ ∈ F.cones)
    (hσ' : σ' ∈ F.cones) :
    ∃ m : Fin n → ℤ, m ∈ dualMonoid σ ∧ -m ∈ dualMonoid σ' ∧
      (∀ u, u ∈ σ ⊓ σ' ↔ u ∈ σ ∧ pairing m u = 0) ∧
      (∀ u, u ∈ σ ⊓ σ' ↔ u ∈ σ' ∧ pairing m u = 0) :=
  exists_separating_of_isFaceOf (F.rational σ hσ) (F.rational σ' hσ') (F.inter_face σ hσ σ' hσ')
    (F.inter_face_right hσ hσ')

/-- **`S_{σ ∩ σ'} = S_σ + S_σ'`** for two cones `σ` and `σ'` of a fan (Cox, Little and Schenck, Lemma 1.3.16 (c)). -/
theorem dualMonoid_inf {σ σ' : PointedCone ℝ (NR n)} (hσ : σ ∈ F.cones)
    (hσ' : σ' ∈ F.cones) :
    dualMonoid (σ ⊓ σ') = dualMonoid σ ⊔ dualMonoid σ' :=
  dualMonoid_inf_of_isFaceOf (F.rational σ hσ) (F.rational σ' hσ') (F.inter_face σ hσ σ' hσ')
    (F.inter_face_right hσ hσ')

end Fan

end MinimalModel.Toric
