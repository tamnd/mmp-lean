/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.RingTheory.LaurentSeries
import MinimalModel.Toric.ToricVarietyIntegral

/-!
# A universally closed toric variety has a complete fan

Step B1 of milestone S6. Let `k` be a field and `Σ` a fan with a cone. If the structure morphism `X_Σ → Spec k` is universally closed, then the support of `Σ` is all of `N_ℝ` (Cox, Little and Schenck, Theorem 3.4.6, the direction "proper implies complete").

The proof uses one-parameter subgroups and the valuative criterion of Mathlib (`AlgebraicGeometry.UniversallyClosed.eq_valuativeCriterion`). Let the support of `Σ` be smaller than `N_ℝ`. The support is closed, as a finite union of closed cones, so its complement is a nonempty open set. This open set contains a rational point, and a cone is closed under positive multiples, so the complement contains a lattice point `v` (`Fan.exists_int_notMem_support`). The one-parameter subgroup `λ_v` gives a point of the torus over the field `k((t))` of Laurent series: the map `k[M] → k((t))` sends `χ^m` to `t^{⟨m, v⟩}` (`oneParamHom`, `Fan.oneParamPoint`). The valuation ring `k[[t]]` has the fraction field `k((t))`, so the valuative criterion gives a morphism `Spec k[[t]] → X_Σ` that extends this point.

This extension does not exist (`Fan.not_exists_lift`). The closed point of `Spec k[[t]]` goes to a point of a chart `U_σ`. Each point of `Spec k[[t]]` specializes to the closed point, and `U_σ` is open, so all of `Spec k[[t]]` goes into `U_σ`. So the ring map `k[S_σ] → k((t))`, `χ^m ↦ t^{⟨m, v⟩}`, has its image in `k[[t]]`. But `v` is not in `σ`, so Farkas' lemma and the rationality of `σ` give `m ∈ S_σ` with `⟨m, v⟩ < 0` (`exists_mem_dualMonoid_dotProduct_neg`). Then `t^{⟨m, v⟩}` is not a power series.

## Main results

* `exists_mem_dualMonoid_dotProduct_neg`: a lattice point outside a rational polyhedral cone `σ` has a negative pairing with a point of `S_σ`.
* `Fan.exists_int_notMem_support`: a fan that is not complete has a lattice point outside its support.
* `oneParamHom`, `Fan.oneParamPoint`: the point `λ_v` of the torus over `k((t))`.
* `Fan.not_exists_lift`: for a lattice point `v` outside the support, the point `λ_v` does not extend to `Spec k[[t]]`.
* `Fan.isComplete_of_universallyClosed`: if `X_Σ → Spec k` is universally closed, then the fan is complete.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AddMonoidAlgebra

namespace MinimalModel.Toric

variable {n : ℕ}

/-- **A lattice point outside a rational cone.** Let `σ` be a rational polyhedral cone and `v` a
lattice point that is not in `σ`. Then there is `m ∈ S_σ` with `⟨m, v⟩ < 0` (Cox, Little and
Schenck, Proposition 1.2.8, duality for rational cones). Farkas' lemma gives a real linear form,
and `exists_int_of_real` makes it integral. -/
theorem exists_mem_dualMonoid_dotProduct_neg {σ : PointedCone ℝ (NR n)}
    (hσ : IsRationalPolyhedral σ) {v : Fin n → ℤ} (hv : toNR v ∉ σ) :
    ∃ m ∈ dualMonoid σ, m ⬝ᵥ v < 0 := by
  classical
  obtain ⟨S, rfl⟩ := hσ
  obtain ⟨g, hg, hgv⟩ := exists_linearMap_of_notMem_hull (S.finite_toSet.image toNR) hv
  obtain ⟨c, hgc⟩ : ∃ c : Fin n → ℝ, ∀ w : Fin n → ℤ, g (toNR w) = ∑ i, c i * w i :=
    ⟨fun i => g fun j => if i = j then 1 else 0, fun w => by
      rw [LinearMap.pi_apply_eq_sum_univ g (toNR w)]
      exact Finset.sum_congr rfl fun i _ => by rw [toNR_apply, smul_eq_mul, mul_comm]⟩
  have hneg : toNR (-v) = -toNR v := by
    funext i
    simp [toNR_apply]
  obtain ⟨m, hmZ, hmP⟩ := exists_int_of_real c (S.filter fun s => g (toNR s) = 0)
    (insert (-v) (S.filter fun s => 0 < g (toNR s)))
    (fun z hz => by
      rw [← hgc]
      exact (Finset.mem_filter.mp hz).2)
    (fun p hp => by
      rw [← hgc]
      rcases Finset.mem_insert.mp hp with rfl | hp
      · rw [hneg, map_neg]
        linarith
      · exact (Finset.mem_filter.mp hp).2)
  refine ⟨m, mem_dualMonoid_latticeCone.mpr fun s hs => ?_, ?_⟩
  · rcases (hg (toNR s) ⟨s, hs, rfl⟩).lt_or_eq with hpos | hzero
    · exact (hmP s (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hs, hpos⟩))).le
    · exact (hmZ s (Finset.mem_filter.mpr ⟨hs, hzero.symm⟩)).ge
  · have h := hmP (-v) (Finset.mem_insert_self _ _)
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, Left.neg_pos_iff] at h
    exact h

/-- **A fan that is not complete misses a lattice point.** The support of a fan is closed, as a
finite union of closed cones. So its complement is open, and it contains a rational point. A
positive multiple of this point is a lattice point, and it is not in the support either, since
each cone is closed under positive multiples. -/
theorem Fan.exists_int_notMem_support (F : Fan n) (hc : ¬F.IsComplete) :
    ∃ v : Fin n → ℤ, ∀ σ ∈ F.cones, toNR v ∉ σ := by
  have hclosed : IsClosed F.support :=
    show IsClosed (⋃ σ ∈ F.cones, (σ : Set (NR n))) from
      F.finite.isClosed_biUnion fun σ hσ => F.isClosed_of_mem hσ
  obtain ⟨x, hx⟩ : ∃ x, x ∉ F.support := by
    by_contra h
    exact hc (Set.eq_univ_of_forall (not_exists_not.mp h))
  obtain ⟨r, hr⟩ := (DenseRange.piMap fun _ : Fin n => Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open
    hclosed.isOpen_compl ⟨x, hx⟩
  obtain ⟨d, hd, v, hv⟩ := exists_int_smul_eq r
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨v, fun σ hσ hvσ => hr (F.mem_support.mpr ⟨σ, hσ, ?_⟩)⟩
  have e : Pi.map (fun _ (q : ℚ) => (q : ℝ)) r = (d : ℝ)⁻¹ • toNR v := by
    funext i
    have h : ((v i : ℚ) : ℝ) = ((d * r i : ℚ) : ℝ) := by rw [hv i]
    push_cast at h
    simp only [Pi.map_apply, Pi.smul_apply, smul_eq_mul, toNR_apply]
    rw [h, ← mul_assoc, inv_mul_cancel₀ hd'.ne', one_mul]
  rw [e]
  exact σ.smul_mem (inv_nonneg.mpr hd'.le) hvσ

section OneParameter

variable (k : Type u) [Field k]

/-- **The one-parameter subgroup `λ_v` over `k((t))`.** For a lattice point `v` and a cone `σ`,
the `k`-algebra map `k[S_σ] → k((t))` that sends `χ^m` to `t^{⟨m, v⟩}`. For the zero cone it is
the point `λ_v(t)` of the torus `T_N = Spec k[M]` over the field `k((t))` of Laurent series. -/
def oneParamHom (v : Fin n → ℤ) (σ : PointedCone ℝ (NR n)) :
    AddMonoidAlgebra k (dualMonoid σ) →ₐ[k] LaurentSeries k :=
  AddMonoidAlgebra.lift k (LaurentSeries k) (dualMonoid σ)
    { toFun := fun m =>
        HahnSeries.single (((Multiplicative.toAdd m : dualMonoid σ) : Fin n → ℤ) ⬝ᵥ v) 1
      map_one' := by simp
      map_mul' := fun a b => by simp [add_dotProduct, HahnSeries.single_mul_single] }

theorem oneParamHom_single (v : Fin n → ℤ) (σ : PointedCone ℝ (NR n)) (m : dualMonoid σ)
    (r : k) :
    oneParamHom k v σ (single m r) =
      algebraMap k (LaurentSeries k) r * HahnSeries.single ((m : Fin n → ℤ) ⬝ᵥ v) 1 := by
  rw [oneParamHom, lift_single, Algebra.smul_def]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]

/-- The maps `k[S_σ] → k((t))` of a cone and of a face agree on `k[S_σ]`. -/
theorem oneParamHom_comp_dualMonoidMap (v : Fin n → ℤ) {σ τ : PointedCone ℝ (NR n)}
    (h : τ ≤ σ) :
    (oneParamHom k v τ).toRingHom.comp (dualMonoidMap k h) = (oneParamHom k v σ).toRingHom := by
  refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) (fun m => ?_)
  · show oneParamHom k v τ (dualMonoidMap k h (single 0 r)) = oneParamHom k v σ (single 0 r)
    rw [dualMonoidMap_single, oneParamHom_single, oneParamHom_single]
    try rfl
  · show oneParamHom k v τ (dualMonoidMap k h (single m 1)) = oneParamHom k v σ (single m 1)
    rw [dualMonoidMap_single, oneParamHom_single, oneParamHom_single]
    try rfl

/-- The map `k[S_σ] → k((t))` is a `k`-algebra map, and `k ⊆ k[[t]] ⊆ k((t))`. -/
theorem oneParamHom_comp_algebraMap (v : Fin n → ℤ) (σ : PointedCone ℝ (NR n)) :
    (oneParamHom k v σ).toRingHom.comp (algebraMap k (AddMonoidAlgebra k (dualMonoid σ))) =
      (algebraMap (PowerSeries k) (LaurentSeries k)).comp (algebraMap k (PowerSeries k)) := by
  rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
  refine RingHom.ext fun r => ?_
  rw [RingHom.comp_apply, LaurentSeries.coe_algebraMap]
  first
    | exact HahnSeries.algebraMap_apply' r
    | exact HahnSeries.algebraMap_apply' ℤ r
    | rfl

/-- The point `Spec k((t)) ⟶ U_σ` of the map `k[S_σ] → k((t))`, `χ^m ↦ t^{⟨m, v⟩}`. -/
def oneParamChart (v : Fin n → ℤ) (σ : PointedCone ℝ (NR n)) :
    Spec (CommRingCat.of (LaurentSeries k)) ⟶ affineToric k σ :=
  Spec.map (CommRingCat.ofHom (oneParamHom k v σ).toRingHom)

/-- The points `Spec k((t)) ⟶ U_τ ⟶ U_σ` and `Spec k((t)) ⟶ U_σ` agree for a face `τ ≤ σ`. -/
theorem oneParamChart_affineToricMap (v : Fin n → ℤ) {σ τ : PointedCone ℝ (NR n)} (h : τ ≤ σ) :
    oneParamChart k v τ ≫ affineToricMap k h = oneParamChart k v σ := by
  have e := Spec.map_comp (CommRingCat.ofHom (dualMonoidMap k h))
    (CommRingCat.ofHom (oneParamHom k v τ).toRingHom)
  rw [← CommRingCat.ofHom_comp, oneParamHom_comp_dualMonoidMap] at e
  exact e.symm

namespace Fan

variable (F : Fan n) (hF : F.cones.Nonempty)

/-- **The point `λ_v(t)` of `X_Σ` over `k((t))`.** It is the point of the torus `T_N` given by
`oneParamHom`, followed by the chart `T_N ⟶ X_Σ` of the zero cone. -/
def oneParamPoint (v : Fin n → ℤ) : Spec (CommRingCat.of (LaurentSeries k)) ⟶ F.toricVariety k :=
  oneParamChart k v (F.torusCone hF).1 ≫ F.toricChart k (F.torusCone hF)

/-- Over `Spec k`, the point `λ_v(t)` is the point of `Spec k[[t]]` over `k((t))`. -/
theorem oneParamPoint_toricVarietyHom (v : Fin n → ℤ) :
    F.oneParamPoint k hF v ≫ F.toricVarietyHom k =
      Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) (LaurentSeries k))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (PowerSeries k))) := by
  rw [oneParamPoint, Category.assoc, toricChart_toricVarietyHom]
  have e := Spec.map_comp
    (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (dualMonoid (F.torusCone hF).1))))
    (CommRingCat.ofHom (oneParamHom k v (F.torusCone hF).1).toRingHom)
  rw [← CommRingCat.ofHom_comp, oneParamHom_comp_algebraMap, CommRingCat.ofHom_comp,
    Spec.map_comp] at e
  exact e.symm

/-- **The curve `λ_v(t)` has no limit at `t = 0` when `v` is outside the support** (Cox, Little
and Schenck, Proposition 3.2.2 and the proof of Theorem 3.4.6). Let `v` be a lattice point that
is in no cone of the fan. Then no morphism `Spec k[[t]] ⟶ X_Σ` extends the point `λ_v(t)` of
`X_Σ` over `k((t))`. -/
theorem not_exists_lift {v : Fin n → ℤ} (hv : ∀ σ ∈ F.cones, toNR v ∉ σ) :
    ¬∃ l : Spec (CommRingCat.of (PowerSeries k)) ⟶ F.toricVariety k,
      Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) (LaurentSeries k))) ≫ l =
        F.oneParamPoint k hF v := by
  rintro ⟨l, hl⟩
  obtain ⟨σ, y, hy⟩ := F.exists_toricChart_eq k (l (IsLocalRing.closedPoint (PowerSeries k)))
  -- each point of `Spec k[[t]]` specializes to the closed point, so `l` goes into the chart `U_σ`
  have hrange : Set.range l ⊆ Set.range (F.toricChart k σ) := by
    rintro _ ⟨p, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint p).map l.continuous).mem_open
      (F.toricChart k σ).isOpenEmbedding.isOpen_range ⟨y, hy⟩
  obtain ⟨g, hg⟩ : ∃ g : Spec (CommRingCat.of (PowerSeries k)) ⟶ affineToric k σ.1,
      g ≫ F.toricChart k σ = l :=
    ⟨IsOpenImmersion.lift (F.toricChart k σ) l hrange, IsOpenImmersion.lift_fac _ _ _⟩
  have hle : (F.torusCone hF).1 ≤ σ.1 := bot_le
  -- so the map `k[S_σ] → k((t))` factors through `k[[t]]`
  have h2 : Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) (LaurentSeries k))) ≫ g =
      oneParamChart k v σ.1 := by
    refine (cancel_mono (F.toricChart k σ)).mp ?_
    rw [Category.assoc, hg, hl, oneParamPoint, ← F.affineToricMap_toricChart k hle,
      ← Category.assoc, oneParamChart_affineToricMap]
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  have h3 : φ ≫ CommRingCat.ofHom (algebraMap (PowerSeries k) (LaurentSeries k)) =
      CommRingCat.ofHom (oneParamHom k v σ.1).toRingHom :=
    Spec.map_injective ((Spec.map_comp _ _).trans h2)
  -- a point `m ∈ S_σ` with `⟨m, v⟩ < 0` gives `t^{⟨m, v⟩}`, which is not a power series
  obtain ⟨m, hm, hneg⟩ := exists_mem_dualMonoid_dotProduct_neg (F.rational σ.1 σ.2) (hv σ.1 σ.2)
  have h4 := congrArg (fun f : CommRingCat.of (AddMonoidAlgebra k (dualMonoid σ.1)) ⟶
      CommRingCat.of (LaurentSeries k) =>
    (f.hom (single (⟨m, hm⟩ : dualMonoid σ.1) (1 : k))).coeff (m ⬝ᵥ v)) h3
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, oneParamHom_single, map_one, one_mul, one_smul,
    LaurentSeries.coe_algebraMap, PowerSeries.coeff_coe, hneg, ↓reduceIte,
    HahnSeries.coeff_single_same] at h4
  exact zero_ne_one h4

include hF in
/-- **If `X_Σ` is universally closed over `k`, then the fan is complete** (Cox, Little and
Schenck, Theorem 3.4.6, one direction). Let `k` be a field and `Σ` a fan with a cone. If the
structure morphism `X_Σ → Spec k` is universally closed, then each vector of `N_ℝ` is in a cone of
`Σ`. The proof uses the valuative criterion with the valuation ring `k[[t]]` and the points
`λ_v(t)` of the torus (`Fan.not_exists_lift`). For a projective fan the converse holds; for a fan
that is not projective the converse is not proved here. -/
theorem isComplete_of_universallyClosed [UniversallyClosed (F.toricVarietyHom k)] :
    F.IsComplete := by
  by_contra hc
  obtain ⟨v, hv⟩ := F.exists_int_notMem_support hc
  have hE : ValuativeCriterion.Existence (F.toricVarietyHom k) := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) (F.toricVarietyHom k) := by
      rw [← UniversallyClosed.eq_valuativeCriterion]
      infer_instance
    exact h.1
  let S : ValuativeCommSq (F.toricVarietyHom k) :=
    { R := PowerSeries k
      K := LaurentSeries k
      i₁ := F.oneParamPoint k hF v
      i₂ := Spec.map (CommRingCat.ofHom (algebraMap k (PowerSeries k)))
      commSq := ⟨F.oneParamPoint_toricVarietyHom k hF v⟩ }
  obtain ⟨⟨l, hl, -⟩⟩ := (hE S).exists_lift
  exact F.not_exists_lift k hF hv ⟨l, hl⟩

end Fan

end OneParameter

end MinimalModel.Toric
