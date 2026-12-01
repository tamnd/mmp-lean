/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import MinimalModel.ForMathlib.RuckertBasis
import MinimalModel.ForMathlib.TrdegKrullDim

/-!
# Noether normalization for convergent power series

Let `𝕜` be an infinite normed field, for example `ℂ`, and `σ` a finite type. This file proves Noether normalization for the convergent power series: for each proper ideal `I` of `ConvergentPowerSeries σ 𝕜`, there are `d` linear forms `ℓ₁, …, ℓ_d` such that the map `𝕜{y₁, …, y_d} → 𝕜{X} ⧸ I`, `y_k ↦ ℓ_k`, is injective and finite (`ConvergentPowerSeries.exists_isNoetherNormalization`). For `𝕜 = ℂ`, this is the local Noether normalization of an analytic germ `(V, 0) ⊆ (ℂⁿ, 0)`: a linear projection `ℂⁿ → ℂ^d` makes `V` a finite branched covering of a neighbourhood of `0` in `ℂ^d`. It is the first step to the irreducible components of analytic germs, which the global map from Cartier divisors to Weil divisors needs.

1. The linear forms `∑ j, c j • X j` are `ConvergentPowerSeries.linearForm`. A matrix `c : Matrix τ σ 𝕜` gives the substitution `X k ↦ linearForm (c k)` (`ConvergentPowerSeries.linSubst`), which is the pullback along `z ↦ c *ᵥ z`. These substitutions compose as matrix products (`ConvergentPowerSeries.linSubst_comp`), and the renamings and the shears of the Rückert basis theorem are special cases.
2. `ConvergentPowerSeries.IsNoetherNormalization I c` says that `linSubst c` followed by the quotient map is injective and finite. If `I` contains a series `G` regular of order `d` in `w = X none`, then Weierstrass division by `G` shows that `𝕜{X} ⧸ I` is spanned over `ConvergentPowerSeries τ 𝕜` by `1, w, …, w ^ (d - 1)` (`ConvergentPowerSeries.finite_of_isRegularOfOrder`).
3. The proof is the induction on the number of variables. If `I = 0`, take all the variables. Otherwise a shear makes a nonzero element of `I` regular in `w`, step 2 gives a finite map from the series in the other variables, and the induction hypothesis applies to the kernel of that map (`ConvergentPowerSeries.IsNoetherNormalization.comp`).

The file also computes the Krull dimensions. The ring `ConvergentPowerSeries σ 𝕜` has Krull dimension `Fintype.card σ` (`ConvergentPowerSeries.ringKrullDim_eq_card`): the quotient by `X none` is the ring in the other variables (`ConvergentPowerSeries.ker_killCompl_some`), and `X none` is a nonzerodivisor in the maximal ideal. So a Noether normalization of `I` by `d` linear forms has `ringKrullDim (ConvergentPowerSeries σ 𝕜 ⧸ I) = d` (`ConvergentPowerSeries.IsNoetherNormalization.ringKrullDim_quotient`), and its linear forms are linearly independent (`ConvergentPowerSeries.IsNoetherNormalization.linearIndependent`). Completing them to a basis gives the normal form: after an invertible linear change of coordinates, a Noether normalization is the inclusion of the first `d` variables (`ConvergentPowerSeries.exists_isNoetherNormalization_inl`).

These general facts are not in Mathlib. They can go upstream with the convergent power series.
-/

open MvPowerSeries Finset

noncomputable section

namespace ConvergentPowerSeries

variable {σ τ υ 𝕜 : Type*} [Fintype σ] [Fintype τ] [Fintype υ] [NormedField 𝕜]

section Linear

/-- The linear form `∑ j, c j • X j`. -/
def linearForm (c : σ → 𝕜) : ConvergentPowerSeries σ 𝕜 :=
  ∑ j, c j • X j

theorem coe_linearForm (c : σ → 𝕜) :
    (linearForm c : MvPowerSeries σ 𝕜) = ∑ j, c j • MvPowerSeries.X j := by
  simp [linearForm, coe_X]

theorem constantCoeff_linearForm (c : σ → 𝕜) :
    constantCoeff (linearForm c : MvPowerSeries σ 𝕜) = 0 := by
  simp [coe_linearForm]

theorem linearForm_add (c c' : σ → 𝕜) : linearForm (c + c') = linearForm c + linearForm c' := by
  simp [linearForm, add_smul, sum_add_distrib]

theorem linearForm_smul (a : 𝕜) (c : σ → 𝕜) : linearForm (a • c) = a • linearForm c := by
  simp [linearForm, smul_sum, smul_smul]

theorem linearForm_single [DecidableEq σ] (j : σ) : linearForm (Pi.single j 1 : σ → 𝕜) = X j := by
  simp [linearForm, Pi.single_apply]

/-- The substitution of the linear forms `∑ j, c k j • X j` for the variables `X k`. For a point `z`, this is the pullback along the linear map `z ↦ c *ᵥ z`. -/
def linSubst (c : Matrix τ σ 𝕜) : ConvergentPowerSeries τ 𝕜 →ₐ[𝕜] ConvergentPowerSeries σ 𝕜 :=
  subst (fun k => (linearForm (c k) : MvPowerSeries σ 𝕜)) (fun k => (linearForm (c k)).isConvergent)
    (fun k => constantCoeff_linearForm (c k))

theorem coe_linSubst (c : Matrix τ σ 𝕜) (f : ConvergentPowerSeries τ 𝕜) :
    (linSubst c f : MvPowerSeries σ 𝕜) =
      MvPowerSeries.subst (fun k => (linearForm (c k) : MvPowerSeries σ 𝕜)) (f : MvPowerSeries τ 𝕜) :=
  coe_subst _ _ _ f

theorem linSubst_X (c : Matrix τ σ 𝕜) (k : τ) : linSubst c (X k) = linearForm (c k) := by
  apply Subtype.ext
  rw [coe_linSubst, coe_X, MvPowerSeries.subst_X
    (hasSubst_of_constantCoeff_zero fun k => constantCoeff_linearForm (c k))]

theorem linSubst_linearForm (c : Matrix τ σ 𝕜) (v : τ → 𝕜) :
    linSubst c (linearForm v) = linearForm (Matrix.vecMul v c) := by
  classical
  have h : Matrix.vecMul v c = ∑ k, v k • c k := by
    ext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  rw [h, linearForm, map_sum]
  simp only [map_smul, linSubst_X]
  induction (univ : Finset τ) using Finset.induction_on with
  | empty => simp [linearForm]
  | insert k s hk ih => rw [sum_insert hk, sum_insert hk, ih, linearForm_add, linearForm_smul]

theorem linSubst_comp (c : Matrix τ σ 𝕜) (c' : Matrix σ υ 𝕜) :
    (linSubst c').comp (linSubst c) = linSubst (c * c') := by
  apply AlgHom.ext fun f => Subtype.ext ?_
  rw [AlgHom.comp_apply, coe_linSubst, coe_linSubst, coe_linSubst,
    MvPowerSeries.subst_comp_subst_apply
      (hasSubst_of_constantCoeff_zero fun k => constantCoeff_linearForm (c k))
      (hasSubst_of_constantCoeff_zero fun k => constantCoeff_linearForm (c' k))]
  congr 1
  funext k
  rw [← coe_linSubst, linSubst_linearForm]
  rfl

theorem linSubst_comp_apply (c : Matrix τ σ 𝕜) (c' : Matrix σ υ 𝕜) (f : ConvergentPowerSeries τ 𝕜) :
    linSubst c' (linSubst c f) = linSubst (c * c') f := by
  rw [← linSubst_comp, AlgHom.comp_apply]

/-- The matrix of the renaming `X k ↦ X (e k)`. -/
def renameMatrix [DecidableEq σ] (e : τ → σ) : Matrix τ σ 𝕜 :=
  fun k => Pi.single (e k) 1

theorem linSubst_renameMatrix [DecidableEq σ] (e : τ → σ) :
    linSubst (renameMatrix e) = (rename e : ConvergentPowerSeries τ 𝕜 →ₐ[𝕜] _) := by
  apply AlgHom.ext fun f => Subtype.ext ?_
  rw [coe_linSubst, coe_rename, MvPowerSeries.rename_eq_subst]
  congr 1
  funext k
  rw [renameMatrix, linearForm_single, coe_X, Function.comp_apply]

/-- The matrix of the shear `X j ↦ X j + b j • X i` for `j ≠ i`, `X i ↦ X i`. -/
def shearMatrix [DecidableEq σ] (i : σ) (b : σ → 𝕜) : Matrix σ σ 𝕜 :=
  fun j => Pi.single j 1 + (if j = i then 0 else b j) • Pi.single i 1

theorem coe_linearForm_shearMatrix [DecidableEq σ] (i : σ) (b : σ → 𝕜) (j : σ) :
    (linearForm (shearMatrix i b j) : MvPowerSeries σ 𝕜) = shear i b j := by
  rw [shearMatrix, linearForm_add, linearForm_smul, linearForm_single, linearForm_single]
  by_cases hj : j = i
  · simp only [hj, ↓reduceIte, zero_smul, add_zero, shear_self, coe_X]
  · simp only [hj, ↓reduceIte, shear_of_ne hj]
    simp [coe_X, MvPowerSeries.smul_eq_C_mul]

theorem linSubst_shearMatrix [DecidableEq σ] (i : σ) (b : σ → 𝕜) :
    linSubst (shearMatrix i b) = (shearEquiv i b : ConvergentPowerSeries σ 𝕜 →ₐ[𝕜] _) := by
  apply AlgHom.ext fun f => Subtype.ext ?_
  change _ = ((shearEquiv i b f : ConvergentPowerSeries σ 𝕜) : MvPowerSeries σ 𝕜)
  rw [coe_linSubst, coe_shearEquiv]
  congr 1
  funext j
  exact coe_linearForm_shearMatrix i b j

end Linear

section Normalization

/-- A convergent power series of degree less than `d` in `w = X none` is `∑ k < d, a k * w ^ k` for convergent power series `a k` in the other variables. -/
theorem exists_sum_rename_mul_X_pow (d : ℕ) (r : ConvergentPowerSeries (Option τ) 𝕜)
    (hrd : ∀ m : Option τ →₀ ℕ, d ≤ m none → coeff m (r : MvPowerSeries (Option τ) 𝕜) = 0) :
    ∃ a : ℕ → ConvergentPowerSeries τ 𝕜,
      r = ∑ k ∈ range d, rename (Option.some : τ → Option τ) (a k) * X none ^ k := by
  induction d generalizing r with
  | zero =>
    refine ⟨0, ?_⟩
    rw [sum_range_zero]
    exact Subtype.ext (by ext m; simpa using hrd m (Nat.zero_le _))
  | succ d ih =>
    set r' : ConvergentPowerSeries (Option τ) 𝕜 :=
      ⟨divXPow none 1 (r : MvPowerSeries (Option τ) 𝕜), r.isConvergent.divXPow⟩
    set r₀ : ConvergentPowerSeries (Option τ) 𝕜 :=
      ⟨modXPow none 1 (r : MvPowerSeries (Option τ) 𝕜), r.isConvergent.modXPow⟩
    obtain ⟨a, ha⟩ := ih r' fun m hm => by
      change coeff (m + Finsupp.single none 1) (r : MvPowerSeries (Option τ) 𝕜) = 0
      exact hrd _ (by rw [Finsupp.add_apply, Finsupp.single_eq_same]; omega)
    have hr : r = r' * X none + rename (Option.some : τ → Option τ)
        (killCompl Function.Embedding.some r₀) := by
      apply Subtype.ext
      change (r : MvPowerSeries (Option τ) 𝕜) = divXPow none 1 (r : MvPowerSeries (Option τ) 𝕜) *
        MvPowerSeries.X none + MvPowerSeries.rename (Function.Embedding.some : τ ↪ Option τ)
          (MvPowerSeries.killCompl (Function.Embedding.some : τ ↪ Option τ)
            (modXPow none 1 (r : MvPowerSeries (Option τ) 𝕜)))
      rw [rename_killCompl_some fun m hm => coeff_modXPow_of_le (Nat.one_le_iff_ne_zero.mpr hm) _,
        ← pow_one (MvPowerSeries.X none), divXPow_mul_add_modXPow]
    refine ⟨fun k => if k = 0 then killCompl Function.Embedding.some r₀ else a (k - 1), ?_⟩
    rw [sum_range_succ', hr, ha, sum_mul]
    simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, ↓reduceIte, pow_zero, mul_one]
    congr 1
    exact sum_congr rfl fun k _ => by rw [mul_assoc, ← pow_succ]

/-- If an ideal `I` of `ConvergentPowerSeries (Option τ) 𝕜` contains a series regular of order `d` in `w = X none`, then the quotient by `I` is a finite module over the convergent power series in the other variables, spanned by `1, w, …, w ^ (d - 1)`. This is Weierstrass division. -/
theorem finite_of_isRegularOfOrder (I : Ideal (ConvergentPowerSeries (Option τ) 𝕜))
    {G : ConvergentPowerSeries (Option τ) 𝕜} (hG : G ∈ I) {d : ℕ}
    (hreg : IsRegularOfOrder none d (G : MvPowerSeries (Option τ) 𝕜)) :
    AlgHom.Finite (R := 𝕜) (A := ConvergentPowerSeries τ 𝕜)
      (B := ConvergentPowerSeries (Option τ) 𝕜 ⧸ I)
      ((Ideal.Quotient.mkₐ 𝕜 I).comp (rename (Option.some : τ → Option τ))) := by
  classical
  let : Algebra (ConvergentPowerSeries τ 𝕜) (ConvergentPowerSeries (Option τ) 𝕜 ⧸ I) :=
    RingHom.toAlgebra (R := ConvergentPowerSeries τ 𝕜) (S := ConvergentPowerSeries (Option τ) 𝕜 ⧸ I)
      ((Ideal.Quotient.mkₐ 𝕜 I).comp (rename (Option.some : τ → Option τ))).toRingHom
  show Module.Finite _ _
  refine ⟨⟨(range d).image fun k => Ideal.Quotient.mk I (X none ^ k), eq_top_iff.mpr fun x _ => ?_⟩⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨⟨q, r⟩, ⟨hrd, hfqr⟩, -⟩ := existsUnique_div hreg f
  dsimp only at hrd hfqr
  obtain ⟨a, ha⟩ := exists_sum_rename_mul_X_pow d r hrd
  have hf : Ideal.Quotient.mk I f = ∑ k ∈ range d, a k • Ideal.Quotient.mk I (X none ^ k) := by
    rw [hfqr, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hG, mul_zero, zero_add, ha,
      map_sum]
    exact sum_congr rfl fun k _ => by rw [Algebra.smul_def, map_mul]; rfl
  rw [hf]
  exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk)))

/-- The matrix `c` gives a **Noether normalization** of the quotient by `I`: the substitution of the linear forms `∑ j, c k j • X j` for the variables, followed by the projection to the quotient, is injective and finite. For `𝕜 = ℂ`, the projection `z ↦ c *ᵥ z` of `ℂ^σ` to `ℂ^d` is then finite on the germ of the zero set of `I`. -/
def IsNoetherNormalization {d : ℕ} (I : Ideal (ConvergentPowerSeries σ 𝕜))
    (c : Matrix (Fin d) σ 𝕜) : Prop :=
  Function.Injective ((Ideal.Quotient.mkₐ 𝕜 I).comp (linSubst c)) ∧
    AlgHom.Finite (R := 𝕜) (A := ConvergentPowerSeries (Fin d) 𝕜)
      (B := ConvergentPowerSeries σ 𝕜 ⧸ I) ((Ideal.Quotient.mkₐ 𝕜 I).comp (linSubst c))

/-- A Noether normalization of the pullback of `I` along a linear substitution `a` with finite quotient map gives a Noether normalization of `I`. -/
theorem IsNoetherNormalization.comp {I : Ideal (ConvergentPowerSeries σ 𝕜)} {a : Matrix τ σ 𝕜}
    (ha : AlgHom.Finite (R := 𝕜) (A := ConvergentPowerSeries τ 𝕜)
      (B := ConvergentPowerSeries σ 𝕜 ⧸ I) ((Ideal.Quotient.mkₐ 𝕜 I).comp (linSubst a)))
    {d : ℕ} {c : Matrix (Fin d) τ 𝕜}
    (hc : IsNoetherNormalization (I.comap (linSubst a)) c) : IsNoetherNormalization I (c * a) := by
  have key : (Ideal.Quotient.mkₐ 𝕜 I).comp (linSubst (c * a)) =
      (Ideal.quotientMapₐ I (linSubst a) le_rfl).comp
        ((Ideal.Quotient.mkₐ 𝕜 (I.comap (linSubst a))).comp (linSubst c)) := by
    rw [← linSubst_comp]
    rfl
  have hq : Function.Injective (Ideal.quotientMapₐ I (linSubst a) le_rfl) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hfin : AlgHom.Finite (R := 𝕜) (A := ConvergentPowerSeries τ 𝕜 ⧸ I.comap (linSubst a))
      (B := ConvergentPowerSeries σ 𝕜 ⧸ I) (Ideal.quotientMapₐ I (linSubst a) le_rfl) := by
    refine RingHom.Finite.of_comp_finite
      (f := (Ideal.Quotient.mkₐ 𝕜 (I.comap (linSubst a))).toRingHom) ?_
    have h : AlgHom.Finite (R := 𝕜) (A := ConvergentPowerSeries τ 𝕜)
        (B := ConvergentPowerSeries σ 𝕜 ⧸ I) ((Ideal.quotientMapₐ I (linSubst a) le_rfl).comp
          (Ideal.Quotient.mkₐ 𝕜 (I.comap (linSubst a)))) := by
      rw [Ideal.quotient_map_comp_mkₐ]
      exact ha
    exact h
  refine ⟨?_, ?_⟩
  · rw [key]
    exact hq.comp hc.1
  · rw [key]
    exact RingHom.Finite.comp hfin hc.2

/-- The zero ideal: the renaming by an enumeration of the variables. -/
theorem isNoetherNormalization_bot [DecidableEq σ] :
    IsNoetherNormalization (⊥ : Ideal (ConvergentPowerSeries σ 𝕜))
      (renameMatrix (Fintype.equivFin σ).symm) := by
  rw [IsNoetherNormalization, linSubst_renameMatrix]
  have he : Function.Bijective (rename (Fintype.equivFin σ).symm :
      ConvergentPowerSeries (Fin (Fintype.card σ)) 𝕜 →ₐ[𝕜] _) :=
    (renameEquiv (𝕜 := 𝕜) (Fintype.equivFin σ).symm).bijective
  refine ⟨fun f g hfg => he.1 ?_, AlgHom.Finite.of_surjective _
    (Ideal.Quotient.mk_surjective.comp he.2)⟩
  simpa [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, sub_eq_zero] using hfg

/-- In no variables, the convergent power series are the constants, and their nonzero elements are units. -/
theorem isUnit_of_isEmpty [IsEmpty σ] {f : ConvergentPowerSeries σ 𝕜} (hf : f ≠ 0) : IsUnit f := by
  rw [isUnit_iff]
  intro h
  apply hf
  apply Subtype.ext
  ext m
  rw [Subsingleton.elim m 0, coeff_zero_eq_constantCoeff_apply, h]
  simp

/-- In no variables, the only proper ideal is zero. -/
theorem eq_bot_of_isEmpty [IsEmpty σ] {I : Ideal (ConvergentPowerSeries σ 𝕜)} (hI : I ≠ ⊤) :
    I = ⊥ := by
  by_contra h
  obtain ⟨f, hfI, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact hI (Ideal.eq_top_of_isUnit_mem I hfI (isUnit_of_isEmpty hf0))

/-- The induction step for Noether normalization: a shear makes a nonzero element of the ideal regular in `w = X none`, and Weierstrass division reduces to the variables `τ`. -/
theorem exists_isNoetherNormalization_option [Infinite 𝕜]
    (ih : ∀ J : Ideal (ConvergentPowerSeries τ 𝕜), J ≠ ⊤ →
      ∃ d, ∃ c : Matrix (Fin d) τ 𝕜, IsNoetherNormalization J c)
    (I : Ideal (ConvergentPowerSeries (Option τ) 𝕜)) (hI : I ≠ ⊤) :
    ∃ d, ∃ c : Matrix (Fin d) (Option τ) 𝕜, IsNoetherNormalization I c := by
  classical
  by_cases hI0 : I = ⊥
  · rw [hI0]
    exact ⟨_, _, isNoetherNormalization_bot⟩
  obtain ⟨g, hgI, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  have hg : (g : MvPowerSeries (Option τ) 𝕜) ≠ 0 := fun h => hg0 (Subtype.ext h)
  obtain ⟨b, -, d, hreg⟩ := exists_isRegularOfOrder_subst_shear none hg
  set I₁ := I.comap (linSubst (shearMatrix none (-b)))
  have hG : shearEquiv none b g ∈ I₁ := by
    rw [Ideal.mem_comap, linSubst_shearMatrix]
    convert hgI using 1
    apply Subtype.ext
    change ((shearEquiv none (-b) (shearEquiv none b g) : ConvergentPowerSeries (Option τ) 𝕜) :
      MvPowerSeries (Option τ) 𝕜) = g
    rw [coe_shearEquiv, coe_shearEquiv]
    exact subst_shear_neg none b _
  obtain ⟨d', c, hc⟩ := ih (I₁.comap (linSubst (renameMatrix (Option.some : τ → Option τ))))
    (Ideal.comap_ne_top _ (Ideal.comap_ne_top _ hI))
  refine ⟨d', c * renameMatrix Option.some * shearMatrix none (-b), ?_⟩
  refine IsNoetherNormalization.comp ?_ (IsNoetherNormalization.comp ?_ hc)
  · rw [linSubst_shearMatrix]
    exact AlgHom.Finite.of_surjective _
      (Ideal.Quotient.mk_surjective.comp (shearEquiv none (-b)).surjective)
  · rw [linSubst_renameMatrix]
    exact finite_of_isRegularOfOrder I₁ hG (by rwa [coe_shearEquiv])

/-- **Noether normalization** for convergent power series: for a proper ideal `I` of `ConvergentPowerSeries σ 𝕜`, there are `d` and linear forms `ℓ₁, …, ℓ_d` such that the substitution `X k ↦ ℓ_k` makes `ConvergentPowerSeries σ 𝕜 ⧸ I` a finite module over `ConvergentPowerSeries (Fin d) 𝕜`, and this map is injective. -/
theorem exists_isNoetherNormalization [Infinite 𝕜] (I : Ideal (ConvergentPowerSeries σ 𝕜))
    (hI : I ≠ ⊤) : ∃ d, ∃ c : Matrix (Fin d) σ 𝕜, IsNoetherNormalization I c := by
  classical
  revert I
  refine Fintype.induction_empty_option
    (P := fun α => ∀ I : Ideal (ConvergentPowerSeries α 𝕜), I ≠ ⊤ →
      ∃ d, ∃ c : Matrix (Fin d) α 𝕜, IsNoetherNormalization I c)
    (fun α β _ e h I hI => ?_) (fun I hI => ?_) (fun α _ h => exists_isNoetherNormalization_option h) σ
  · classical
    let := Fintype.ofEquiv _ e.symm
    obtain ⟨d, c, hc⟩ := h (I.comap (linSubst (renameMatrix e))) (Ideal.comap_ne_top _ hI)
    refine ⟨d, c * renameMatrix e, IsNoetherNormalization.comp ?_ hc⟩
    rw [linSubst_renameMatrix]
    exact AlgHom.Finite.of_surjective _
      (Ideal.Quotient.mk_surjective.comp (renameEquiv (𝕜 := 𝕜) e).surjective)
  · rw [eq_bot_of_isEmpty hI]
    exact ⟨_, _, isNoetherNormalization_bot⟩

end Normalization

section Dimension

/-- Setting `w = X none` to zero kills `w`. -/
theorem killCompl_X_none :
    killCompl (Function.Embedding.some : τ ↪ Option τ) (X none : ConvergentPowerSeries (Option τ) 𝕜) =
      0 := by
  apply Subtype.ext
  rw [coe_killCompl, coe_X, MvPowerSeries.killCompl_X_eq_zero (by simp)]
  rfl

theorem killCompl_some_surjective :
    Function.Surjective (killCompl (Function.Embedding.some : τ ↪ Option τ) :
      ConvergentPowerSeries (Option τ) 𝕜 →ₐ[𝕜] ConvergentPowerSeries τ 𝕜) := fun f =>
  ⟨rename (Function.Embedding.some : τ ↪ Option τ) f,
    Subtype.ext (MvPowerSeries.killCompl_rename_app _)⟩

/-- The series that vanish at `w = X none = 0` are the multiples of `w`. This is Weierstrass division by `w`. -/
theorem ker_killCompl_some :
    RingHom.ker (killCompl (Function.Embedding.some : τ ↪ Option τ) :
      ConvergentPowerSeries (Option τ) 𝕜 →ₐ[𝕜] ConvergentPowerSeries τ 𝕜) = Ideal.span {X none} := by
  classical
  refine le_antisymm (fun f hf => ?_) ((Ideal.span_le).mpr (Set.singleton_subset_iff.mpr
    (RingHom.mem_ker.mpr killCompl_X_none)))
  have hreg : IsRegularOfOrder none 1
      ((X none : ConvergentPowerSeries (Option τ) 𝕜) : MvPowerSeries (Option τ) 𝕜) := by
    rw [coe_X]
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [Nat.lt_one_iff.mp hk, Finsupp.single_zero, coeff_zero_X]
    · simp [coeff_X]
  obtain ⟨⟨q, r⟩, ⟨hrd, hfqr⟩, -⟩ := existsUnique_div hreg f
  dsimp only at hrd hfqr
  have hr : rename (Function.Embedding.some : τ ↪ Option τ)
      (killCompl (Function.Embedding.some : τ ↪ Option τ) r) = r :=
    Subtype.ext (rename_killCompl_some fun m hm => hrd m (Nat.one_le_iff_ne_zero.mpr hm))
  have hr0 : killCompl (Function.Embedding.some : τ ↪ Option τ) r = 0 := by
    have h := RingHom.mem_ker.mp hf
    rwa [hfqr, map_add, map_mul, killCompl_X_none, mul_zero, zero_add] at h
  rw [hfqr, ← hr, hr0, map_zero, add_zero]
  exact Ideal.mul_mem_left _ q (Ideal.mem_span_singleton_self _)

/-- The ring of convergent power series in no variables is a field. -/
theorem isField_of_isEmpty [IsEmpty σ] : IsField (ConvergentPowerSeries σ 𝕜) :=
  ⟨exists_pair_ne _, mul_comm, fun ha => (isUnit_of_isEmpty ha).exists_right_inv⟩

theorem X_mem_nonZeroDivisors (i : σ) :
    (X i : ConvergentPowerSeries σ 𝕜) ∈ nonZeroDivisors (ConvergentPowerSeries σ 𝕜) := by
  classical
  refine mem_nonZeroDivisors_of_ne_zero fun h => ?_
  have h' := congrArg (fun f : ConvergentPowerSeries σ 𝕜 =>
    coeff (Finsupp.single i 1) (f : MvPowerSeries σ 𝕜)) h
  simp [coe_X] at h'

theorem X_mem_maximalIdeal (i : σ) :
    (X i : ConvergentPowerSeries σ 𝕜) ∈ IsLocalRing.maximalIdeal (ConvergentPowerSeries σ 𝕜) := by
  rw [mem_maximalIdeal_iff, coe_X, constantCoeff_X]

variable [Infinite 𝕜]

/-- Setting `w = X none` to zero lowers the Krull dimension by one. -/
theorem ringKrullDim_option :
    ringKrullDim (ConvergentPowerSeries (Option τ) 𝕜) = ringKrullDim (ConvergentPowerSeries τ 𝕜) + 1 := by
  rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (X_mem_nonZeroDivisors (σ := Option τ) (𝕜 := 𝕜) none)
    (X_mem_maximalIdeal (σ := Option τ) (𝕜 := 𝕜) none), ← ker_killCompl_some,
    ringKrullDim_eq_of_ringEquiv
    (Ideal.quotientKerAlgEquivOfSurjective (killCompl_some_surjective (τ := τ) (𝕜 := 𝕜))).toRingEquiv]

/-- The ring `ConvergentPowerSeries σ 𝕜` has Krull dimension the number of variables. -/
theorem ringKrullDim_eq_card : ringKrullDim (ConvergentPowerSeries σ 𝕜) = Fintype.card σ := by
  refine Fintype.induction_empty_option
    (P := fun α => ringKrullDim (ConvergentPowerSeries α 𝕜) = Fintype.card α)
    (fun α β _ e h => ?_) ?_ (fun α _ h => ?_) σ
  · let := Fintype.ofEquiv _ e.symm
    have h' : ringKrullDim (ConvergentPowerSeries α 𝕜) = Fintype.card α := h
    rw [← ringKrullDim_eq_of_ringEquiv (renameEquiv (𝕜 := 𝕜) e).toRingEquiv, h',
      Fintype.card_congr e]
  · rw [ringKrullDim_eq_zero_of_isField isField_of_isEmpty, Fintype.card_eq_zero]
    rfl
  · have h' : ringKrullDim (ConvergentPowerSeries α 𝕜) = Fintype.card α := h
    rw [ringKrullDim_option, h', Fintype.card_option, Nat.cast_add, Nat.cast_one]

/-- The dimension of a Noether normalization is the Krull dimension of the quotient. -/
theorem IsNoetherNormalization.ringKrullDim_quotient {I : Ideal (ConvergentPowerSeries σ 𝕜)} {d : ℕ}
    {c : Matrix (Fin d) σ 𝕜} (h : IsNoetherNormalization I c) :
    ringKrullDim (ConvergentPowerSeries σ 𝕜 ⧸ I) = d := by
  let : Algebra (ConvergentPowerSeries (Fin d) 𝕜) (ConvergentPowerSeries σ 𝕜 ⧸ I) :=
    RingHom.toAlgebra (R := ConvergentPowerSeries (Fin d) 𝕜) (S := ConvergentPowerSeries σ 𝕜 ⧸ I)
      ((Ideal.Quotient.mkₐ 𝕜 I).comp (linSubst c)).toRingHom
  have : Module.Finite (ConvergentPowerSeries (Fin d) 𝕜) (ConvergentPowerSeries σ 𝕜 ⧸ I) := h.2
  have : FaithfulSMul (ConvergentPowerSeries (Fin d) 𝕜) (ConvergentPowerSeries σ 𝕜 ⧸ I) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr h.1
  have hd := ringKrullDim_eq_of_isIntegral (ConvergentPowerSeries (Fin d) 𝕜)
    (ConvergentPowerSeries σ 𝕜 ⧸ I)
  rw [ringKrullDim_eq_card, Fintype.card_fin] at hd
  exact hd.symm

end Dimension

section LinearIndependent

theorem coeff_linearForm [DecidableEq σ] (c : σ → 𝕜) (i : σ) :
    coeff (Finsupp.single i 1) (linearForm c : MvPowerSeries σ 𝕜) = c i := by
  rw [coe_linearForm, map_sum]
  simp [coeff_X, Finsupp.single_left_inj one_ne_zero]

/-- The linear forms of a Noether normalization are linearly independent. -/
theorem IsNoetherNormalization.linearIndependent {I : Ideal (ConvergentPowerSeries σ 𝕜)} {d : ℕ}
    {c : Matrix (Fin d) σ 𝕜} (h : IsNoetherNormalization I c) :
    LinearIndependent 𝕜 (fun k => c k : Fin d → σ → 𝕜) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun g hg k => ?_
  have hinj : Function.Injective (linSubst c) := Function.Injective.of_comp h.1
  have hv : Matrix.vecMul g c = 0 := by
    rw [← hg]
    ext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  have h0 : linearForm g = 0 := hinj (by rw [linSubst_linearForm, hv, map_zero]; simp [linearForm])
  have := coeff_linearForm g k
  rw [h0] at this
  simpa using this.symm

end LinearIndependent

section NormalForm

theorem linSubst_one [DecidableEq σ] :
    linSubst (1 : Matrix σ σ 𝕜) = AlgHom.id 𝕜 (ConvergentPowerSeries σ 𝕜) := by
  have h : (1 : Matrix σ σ 𝕜) = renameMatrix id := by
    ext k j
    simp [renameMatrix, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [h, linSubst_renameMatrix]
  apply AlgHom.ext fun f => Subtype.ext ?_
  rw [coe_rename, MvPowerSeries.rename_id]
  rfl

/-- **Normal form of Noether normalization**: after an invertible linear change of coordinates
`A`, with inverse `B`, a Noether normalization of `I` is the inclusion of the first `d`
variables, and `d` is the Krull dimension of the quotient by `I`. The rows of `A` are the linear
forms of a Noether normalization of `I`, completed to a basis. -/
theorem exists_isNoetherNormalization_inl [Infinite 𝕜] [DecidableEq σ]
    (I : Ideal (ConvergentPowerSeries σ 𝕜)) (hI : I ≠ ⊤) :
    ∃ (d m : ℕ) (A : Matrix (Fin d ⊕ Fin m) σ 𝕜) (B : Matrix σ (Fin d ⊕ Fin m) 𝕜),
      A * B = 1 ∧ B * A = 1 ∧
      IsNoetherNormalization (I.comap (linSubst A)) (renameMatrix (Sum.inl : Fin d → _)) ∧
      ringKrullDim (ConvergentPowerSeries σ 𝕜 ⧸ I) = d := by
  classical
  obtain ⟨d, c, hc⟩ := exists_isNoetherNormalization I hI
  have hli := hc.linearIndependent
  let b₀ := Module.Basis.sumExtend hli
  have hb₀ : ∀ k, b₀ (Sum.inl k) = c k := fun k => by
    simp [b₀, Module.Basis.sumExtend, Equiv.Set.sumDiffSubset]
    rfl
  have : Finite (Fin d ⊕ Module.Basis.sumExtendIndex hli) := Module.Finite.finite_basis b₀
  have : Finite (Module.Basis.sumExtendIndex hli) :=
    Finite.of_injective (Sum.inr : _ → Fin d ⊕ _) Sum.inr_injective
  let e := Finite.equivFin (Module.Basis.sumExtendIndex hli)
  let b := b₀.reindex (Equiv.sumCongr (Equiv.refl _) e)
  let A : Matrix (Fin d ⊕ Fin _) σ 𝕜 := Matrix.of fun i j => b i j
  let B : Matrix σ (Fin d ⊕ Fin _) 𝕜 := Matrix.of fun j i => b.repr (Pi.single j 1) i
  have hBA : B * A = 1 := by
    ext j j'
    have h := congrFun (b.sum_repr (Pi.single j (1 : 𝕜))) j'
    rw [Finset.sum_apply] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.mul_apply]
    simp only [A, B, Matrix.of_apply]
    rw [h, Pi.single_apply, Matrix.one_apply]
    simp [eq_comm]
  have hAB : A * B = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (b.indexEquiv (Pi.basisFun 𝕜 σ))).mpr hBA
  have hrow : renameMatrix (Sum.inl : Fin d → _) * A = c := by
    ext k j
    rw [Matrix.mul_apply]
    simp only [renameMatrix, A, Matrix.of_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, b, Module.Basis.reindex_apply]
    exact congrFun (hb₀ k) j
  set J := I.comap (linSubst A)
  have hcomap : J.comap (linSubst B) = I := by
    ext f
    rw [Ideal.mem_comap, Ideal.mem_comap, linSubst_comp_apply, hBA, linSubst_one]
    rfl
  have hsurj : Function.Surjective ((Ideal.Quotient.mkₐ 𝕜 J).comp (linSubst B)) := fun x => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨linSubst A f, ?_⟩
    rw [AlgHom.comp_apply, linSubst_comp_apply, hAB, linSubst_one]
    rfl
  have hN := IsNoetherNormalization.comp (I := J) (a := B)
    (RingHom.Finite.of_surjective _ hsurj) (c := c) (by rw [hcomap]; exact hc)
  have hcB : c * B = renameMatrix Sum.inl := by
    rw [← congrArg (· * B) hrow, Matrix.mul_assoc, hAB, Matrix.mul_one]
  rw [hcB] at hN
  exact ⟨d, _, A, B, hAB, hBA, hN, hc.ringKrullDim_quotient⟩

end NormalForm

end ConvergentPowerSeries
