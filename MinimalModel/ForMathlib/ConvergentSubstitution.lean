/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Rename
import MinimalModel.ForMathlib.ConvergentPowerSeries

/-!
# Substitution in convergent power series

Let `𝕜` be a normed field and `σ`, `τ` finite types. This file shows that substituting convergent power series without constant term for the variables of a convergent power series gives a convergent power series. So substitution, renaming the variables and setting variables to zero are maps of rings of convergent power series. The proof of the Rückert basis theorem uses them for a change of coordinates and for the induction on the number of variables.

* `MvPowerSeries.weightedNorm_subst_le`: if `‖y j‖_t ≤ s j` for all `j`, then `‖f(y)‖_t ≤ ‖f‖_s`.
* `MvPowerSeries.IsConvergent.subst`: if `f` and the `y j` are convergent and the `y j` have no constant term, then `f(y)` is convergent.
* `MvPowerSeries.IsConvergent.rename` and `MvPowerSeries.IsConvergent.killCompl`: renaming the variables and setting the variables outside an embedding to zero keep a series convergent.
* `ConvergentPowerSeries.subst`, `ConvergentPowerSeries.rename`, `ConvergentPowerSeries.renameEquiv` and `ConvergentPowerSeries.killCompl`: the corresponding maps of algebras of convergent power series.

Mathlib has the substitution of formal power series (`MvPowerSeries.subst`) and the renaming of variables (`MvPowerSeries.rename`), with no estimates. The estimates here can go upstream with the convergent power series.
-/

open scoped ENNReal NNReal
open Finset

noncomputable section

namespace MvPowerSeries

variable {σ τ 𝕜 : Type*} [Fintype σ] [Fintype τ] [NormedField 𝕜]

section Subst

omit [Fintype σ] in
/-- The norm of a monomial in the series `y j` is at most the same monomial in their norms. -/
theorem weightedNorm_prod_pow_le (t : τ → ℝ≥0) (y : σ → MvPowerSeries τ 𝕜) (m : σ →₀ ℕ) :
    weightedNorm t (m.prod fun j e => y j ^ e) ≤ m.prod fun j e => weightedNorm t (y j) ^ e := by
  unfold Finsupp.prod
  refine (le_prod_of_submultiplicative (weightedNorm t)
    (le_of_eq (weightedNorm_one (σ := τ) (𝕜 := 𝕜) t)) (weightedNorm_mul_le t) _ _).trans ?_
  exact prod_le_prod fun j _ => weightedNorm_pow_le t _ _

theorem polyWeight_eq_prod (s : σ → ℝ≥0) (m : σ →₀ ℕ) :
    polyWeight s m = m.prod fun j e => (s j : ℝ≥0∞) ^ e :=
  (Finsupp.prod_fintype m _ fun _ => pow_zero _).symm

/-- The substitution estimate: if `‖y j‖_t ≤ s j` for all `j`, then `‖f(y)‖_t ≤ ‖f‖_s`. -/
theorem weightedNorm_subst_le (s : σ → ℝ≥0) (t : τ → ℝ≥0) {y : σ → MvPowerSeries τ 𝕜}
    (hy : HasSubst y) (hyt : ∀ j, weightedNorm t (y j) ≤ s j) (f : MvPowerSeries σ 𝕜) :
    weightedNorm t (subst y f) ≤ weightedNorm s f := by
  have hcoeff : ∀ n, (‖coeff n (subst y f)‖₊ : ℝ≥0∞) ≤
      ∑' m, (‖coeff m f‖₊ : ℝ≥0∞) * ‖coeff n (m.prod fun j e => y j ^ e)‖₊ := by
    intro n
    rw [coeff_subst hy, finsum_eq_sum _ (coeff_subst_finite hy f n)]
    refine (ENNReal.coe_le_coe.mpr (nnnorm_sum_le _ _)).trans ?_
    rw [ENNReal.ofNNReal_finsetSum]
    refine le_trans (le_of_eq (sum_congr rfl fun m _ => ?_)) (ENNReal.sum_le_tsum _)
    rw [smul_eq_mul, nnnorm_mul, ENNReal.coe_mul]
  calc weightedNorm t (subst y f)
      ≤ ∑' n, (∑' m, (‖coeff m f‖₊ : ℝ≥0∞) * ‖coeff n (m.prod fun j e => y j ^ e)‖₊) *
          polyWeight t n :=
        ENNReal.tsum_le_tsum fun n => mul_le_mul_left (hcoeff n) _
    _ = ∑' m, (‖coeff m f‖₊ : ℝ≥0∞) * weightedNorm t (m.prod fun j e => y j ^ e) := by
        simp_rw [← ENNReal.tsum_mul_right, mul_assoc]
        rw [ENNReal.tsum_comm]
        simp_rw [ENNReal.tsum_mul_left]
        rfl
    _ ≤ ∑' m, (‖coeff m f‖₊ : ℝ≥0∞) * polyWeight s m := by
        refine ENNReal.tsum_le_tsum fun m => mul_le_mul_right ?_ _
        refine (weightedNorm_prod_pow_le t y m).trans ?_
        rw [polyWeight_eq_prod]
        exact prod_le_prod fun j _ => pow_le_pow_left' (hyt j) _

omit [Fintype σ] [Fintype τ] in
/-- Finitely many conditions on a polyradius that are kept by shrinking the polyradius, each satisfied by a polyradius with positive entries, are satisfied together by one polyradius with positive entries. -/
theorem exists_pos_forall {ι : Type*} [Finite ι] (P : ι → (τ → ℝ≥0) → Prop)
    (hP : ∀ i t t', t' ≤ t → P i t → P i t')
    (h : ∀ i, ∃ t : τ → ℝ≥0, (∀ k, 0 < t k) ∧ P i t) :
    ∃ t : τ → ℝ≥0, (∀ k, 0 < t k) ∧ ∀ i, P i t := by
  classical
  have := Fintype.ofFinite ι
  choose t ht hPt using h
  suffices H : ∀ S : Finset ι, ∃ u : τ → ℝ≥0, (∀ k, 0 < u k) ∧ ∀ i ∈ S, P i u by
    obtain ⟨u, hu, hPu⟩ := H univ
    exact ⟨u, hu, fun i => hPu i (mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun _ => one_pos, by simp⟩
  | insert j S _ ih =>
    obtain ⟨u, hu, hPu⟩ := ih
    refine ⟨u ⊓ t j, fun k => lt_min (hu k) (ht j k), fun i hi => ?_⟩
    rcases mem_insert.mp hi with rfl | hi
    · exact hP _ _ _ inf_le_right (hPt i)
    · exact hP _ _ _ inf_le_left (hPu i hi)

omit [Fintype σ] in
/-- A convergent series without constant term has norm as small as we want for a small polyradius. -/
theorem IsConvergent.exists_weightedNorm_le {y : MvPowerSeries τ 𝕜} (hy : IsConvergent y)
    (hy0 : constantCoeff y = 0) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ t : τ → ℝ≥0, (∀ k, 0 < t k) ∧ weightedNorm t y ≤ ε := by
  obtain ⟨t, ht, hyt⟩ := hy
  set M := (weightedNorm t y).toNNReal
  have hM : weightedNorm t y = M := (ENNReal.coe_toNNReal hyt.ne).symm
  have hM1 : (0 : ℝ≥0) < M + 1 := add_pos_of_nonneg_of_pos zero_le one_pos
  set c : ℝ≥0 := min 1 (ε / (M + 1))
  have hc0 : 0 < c := lt_min one_pos (div_pos hε hM1)
  refine ⟨c • t, fun k => mul_pos hc0 (ht k), ?_⟩
  refine (weightedNorm_smul_le t (min_le_left _ _) hy0).trans ?_
  rw [hM, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  calc c * M ≤ ε / (M + 1) * (M + 1) :=
        mul_le_mul' (min_le_right _ _) (le_add_of_nonneg_right zero_le_one)
    _ = ε := div_mul_cancel₀ _ hM1.ne'

/-- Substituting convergent series without constant term in a convergent series gives a convergent series. -/
theorem IsConvergent.subst {y : σ → MvPowerSeries τ 𝕜} (hy : ∀ j, IsConvergent (y j))
    (hy0 : ∀ j, constantCoeff (y j) = 0) {f : MvPowerSeries σ 𝕜} (hf : IsConvergent f) :
    IsConvergent (MvPowerSeries.subst y f) := by
  obtain ⟨s, hs, hfs⟩ := hf
  obtain ⟨t, ht, hyt⟩ := exists_pos_forall (fun j t => weightedNorm t (y j) ≤ s j)
    (fun j t t' h hj => (weightedNorm_mono h _).trans hj)
    (fun j => (hy j).exists_weightedNorm_le (hy0 j) (hs j))
  exact ⟨t, ht,
    (weightedNorm_subst_le s t (hasSubst_of_constantCoeff_zero hy0) hyt f).trans_lt hfs⟩

/-- Renaming the variables keeps a series convergent. -/
theorem IsConvergent.rename (e : σ → τ) {f : MvPowerSeries σ 𝕜} (hf : IsConvergent f) :
    IsConvergent (rename e f) := by
  rw [rename_eq_subst]
  exact hf.subst (fun j => isConvergent_X (e j)) (fun j => constantCoeff_X (e j))

/-- Setting the variables outside an embedding to zero does not increase the norm. -/
theorem weightedNorm_killCompl_le (e : σ ↪ τ) (t : τ → ℝ≥0) (p : MvPowerSeries τ 𝕜) :
    weightedNorm (t ∘ e) (killCompl e p) ≤ weightedNorm t p := by
  have hw : ∀ x : σ →₀ ℕ, polyWeight (t ∘ e) x = polyWeight t (Finsupp.embDomain e x) := by
    intro x
    rw [polyWeight_eq_prod, polyWeight_eq_prod, Finsupp.prod_embDomain]
    rfl
  unfold weightedNorm
  simp_rw [coeff_killCompl, hw]
  exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun x => Finsupp.embDomain e x)
    (Finsupp.embDomain_injective e) (fun n => (‖coeff n p‖₊ : ℝ≥0∞) * polyWeight t n)

/-- Setting the variables outside an embedding to zero keeps a series convergent. -/
theorem IsConvergent.killCompl (e : σ ↪ τ) {p : MvPowerSeries τ 𝕜} (hp : IsConvergent p) :
    IsConvergent (killCompl e p) := by
  obtain ⟨t, ht, hpt⟩ := hp
  exact ⟨t ∘ e, fun k => ht (e k), (weightedNorm_killCompl_le e t p).trans_lt hpt⟩

end Subst

end MvPowerSeries

open MvPowerSeries

namespace ConvergentPowerSeries

variable {σ τ 𝕜 : Type*} [Fintype σ] [Fintype τ] [NormedField 𝕜]

/-- The substitution of convergent power series `y j` without constant term for the variables, as a map of algebras of convergent power series. -/
def subst (y : σ → MvPowerSeries τ 𝕜) (hy : ∀ j, IsConvergent (y j))
    (hy0 : ∀ j, constantCoeff (y j) = 0) :
    ConvergentPowerSeries σ 𝕜 →ₐ[𝕜] ConvergentPowerSeries τ 𝕜 :=
  ((substAlgHom (hasSubst_of_constantCoeff_zero hy0)).comp
    (convergentSubalgebra σ 𝕜).val).codRestrict (convergentSubalgebra τ 𝕜) fun f => by
      change IsConvergent (substAlgHom (hasSubst_of_constantCoeff_zero hy0) (f : MvPowerSeries σ 𝕜))
      rw [coe_substAlgHom]
      exact (f.2 : IsConvergent _).subst hy hy0

@[simp]
theorem coe_subst (y : σ → MvPowerSeries τ 𝕜) (hy : ∀ j, IsConvergent (y j))
    (hy0 : ∀ j, constantCoeff (y j) = 0) (f : ConvergentPowerSeries σ 𝕜) :
    (subst y hy hy0 f : MvPowerSeries τ 𝕜) = MvPowerSeries.subst y (f : MvPowerSeries σ 𝕜) := by
  change substAlgHom (hasSubst_of_constantCoeff_zero hy0) (f : MvPowerSeries σ 𝕜) = _
  rw [coe_substAlgHom]

/-- Renaming the variables, as a map of algebras of convergent power series. -/
def rename (e : σ → τ) : ConvergentPowerSeries σ 𝕜 →ₐ[𝕜] ConvergentPowerSeries τ 𝕜 :=
  ((MvPowerSeries.rename e).comp (convergentSubalgebra σ 𝕜).val).codRestrict
    (convergentSubalgebra τ 𝕜) fun f => (f.2 : IsConvergent _).rename e

@[simp]
theorem coe_rename (e : σ → τ) (f : ConvergentPowerSeries σ 𝕜) :
    (rename e f : MvPowerSeries τ 𝕜) = MvPowerSeries.rename e (f : MvPowerSeries σ 𝕜) :=
  rfl

/-- An equivalence of the variables gives an equivalence of the algebras of convergent power series. The finite type structures on `σ` and `τ` are arbitrary, so this also compares two of them. -/
def renameEquiv (e : σ ≃ τ) : ConvergentPowerSeries σ 𝕜 ≃ₐ[𝕜] ConvergentPowerSeries τ 𝕜 :=
  AlgEquiv.ofAlgHom (rename e) (rename e.symm)
    (AlgHom.ext fun f => Subtype.ext <| by simp)
    (AlgHom.ext fun f => Subtype.ext <| by simp)

/-- Setting the variables outside an embedding to zero, as a map of algebras of convergent power series. -/
def killCompl (e : σ ↪ τ) : ConvergentPowerSeries τ 𝕜 →ₐ[𝕜] ConvergentPowerSeries σ 𝕜 :=
  ((MvPowerSeries.killCompl e).comp (convergentSubalgebra τ 𝕜).val).codRestrict
    (convergentSubalgebra σ 𝕜) fun f => (f.2 : IsConvergent _).killCompl e

@[simp]
theorem coe_killCompl (e : σ ↪ τ) (f : ConvergentPowerSeries τ 𝕜) :
    (killCompl e f : MvPowerSeries σ 𝕜) = MvPowerSeries.killCompl e (f : MvPowerSeries τ 𝕜) :=
  rfl

end ConvergentPowerSeries
