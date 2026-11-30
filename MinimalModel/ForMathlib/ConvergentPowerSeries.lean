/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.MvPowerSeries.Trunc

/-!
# Convergent power series

Let `𝕜` be a normed field and `σ` a finite type. This file defines the convergent power series in the variables `σ` over `𝕜` and shows that they form a local ring. For `σ = Fin n` and `𝕜 = ℂ`, this is the ring `ℂ{z₁, …, zₙ}` of germs of holomorphic functions at the origin of `ℂⁿ`. It is the first step of the proof that the local rings of a complex space are noetherian (the Rückert basis theorem). Mathlib has no convergent power series yet. `Mathlib.RingTheory.MvPowerSeries.Restricted` needs an ultrametric norm, so it does not apply to `ℂ`.

The file uses formal power series (`MvPowerSeries`) with a weighted `ℓ¹` norm, not `FormalMultilinearSeries`. The ring operations of `MvPowerSeries` are the ones that Weierstrass division needs, and the weighted norm is submultiplicative, so the estimates are short.

* `MvPowerSeries.polyWeight s m`: the weight `s ^ m = ∏ i, s i ^ m i` of the monomial `m` for the polyradius `s`.
* `MvPowerSeries.weightedNorm s f`: the norm `∑ |a_m| s ^ m` in `[0, ∞]`. It satisfies the triangle inequality (`weightedNorm_add_le`) and it is submultiplicative (`weightedNorm_mul_le`).
* `MvPowerSeries.weightedNorm_smul_le`: for a series without constant term, a smaller polyradius `t • s` with `t ≤ 1` makes the norm at most `t` times smaller.
* `MvPowerSeries.weightedNorm_inv_one_sub_le`: for a series `g` without constant term, the norm of `(1 - g)⁻¹` is at most `∑ ‖g‖ ^ k`.
* `MvPowerSeries.IsConvergent f`: the weighted norm of `f` is finite for a polyradius with positive entries. `isConvergent_iff_exists_bound` shows that this is the usual condition, a bound `|a_m| r ^ m ≤ C` for a polyradius `r` with positive entries.
* `MvPowerSeries.IsConvergent.inv`: the inverse of a convergent power series is convergent.
* `MvPowerSeries.convergentSubalgebra σ 𝕜` and `ConvergentPowerSeries σ 𝕜`: the subalgebra and the ring of convergent power series. It contains the polynomials (`MvPowerSeries.isConvergent_coe`).
* `ConvergentPowerSeries.isUnit_iff`: a convergent power series is a unit exactly when its constant coefficient is not zero. So the ring is local (`ConvergentPowerSeries.instIsLocalRing`), and its maximal ideal is the ideal of the series without constant term (`ConvergentPowerSeries.mem_maximalIdeal_iff`).

The next steps are Weierstrass division with the convergence estimates, Weierstrass preparation, and the Rückert basis theorem. These general facts are not in Mathlib. They can go upstream.
-/

open scoped ENNReal NNReal
open Finset

noncomputable section

namespace MvPowerSeries

variable {σ 𝕜 : Type*} [Fintype σ] [NormedField 𝕜]

section Weight

/-- The weight `s ^ m = ∏ i, s i ^ m i` of the monomial `m` for the polyradius `s`. -/
def polyWeight (s : σ → ℝ≥0) (m : σ →₀ ℕ) : ℝ≥0∞ :=
  ∏ i, (s i : ℝ≥0∞) ^ m i

theorem polyWeight_add (s : σ → ℝ≥0) (a b : σ →₀ ℕ) :
    polyWeight s (a + b) = polyWeight s a * polyWeight s b := by
  simp [polyWeight, pow_add, prod_mul_distrib]

@[simp]
theorem polyWeight_zero (s : σ → ℝ≥0) : polyWeight s 0 = 1 := by
  simp [polyWeight]

theorem polyWeight_mono {s t : σ → ℝ≥0} (h : s ≤ t) (m : σ →₀ ℕ) :
    polyWeight s m ≤ polyWeight t m :=
  prod_le_prod fun i _ => pow_le_pow_left' (ENNReal.coe_le_coe.mpr (h i)) _

theorem polyWeight_ne_top (s : σ → ℝ≥0) (m : σ →₀ ℕ) : polyWeight s m ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

/-- Scaling the polyradius by `t` scales the weight by `t ^ |m|`. -/
theorem polyWeight_smul (t : ℝ≥0) (s : σ → ℝ≥0) (m : σ →₀ ℕ) :
    polyWeight (t • s) m = (t : ℝ≥0∞) ^ m.degree * polyWeight s m := by
  simp only [polyWeight, Pi.smul_apply, smul_eq_mul, ENNReal.coe_mul, mul_pow, prod_mul_distrib,
    prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]

end Weight

section Norm

/-- The weighted `ℓ¹` norm `∑ |a_m| s ^ m` of a power series for the polyradius `s`, with values in `[0, ∞]`. -/
def weightedNorm (s : σ → ℝ≥0) (f : MvPowerSeries σ 𝕜) : ℝ≥0∞ :=
  ∑' m, (‖coeff m f‖₊ : ℝ≥0∞) * polyWeight s m

theorem enorm_coeff_mul_le_weightedNorm (s : σ → ℝ≥0) (f : MvPowerSeries σ 𝕜) (m : σ →₀ ℕ) :
    (‖coeff m f‖₊ : ℝ≥0∞) * polyWeight s m ≤ weightedNorm s f :=
  ENNReal.le_tsum (f := fun m => (‖coeff m f‖₊ : ℝ≥0∞) * polyWeight s m) m

theorem weightedNorm_mono {s t : σ → ℝ≥0} (h : s ≤ t) (f : MvPowerSeries σ 𝕜) :
    weightedNorm s f ≤ weightedNorm t f :=
  ENNReal.tsum_le_tsum fun m => mul_le_mul_right (polyWeight_mono h m) _

@[simp]
theorem weightedNorm_zero (s : σ → ℝ≥0) : weightedNorm s (0 : MvPowerSeries σ 𝕜) = 0 := by
  simp [weightedNorm]

theorem weightedNorm_add_le (s : σ → ℝ≥0) (f g : MvPowerSeries σ 𝕜) :
    weightedNorm s (f + g) ≤ weightedNorm s f + weightedNorm s g := by
  rw [weightedNorm, weightedNorm, weightedNorm, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun m => ?_
  rw [map_add, ← add_mul, ← ENNReal.coe_add]
  exact mul_le_mul_left (ENNReal.coe_le_coe.mpr (nnnorm_add_le _ _)) _

@[simp]
theorem weightedNorm_neg (s : σ → ℝ≥0) (f : MvPowerSeries σ 𝕜) :
    weightedNorm s (-f) = weightedNorm s f := by
  simp [weightedNorm]

theorem weightedNorm_sum_le (s : σ → ℝ≥0) {ι : Type*} (I : Finset ι)
    (f : ι → MvPowerSeries σ 𝕜) :
    weightedNorm s (∑ i ∈ I, f i) ≤ ∑ i ∈ I, weightedNorm s (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (weightedNorm_add_le s _ _).trans (add_le_add le_rfl ih)

theorem weightedNorm_C (s : σ → ℝ≥0) (a : 𝕜) :
    weightedNorm s (C a : MvPowerSeries σ 𝕜) = ‖a‖₊ := by
  classical
  rw [weightedNorm, tsum_eq_single 0 fun m hm => by simp [coeff_C, hm]]
  simp

@[simp]
theorem weightedNorm_one (s : σ → ℝ≥0) : weightedNorm s (1 : MvPowerSeries σ 𝕜) = 1 := by
  rw [← map_one (C (σ := σ) (R := 𝕜)), weightedNorm_C, nnnorm_one, ENNReal.coe_one]

theorem weightedNorm_X (s : σ → ℝ≥0) (i : σ) :
    weightedNorm s (X i : MvPowerSeries σ 𝕜) = s i := by
  classical
  rw [weightedNorm, tsum_eq_single (Finsupp.single i 1) fun m hm => by simp [coeff_X, hm]]
  simp [coeff_X, polyWeight, Finsupp.single_apply, pow_ite]

omit [Fintype σ] in
/-- The sum over the antidiagonals of a product is the product of the sums. -/
theorem tsum_sum_antidiagonal [DecidableEq σ] (F G : (σ →₀ ℕ) → ℝ≥0∞) :
    ∑' m, ∑ p ∈ antidiagonal m, F p.1 * G p.2 = (∑' a, F a) * ∑' b, G b := by
  calc ∑' m, ∑ p ∈ antidiagonal m, F p.1 * G p.2
      = ∑' m, ∑' p : antidiagonal m, F p.1.1 * G p.1.2 := by
        congr 1
        ext m
        exact (Finset.tsum_subtype (antidiagonal m) fun p => F p.1 * G p.2).symm
    _ = ∑' x : (Σ m : σ →₀ ℕ, antidiagonal m), F x.2.1.1 * G x.2.1.2 :=
        (ENNReal.tsum_sigma' fun x : (Σ m : σ →₀ ℕ, antidiagonal m) => F x.2.1.1 * G x.2.1.2).symm
    _ = ∑' p : (σ →₀ ℕ) × (σ →₀ ℕ), F p.1 * G p.2 :=
        HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq fun p => F p.1 * G p.2
    _ = (∑' a, F a) * ∑' b, G b := by
        rw [ENNReal.tsum_prod (f := fun a b => F a * G b), ← ENNReal.tsum_mul_right]
        simp_rw [ENNReal.tsum_mul_left]

theorem weightedNorm_mul_le (s : σ → ℝ≥0) (f g : MvPowerSeries σ 𝕜) :
    weightedNorm s (f * g) ≤ weightedNorm s f * weightedNorm s g := by
  classical
  rw [weightedNorm, weightedNorm, weightedNorm, ← tsum_sum_antidiagonal]
  refine ENNReal.tsum_le_tsum fun m => ?_
  rw [coeff_mul]
  refine (mul_le_mul_left (ENNReal.coe_le_coe.mpr (nnnorm_sum_le _ _)) _).trans ?_
  rw [ENNReal.ofNNReal_finsetSum, sum_mul]
  refine sum_le_sum fun p hp => ?_
  rw [mem_antidiagonal] at hp
  rw [← hp, polyWeight_add, nnnorm_mul, ENNReal.coe_mul]
  exact le_of_eq (by ring)

theorem weightedNorm_pow_le (s : σ → ℝ≥0) (f : MvPowerSeries σ 𝕜) (k : ℕ) :
    weightedNorm s (f ^ k) ≤ weightedNorm s f ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (weightedNorm_mul_le s _ _).trans (mul_le_mul_left ih _)

/-- If the constant coefficient of `g` is zero, then scaling the polyradius by `t ≤ 1` scales the norm by at most `t`. -/
theorem weightedNorm_smul_le (s : σ → ℝ≥0) {t : ℝ≥0} (ht : t ≤ 1) {g : MvPowerSeries σ 𝕜}
    (hg : constantCoeff g = 0) : weightedNorm (t • s) g ≤ t * weightedNorm s g := by
  rw [weightedNorm, weightedNorm, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun m => ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp [hg]
  rw [polyWeight_smul, mul_left_comm]
  refine mul_le_mul_left ?_ _
  have hd : 1 ≤ m.degree := Nat.one_le_iff_ne_zero.mpr fun h => hm ((Finsupp.degree_eq_zero_iff m).mp h)
  calc (t : ℝ≥0∞) ^ m.degree ≤ (t : ℝ≥0∞) ^ 1 :=
        pow_le_pow_right_of_le_one' (ENNReal.coe_le_one_iff.mpr ht) hd
    _ = t := pow_one _

/-- For `g` without constant term, the norm of the inverse of `1 - g` is at most the sum of the geometric series of the norm of `g`. -/
theorem weightedNorm_inv_one_sub_le (s : σ → ℝ≥0) {g : MvPowerSeries σ 𝕜}
    (hg : constantCoeff g = 0) :
    weightedNorm s (1 - g)⁻¹ ≤ ∑' k : ℕ, weightedNorm s g ^ k := by
  have h1 : constantCoeff (1 - g) ≠ 0 := by simp [hg]
  set h := (1 - g)⁻¹
  rw [weightedNorm, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  set N := F.sup Finsupp.degree + 1
  set P := ∑ k ∈ range N, g ^ k
  have hcoeff : ∀ m ∈ F, coeff m h = coeff m P := by
    intro m hm
    have hhP : h - P = h * g ^ N := by
      have : h * (1 - g) = 1 := MvPowerSeries.inv_mul_cancel _ h1
      calc h - P = h - h * (1 - g) * P := by rw [this, one_mul]
        _ = h * (1 - (1 - g) * P) := by ring
        _ = h * g ^ N := by rw [mul_neg_geom_sum, sub_sub_cancel]
    rw [← sub_eq_zero, ← map_sub, hhP]
    refine coeff_of_lt_order ?_
    refine lt_of_lt_of_le ?_ (le_order_mul.trans' (le_add_self))
    refine lt_of_lt_of_le ?_ (le_order_pow_of_constantCoeff_eq_zero N hg)
    exact_mod_cast Nat.lt_succ_of_le (le_sup hm)
  calc ∑ m ∈ F, (‖coeff m h‖₊ : ℝ≥0∞) * polyWeight s m
      = ∑ m ∈ F, (‖coeff m P‖₊ : ℝ≥0∞) * polyWeight s m :=
        sum_congr rfl fun m hm => by rw [hcoeff m hm]
    _ ≤ weightedNorm s P := ENNReal.sum_le_tsum F
    _ ≤ ∑ k ∈ range N, weightedNorm s (g ^ k) := weightedNorm_sum_le s _ _
    _ ≤ ∑ k ∈ range N, weightedNorm s g ^ k := sum_le_sum fun k _ => weightedNorm_pow_le s g k
    _ ≤ ∑' k : ℕ, weightedNorm s g ^ k := ENNReal.sum_le_tsum _

/-- The sum of the weights of all monomials is at most the product of the geometric series of the radii. -/
theorem tsum_polyWeight_le (s : σ → ℝ≥0) :
    ∑' m : σ →₀ ℕ, polyWeight s m ≤ ∏ i, ∑' k : ℕ, (s i : ℝ≥0∞) ^ k := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  let t : σ → Finset ℕ := fun i => F.image fun m => m i
  calc ∑ m ∈ F, polyWeight s m
      = ∑ x ∈ F.image (fun m : σ →₀ ℕ => (m : σ → ℕ)), ∏ i, (s i : ℝ≥0∞) ^ x i := by
        rw [sum_image fun a _ b _ h => DFunLike.coe_injective h]
        rfl
    _ ≤ ∑ x ∈ Fintype.piFinset t, ∏ i, (s i : ℝ≥0∞) ^ x i := by
        refine sum_le_sum_of_subset fun x hx => ?_
        obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
        exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hm
    _ = ∏ i, ∑ k ∈ t i, (s i : ℝ≥0∞) ^ k := (prod_univ_sum t fun i k => (s i : ℝ≥0∞) ^ k).symm
    _ ≤ ∏ i, ∑' k : ℕ, (s i : ℝ≥0∞) ^ k :=
        prod_le_prod fun i _ => ENNReal.sum_le_tsum _

end Norm

section Convergent

/-- A power series is convergent when its weighted norm is finite for a polyradius with positive entries. For `σ = Fin n` and `𝕜 = ℂ`, these are the elements of the ring `ℂ{z₁, …, zₙ}`. -/
def IsConvergent (f : MvPowerSeries σ 𝕜) : Prop :=
  ∃ s : σ → ℝ≥0, (∀ i, 0 < s i) ∧ weightedNorm s f < ⊤

/-- A power series is convergent exactly when its coefficients satisfy the Cauchy bound `|a_m| r ^ m ≤ C` for a polyradius `r` with positive entries. -/
theorem isConvergent_iff_exists_bound {f : MvPowerSeries σ 𝕜} :
    IsConvergent f ↔ ∃ r : σ → ℝ≥0, (∀ i, 0 < r i) ∧
      ∃ C : ℝ≥0, ∀ m, ‖coeff m f‖₊ * ∏ i, r i ^ m i ≤ C := by
  constructor
  · rintro ⟨s, hs, hf⟩
    refine ⟨s, hs, (weightedNorm s f).toNNReal, fun m => ?_⟩
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hf.ne]
    push_cast
    exact enorm_coeff_mul_le_weightedNorm s f m
  · rintro ⟨r, hr, C, hC⟩
    refine ⟨(2⁻¹ : ℝ≥0) • r, fun i => mul_pos (by norm_num) (hr i), ?_⟩
    calc weightedNorm ((2⁻¹ : ℝ≥0) • r) f
        ≤ ∑' m : σ →₀ ℕ, (C : ℝ≥0∞) * polyWeight (fun _ => (2⁻¹ : ℝ≥0)) m := by
          refine ENNReal.tsum_le_tsum fun m => ?_
          have hm : (‖coeff m f‖₊ : ℝ≥0∞) * polyWeight r m ≤ C := by
            have := ENNReal.coe_le_coe.mpr (hC m)
            push_cast at this
            exact this
          have hw : polyWeight (fun _ => (2⁻¹ : ℝ≥0)) m = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ^ m.degree := by
            have := polyWeight_smul (2⁻¹ : ℝ≥0) (fun _ => 1) m
            simp only [polyWeight, ENNReal.coe_one, one_pow, prod_const_one, mul_one] at this
            simpa [polyWeight] using this
          rw [polyWeight_smul, hw, mul_left_comm, mul_comm (C : ℝ≥0∞)]
          exact mul_le_mul_right hm _
      _ = C * ∑' m : σ →₀ ℕ, polyWeight (fun _ => (2⁻¹ : ℝ≥0)) m := ENNReal.tsum_mul_left
      _ ≤ C * ∏ _i : σ, ∑' k : ℕ, ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ^ k :=
          mul_le_mul_right (tsum_polyWeight_le _) _
      _ < ⊤ := by
          rw [ENNReal.tsum_geometric, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat,
            ENNReal.one_sub_inv_two, inv_inv, prod_const]
          exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top)

theorem IsConvergent.exists_common {f g : MvPowerSeries σ 𝕜} (hf : IsConvergent f)
    (hg : IsConvergent g) :
    ∃ s : σ → ℝ≥0, (∀ i, 0 < s i) ∧ weightedNorm s f < ⊤ ∧ weightedNorm s g < ⊤ := by
  obtain ⟨s, hs, hfs⟩ := hf
  obtain ⟨t, ht, hgt⟩ := hg
  exact ⟨s ⊓ t, fun i => lt_min (hs i) (ht i), (weightedNorm_mono inf_le_left f).trans_lt hfs,
    (weightedNorm_mono inf_le_right g).trans_lt hgt⟩

theorem isConvergent_C (a : 𝕜) : IsConvergent (C a : MvPowerSeries σ 𝕜) :=
  ⟨1, fun _ => one_pos, by rw [weightedNorm_C]; exact ENNReal.coe_lt_top⟩

theorem isConvergent_zero : IsConvergent (0 : MvPowerSeries σ 𝕜) := by
  simpa using isConvergent_C (σ := σ) (0 : 𝕜)

theorem isConvergent_one : IsConvergent (1 : MvPowerSeries σ 𝕜) := by
  simpa using isConvergent_C (σ := σ) (1 : 𝕜)

theorem isConvergent_X (i : σ) : IsConvergent (X i : MvPowerSeries σ 𝕜) :=
  ⟨1, fun _ => one_pos, by rw [weightedNorm_X]; exact ENNReal.coe_lt_top⟩

theorem IsConvergent.add {f g : MvPowerSeries σ 𝕜} (hf : IsConvergent f) (hg : IsConvergent g) :
    IsConvergent (f + g) := by
  obtain ⟨s, hs, hfs, hgs⟩ := hf.exists_common hg
  exact ⟨s, hs, (weightedNorm_add_le s f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hfs, hgs⟩)⟩

theorem IsConvergent.neg {f : MvPowerSeries σ 𝕜} (hf : IsConvergent f) : IsConvergent (-f) := by
  obtain ⟨s, hs, hfs⟩ := hf
  exact ⟨s, hs, by rwa [weightedNorm_neg]⟩

theorem IsConvergent.mul {f g : MvPowerSeries σ 𝕜} (hf : IsConvergent f) (hg : IsConvergent g) :
    IsConvergent (f * g) := by
  obtain ⟨s, hs, hfs, hgs⟩ := hf.exists_common hg
  exact ⟨s, hs, (weightedNorm_mul_le s f g).trans_lt (ENNReal.mul_lt_top hfs hgs)⟩

/-- The inverse of a convergent power series is convergent. When the constant coefficient is not zero, this is the inverse in the ring of power series. -/
theorem IsConvergent.inv {f : MvPowerSeries σ 𝕜} (hf : IsConvergent f) :
    IsConvergent f⁻¹ := by
  set c := constantCoeff f with hc
  rcases eq_or_ne c 0 with h0 | h0
  · rw [MvPowerSeries.inv_eq_zero.mpr h0]
    exact isConvergent_zero
  set g := 1 - C c⁻¹ * f with hgdef
  have hg0 : constantCoeff g = 0 := by
    simp [hgdef, ← hc, inv_mul_cancel₀ h0]
  have hfg : f = C c * (1 - g) := by
    rw [hgdef, sub_sub_cancel, ← mul_assoc, ← map_mul, mul_inv_cancel₀ h0, map_one, one_mul]
  have h1 : constantCoeff (1 - g) ≠ 0 := by simp [hg0]
  have hinv : f⁻¹ = C c⁻¹ * (1 - g)⁻¹ := by
    rw [eq_comm, MvPowerSeries.eq_inv_iff_mul_eq_one (by rwa [← hc]), hfg]
    calc C c⁻¹ * (1 - g)⁻¹ * (C c * (1 - g))
        = C (c⁻¹ * c) * ((1 - g)⁻¹ * (1 - g)) := by rw [map_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ h0, map_one, one_mul, MvPowerSeries.inv_mul_cancel _ h1]
  rw [hinv]
  refine (isConvergent_C _).mul ?_
  obtain ⟨s, hs, hgs⟩ := (isConvergent_one.add ((isConvergent_C c⁻¹).mul hf).neg :
    IsConvergent (1 + -(C c⁻¹ * f)))
  rw [← sub_eq_add_neg, ← hgdef] at hgs
  set N := (weightedNorm s g).toNNReal
  have hN : weightedNorm s g = N := (ENNReal.coe_toNNReal hgs.ne).symm
  set t : ℝ≥0 := (N + 1)⁻¹
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left zero_le)
  have htN : t * N < 1 := by
    rw [mul_comm, ← div_eq_mul_inv, div_lt_one (add_pos_of_nonneg_of_pos zero_le one_pos)]
    exact lt_add_one N
  have hlt : weightedNorm (t • s) g < 1 := by
    refine (weightedNorm_smul_le s ht1 hg0).trans_lt ?_
    rw [hN, ← ENNReal.coe_mul]
    exact ENNReal.coe_lt_one_iff.mpr htN
  refine ⟨t • s, fun i => mul_pos (inv_pos.mpr (add_pos_of_nonneg_of_pos zero_le one_pos))
    (hs i), ?_⟩
  refine (weightedNorm_inv_one_sub_le (t • s) hg0).trans_lt ?_
  rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top]
  exact tsub_pos_of_lt hlt

theorem isConvergent_coe (p : MvPolynomial σ 𝕜) : IsConvergent (p : MvPowerSeries σ 𝕜) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.coe_C]; exact isConvergent_C a
  | add p q hp hq => rw [MvPolynomial.coe_add]; exact hp.add hq
  | mul_X p i hp => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X]; exact hp.mul (isConvergent_X i)

variable (σ 𝕜)

/-- The subalgebra of the convergent power series. -/
def convergentSubalgebra : Subalgebra 𝕜 (MvPowerSeries σ 𝕜) where
  carrier := {f | IsConvergent f}
  mul_mem' := IsConvergent.mul
  add_mem' := IsConvergent.add
  algebraMap_mem' a := by
    change IsConvergent (algebraMap 𝕜 (MvPowerSeries σ 𝕜) a)
    rw [algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    exact isConvergent_C a

end Convergent

end MvPowerSeries

open MvPowerSeries

variable (σ 𝕜 : Type*) [Fintype σ] [NormedField 𝕜]

/-- The ring of convergent power series in the variables `σ` over `𝕜`. For `σ = Fin n` and `𝕜 = ℂ`, this is the ring `ℂ{z₁, …, zₙ}`, the local ring of `ℂⁿ` at the origin. -/
abbrev ConvergentPowerSeries : Type _ :=
  convergentSubalgebra σ 𝕜

namespace ConvergentPowerSeries

variable {σ 𝕜}

theorem isConvergent (f : ConvergentPowerSeries σ 𝕜) : IsConvergent (f : MvPowerSeries σ 𝕜) :=
  f.2

/-- The variable `X i` as a convergent power series. -/
def X (i : σ) : ConvergentPowerSeries σ 𝕜 :=
  ⟨MvPowerSeries.X i, isConvergent_X i⟩

@[simp]
theorem coe_X (i : σ) : ((X i : ConvergentPowerSeries σ 𝕜) : MvPowerSeries σ 𝕜) = MvPowerSeries.X i :=
  rfl

/-- A polynomial as a convergent power series. -/
def ofPolynomial (p : MvPolynomial σ 𝕜) : ConvergentPowerSeries σ 𝕜 :=
  ⟨p, isConvergent_coe p⟩

/-- A convergent power series is a unit exactly when its constant coefficient is not zero. -/
theorem isUnit_iff (f : ConvergentPowerSeries σ 𝕜) :
    IsUnit f ↔ constantCoeff (f : MvPowerSeries σ 𝕜) ≠ 0 := by
  constructor
  · intro hf
    have := (MvPowerSeries.isUnit_iff_constantCoeff).mp (hf.map (convergentSubalgebra σ 𝕜).val)
    exact this.ne_zero
  · intro hf
    refine IsUnit.of_mul_eq_one (a := f) ⟨(f : MvPowerSeries σ 𝕜)⁻¹, f.isConvergent.inv⟩ ?_
    exact Subtype.ext (MvPowerSeries.mul_inv_cancel _ hf)

instance instIsLocalRing : IsLocalRing (ConvergentPowerSeries σ 𝕜) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f => by
    rw [isUnit_iff, isUnit_iff]
    by_cases h : constantCoeff (f : MvPowerSeries σ 𝕜) = 0
    · right
      simp [h]
    · exact Or.inl h

/-- The maximal ideal of the ring of convergent power series is the ideal of the series without constant term. -/
theorem mem_maximalIdeal_iff (f : ConvergentPowerSeries σ 𝕜) :
    f ∈ IsLocalRing.maximalIdeal (ConvergentPowerSeries σ 𝕜) ↔
      constantCoeff (f : MvPowerSeries σ 𝕜) = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff, not_not]

end ConvergentPowerSeries
