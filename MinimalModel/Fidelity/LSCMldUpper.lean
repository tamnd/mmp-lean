/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.TrivialityAttacksMld

/-!
# Fidelity check F3 for S50: the upper semicontinuity of the mld is false

Check F3 of spec 06.3, the mutation check, for the statement S50 (`MinimalModel.LSCMld`). S50 asks that the closed points with `mld > t` are the closed points of an open set: the mld is lower semicontinuous. The mutation `MinimalModel.LSCMldUpper` asks instead that the closed points with `mld < t` are the closed points of an open set: the mld would be upper semicontinuous. This file shows that the mutation is false in dimension one (`not_lscMldUpper`).

* On `(𝔸¹, ½ [0])`, the mld is `½` at the closed point `0` and `1` at each other closed point `r` (`affineLinePair_mld_pointAt`).
* So for `t = ¾`, an open set `U` as in the mutation contains the closed point `0` and no other closed point.
* An open set of `𝔸¹` that contains `0` contains a basic open set `D(f)` with `f(0) ≠ 0`. It contains each closed point `r` with `f(r) ≠ 0`, and all but finitely many `r` are such points. As `k` is infinite, `U` contains a closed point `r ≠ 0` (`exists_pointAt_mem_of_isOpen`).
-/

universe u

open AlgebraicGeometry Polynomial

noncomputable section

namespace MinimalModel

variable (k : Type u) [Field k]

/-- F3 for S50: the mutation of S50 (`LSCMld`) with the upper semicontinuity in place of the lower semicontinuity. For each lc pair of dimension `n` and each real `t`, the closed points `x` with `mld(x) < t` would be the closed points of an open set. It is false for `n = 1` (`not_lscMldUpper`). -/
def LSCMldUpper [IsAlgClosed k] [CharZero k] (n : ℕ) : Prop :=
  ∀ (X : NormalVariety k) (P : Pair X), X.dim = n → IsLc P → ∀ t : ℝ,
    ∃ U : Set X.toScheme, IsOpen U ∧ ∀ x : X.toScheme, IsClosed ({x} : Set X.toScheme) →
      (x ∈ U ↔ mld P x < (t : WithBot ℝ))

variable {k}

/-- The prime divisors `[r]` and `[0]` of the affine line are distinct for `r ≠ 0`. -/
theorem pointDivisor_ne_zeroDivisor {r : k} (hr : r ≠ 0) : pointDivisor r ≠ zeroDivisor k :=
  fun h => by
    have h1 : (X - C r : k[X]) ∈ (toPrime (pointDivisor r).1).asIdeal := Ideal.subset_span rfl
    rw [h] at h1
    change (X - C r : k[X]) ∈ Ideal.span {X} at h1
    rw [Ideal.mem_span_singleton, X_dvd_iff] at h1
    simp [hr] at h1

variable (k) in
/-- The mld of `(𝔸¹, c [0])` at the closed point `r ≠ 0` is `1`. -/
theorem affineLinePair_mld_pointAt {c : ℝ} (hc : 0 ≤ c) {r : k} (hr : r ≠ 0) :
    mld (affineLinePair k c hc) (pointAt r) = ((1 : ℝ) : WithBot ℝ) := by
  have hne := (pointDivisor_ne_zeroDivisor hr).symm
  rw [show pointAt r = (pointDivisor r).1 from rfl,
    mld_eq_of_dim_eq_one (affineLine_dim k) _ _ (by simp [affineLinePair, hne])]
  simp [affineLinePair, hne]

/-- Over an infinite field, an open set of the affine line that contains the closed point `0` contains a closed point `r ≠ 0`. The open set contains a basic open set `D(f)` with `f(0) ≠ 0`, and `D(f)` contains each `r` that is not a root of `f`. -/
theorem exists_pointAt_mem_of_isOpen [Infinite k] {U : Set (affineLine k).toScheme}
    (hU : IsOpen U) (h0 : zeroPoint k ∈ U) : ∃ r : k, r ≠ 0 ∧ pointAt r ∈ U := by
  obtain ⟨_, ⟨f, rfl⟩, h0f, hfU⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := k[X])).exists_subset_of_mem_open
      (a := (zeroPoint k : PrimeSpectrum k[X])) h0 hU
  have hf : f ≠ 0 := by
    rintro rfl
    exact (PrimeSpectrum.mem_basicOpen _ _).mp h0f (Ideal.zero_mem _)
  classical
  obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset (insert 0 f.roots.toFinset)
  rw [Finset.mem_insert, not_or, Multiset.mem_toFinset, mem_roots hf] at hr
  have hrf : f ∉ (toPrime (pointAt r)).asIdeal := by
    rw [toPrime_pointAt, Ideal.mem_span_singleton, dvd_iff_isRoot]
    exact hr.2
  exact ⟨r, hr.1, hfU ((PrimeSpectrum.mem_basicOpen _ _).mpr hrf)⟩

variable (k) in
/-- F3 for S50: the mutation `LSCMldUpper` of S50 is false in dimension one. On the lc pair `(𝔸¹, ½ [0])` with `t = ¾`, an open set as in the mutation contains the closed point `0`, where the mld is `½`. So it contains a closed point `r ≠ 0`, where the mld is `1`, which is a contradiction. -/
theorem not_lscMldUpper [IsAlgClosed k] [CharZero k] : ¬ LSCMldUpper k 1 := by
  intro h
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨hdim, hlc⟩ := affineLinePair_half_hypotheses k
  obtain ⟨U, hU, hiff⟩ := h _ _ hdim hlc (3 / 4)
  have h0 : zeroPoint k ∈ U := by
    refine (hiff _ isClosed_zeroPoint).mpr ?_
    rw [affineLinePair_mld_zero k _ (by norm_num), WithBot.coe_lt_coe]
    norm_num
  obtain ⟨r, hr, hrU⟩ := exists_pointAt_mem_of_isOpen hU h0
  have h1 := (hiff _ (isClosed_pointAt r)).mp hrU
  rw [affineLinePair_mld_pointAt k _ hr, WithBot.coe_lt_coe] at h1
  norm_num at h1

end MinimalModel
