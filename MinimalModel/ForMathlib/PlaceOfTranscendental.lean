/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.FinitePoles
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# A place at a zero of a transcendental element

Let `k` be an algebraically closed field of characteristic zero, and let `K` be a field over `k` of transcendence degree at most one that is essentially of finite type over `k`. Let `t` in `K` be transcendental over `k`. Then there is a normalized discrete valuation `w` of `K` that is trivial on `k`, with `w t < 1`, such that each element `x` with `w x ≤ 1` is congruent to a constant: `w (x - c) < 1` for some `c` in `k` (`Valuation.exists_lt_one_of_transcendental`). So `t` has a zero, and the residue field of `w` is `k`.

The proof takes the integral closure `B` of `k[t]` in `K`, which is a Dedekind domain, and a maximal ideal `M` of `B` over the ideal `(t)`. The valuation is the `M`-adic valuation. The field `B / M` is integral over `k[t] / (t) = k`, and `k` is algebraically closed, so `B / M = k`.

The two steps hold in a general tower `k[X] → B → K`, with `B` a Dedekind domain with fraction field `K` that is integral over `k[X]`, and with `X` in the prime `v` of `B`. Each element of `B` is a constant modulo `v` (`IsDedekindDomain.HeightOneSpectrum.exists_sub_algebraMap_C_mem`), and so each element of `K` with `v`-adic valuation at most one is congruent to a constant (`IsDedekindDomain.HeightOneSpectrum.exists_valuation_sub_lt_one`).

These are general facts that are not in Mathlib. They can go upstream.
-/

open WithZero IsDedekindDomain Polynomial

section Tower

variable {k K B : Type*} [Field k] [Field K] [Algebra k K] [Algebra k[X] K]
  [IsScalarTower k k[X] K] [CommRing B] [Algebra B K] [Algebra k[X] B] [IsScalarTower k[X] B K]

/-- In a tower `k → k[X] → K`, a constant polynomial maps to the image of its constant. -/
theorem Polynomial.algebraMap_C_of_isScalarTower (c : k) :
    algebraMap k[X] K (C c) = algebraMap k K c := by
  rw [IsScalarTower.algebraMap_apply k k[X] K, Polynomial.algebraMap_eq]

/-- Let `B` be integral over `k[X]`. A valuation that is trivial on `k` and at most one at `X` is at most one on `B`. -/
theorem Valuation.le_one_of_le_one_X [Algebra.IsIntegral k[X] B] (w : Valuation K ℤᵐ⁰)
    (hw : ∀ a : k, a ≠ 0 → w (algebraMap k K a) = 1) (hX : w (algebraMap k[X] K X) ≤ 1) (b : B) :
    w (algebraMap B K b) ≤ 1 := by
  have hpoly : ∀ p : k[X], w (algebraMap k[X] K p) ≤ 1 := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact w.map_add_le hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, algebraMap_C_of_isScalarTower, map_mul,
        map_pow]
      by_cases ha : a = 0
      · rw [ha, map_zero, map_zero, zero_mul]
        exact zero_le
      · rw [hw a ha, one_mul]
        exact pow_le_one' hX n
  exact w.le_one_of_isIntegral hpoly
    ((Algebra.IsIntegral.isIntegral (R := k[X]) b).algebraMap (B := K))

namespace IsDedekindDomain.HeightOneSpectrum

variable [IsDedekindDomain B] [IsFractionRing B K]

/-- The `v`-adic valuation is trivial on `k`. -/
theorem valuation_algebraMap_eq_one (v : HeightOneSpectrum B) {a : k} (ha : a ≠ 0) :
    v.valuation K (algebraMap k K a) = 1 := by
  rw [← algebraMap_C_of_isScalarTower, IsScalarTower.algebraMap_apply k[X] B K]
  refine (v.valuation_eq_one_iff_notMem (K := K)).mpr fun hm => v.isPrime.ne_top ?_
  exact Ideal.eq_top_of_isUnit_mem _ hm ((isUnit_C.mpr ha.isUnit).map (algebraMap k[X] B))

/-- Let `k` be algebraically closed, let `B` be integral over `k[X]`, and let `X` lie in the prime `v` of `B`. Then each element of `B` is a constant modulo `v`. The field `B / v` is integral over `k[X] / (X) = k`. -/
theorem exists_sub_algebraMap_C_mem [IsAlgClosed k] [Algebra.IsIntegral k[X] B]
    (v : HeightOneSpectrum B) (hX : algebraMap k[X] B X ∈ v.asIdeal) (b : B) :
    ∃ c : k, b - algebraMap k[X] B (C c) ∈ v.asIdeal := by
  let M := v.asIdeal
  have : M.IsMaximal := v.isMaximal
  have hmax : (Ideal.span {X} : Ideal k[X]).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  have hXu : X ∈ M.under k[X] := hX
  have hMX : M.under k[X] = Ideal.span {X} :=
    (hmax.eq_of_le (Ideal.IsPrime.under k[X] M).ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr hXu)).symm
  let φ : k →+* B ⧸ M := (Ideal.Quotient.mk M).comp ((algebraMap k[X] B).comp C)
  have hφ : ∀ p : k[X], Ideal.Quotient.mk M (algebraMap k[X] B p) = φ (p.eval 0) := fun p => by
    change _ = Ideal.Quotient.mk M (algebraMap k[X] B (C (p.eval 0)))
    rw [Ideal.Quotient.eq, ← _root_.map_sub, ← coeff_zero_eq_eval_zero]
    have h : p - C (p.coeff 0) ∈ M.under k[X] := by
      rw [hMX]
      exact Ideal.mem_span_singleton.mpr X_dvd_sub_C
    exact h
  have hint : φ.IsIntegral := fun z => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, hpm, hp⟩ := Algebra.IsIntegral.isIntegral (R := k[X]) b
    refine ⟨p.map (evalRingHom 0), hpm.map _, ?_⟩
    have he : φ.comp (evalRingHom 0) = (Ideal.Quotient.mk M).comp (algebraMap k[X] B) :=
      RingHom.ext fun p => (hφ p).symm
    rw [eval₂_map, he, ← hom_eval₂, hp, map_zero]
  obtain ⟨c, hc⟩ := (IsAlgClosed.ringHom_bijective_of_isIntegral φ hint).2
    (Ideal.Quotient.mk M b)
  exact ⟨c, (Ideal.Quotient.eq (x := b) (y := algebraMap k[X] B (C c))).mp hc.symm⟩

/-- Let `k` be algebraically closed, let `B` be integral over `k[X]`, and let `X` lie in the prime `v` of `B`. Then each `x` with `v`-adic valuation at most one has `v (x - c) < 1` for some `c` in `k`. -/
theorem exists_valuation_sub_lt_one [IsAlgClosed k] [Algebra.IsIntegral k[X] B]
    (v : HeightOneSpectrum B) (hX : algebraMap k[X] B X ∈ v.asIdeal) {x : K}
    (hx : v.valuation K x ≤ 1) : ∃ c : k, v.valuation K (x - algebraMap k K c) < 1 := by
  have hK : ∀ c : k, algebraMap k K c = algebraMap B K (algebraMap k[X] B (C c)) := fun c => by
    rw [← IsScalarTower.algebraMap_apply, algebraMap_C_of_isScalarTower]
  have hle : ∀ a : k, v.valuation K (algebraMap k K a) ≤ 1 := fun a => by
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
      exact zero_le
    · exact (v.valuation_algebraMap_eq_one ha).le
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (K := K) x hx
  obtain ⟨c₁, hc₁⟩ := v.exists_sub_algebraMap_C_mem hX n
  obtain ⟨c₂, hc₂⟩ := v.exists_sub_algebraMap_C_mem hX d
  have hc₂0 : c₂ ≠ 0 := fun h => d.2 (by rwa [h, map_zero, map_zero, sub_zero] at hc₂)
  have ha₂ : algebraMap k K c₂ ≠ 0 := (_root_.map_ne_zero _).mpr hc₂0
  have hinv : algebraMap k K c₂ * (algebraMap k K c₂)⁻¹ = 1 := mul_inv_cancel₀ ha₂
  refine ⟨c₁ / c₂, ?_⟩
  have hd : v.valuation K (algebraMap B K d) = 1 :=
    (v.valuation_eq_one_iff_notMem (K := K)).mpr d.2
  have hkey : (x - algebraMap k K (c₁ / c₂)) * algebraMap B K d =
      algebraMap B K (n - algebraMap k[X] B (C c₁)) -
        algebraMap k K (c₁ / c₂) * algebraMap B K (d - algebraMap k[X] B (C c₂)) := by
    rw [_root_.map_sub, _root_.map_sub, ← hK, ← hK, map_div₀, div_eq_mul_inv]
    linear_combination hnd - algebraMap k K c₁ * hinv
  have h1 := (v.valuation_lt_one_iff_mem (K := K) _).mpr hc₁
  have h2 := (v.valuation_lt_one_iff_mem (K := K) _).mpr hc₂
  have h3 := congrArg (v.valuation K) hkey
  rw [map_mul, hd, mul_one] at h3
  rw [h3]
  refine ((v.valuation K).map_sub _ _).trans_lt (max_lt h1 ?_)
  rw [map_mul]
  exact (mul_le_of_le_one_left' (hle _)).trans_lt h2

end IsDedekindDomain.HeightOneSpectrum

end Tower

namespace Valuation

/-- Let `k` be algebraically closed of characteristic zero, and let `K` be a field over `k` of transcendence degree at most one that is essentially of finite type over `k`. Let `t` be transcendental over `k`. There is a normalized discrete valuation `w` of `K` that is trivial on `k`, with `w t < 1`, such that each `x` with `w x ≤ 1` has `w (x - c) < 1` for some `c` in `k`. -/
theorem exists_lt_one_of_transcendental {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field K] [Algebra k K] [Algebra.EssFiniteType k K] (htr : Algebra.trdeg k K ≤ 1) {t : K}
    (ht : Transcendental k t) :
    ∃ w : Valuation K ℤᵐ⁰, (∀ a : k, a ≠ 0 → w (algebraMap k K a) = 1) ∧
      (∃ π, w π = exp (-1)) ∧ w t < 1 ∧
        ∀ x, w x ≤ 1 → ∃ c : k, w (x - algebraMap k K c) < 1 := by
  let : Algebra k[X] K := (aeval t).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap k[X] K) := transcendental_iff_injective.mp ht
  have : FaithfulSMul k[X] K := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : IsScalarTower k k[X] K := IsScalarTower.of_algebraMap_eq fun c => (aeval_C t c).symm
  have hb : IsTranscendenceBasis k (fun _ : Unit => t) :=
    (algebraicIndependent_unique_type_iff.mpr ht).isTranscendenceBasis_of_lift_trdeg_le_of_finite
      (by simpa using htr)
  have : Algebra.IsAlgebraic (Algebra.adjoin k {t}) K := by
    have h := hb.isAlgebraic
    rwa [Set.range_const] at h
  have hmem : ∀ p : k[X], aeval t p ∈ Algebra.adjoin k {t} := fun p => by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨p, rfl⟩
  let f : k[X] →+* Algebra.adjoin k {t} := ((aeval t).codRestrict _ hmem).toRingHom
  have : Algebra.IsAlgebraic k[X] K := by
    refine Algebra.IsAlgebraic.of_ringHom_of_comp_eq f (RingHom.id K) ?_ Function.injective_id
      (RingHom.ext fun p => rfl)
    rintro ⟨s, hs⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hs
    obtain ⟨p, rfl⟩ := hs
    exact ⟨p, rfl⟩
  let F := FractionRing k[X]
  let : Algebra F K := FractionRing.liftAlgebra k[X] K
  have : Algebra.IsAlgebraic F K :=
    Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective k[X] F)
  have : Algebra.EssFiniteType k[X] K := Algebra.EssFiniteType.of_comp k k[X] K
  have : Algebra.EssFiniteType F K := Algebra.EssFiniteType.of_comp k[X] F K
  have : FiniteDimensional F K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let B := integralClosure k[X] K
  have : IsFractionRing B K :=
    integralClosure.isFractionRing_of_algebraic fun x hx => hinj (by rw [hx, map_zero])
  have hBinj : Function.Injective (algebraMap k[X] B) := fun p q h => hinj (by
    rw [IsScalarTower.algebraMap_apply k[X] B K, h, ← IsScalarTower.algebraMap_apply])
  -- a maximal ideal `M` of `B` over `(t)`
  have hmax : (Ideal.span {X} : Ideal k[X]).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  obtain ⟨M, hM, hMX⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B)
    (Ideal.span {X} : Ideal k[X]) fun p hp => by
      rw [RingHom.mem_ker, ← map_zero (algebraMap k[X] B)] at hp
      rw [hBinj hp]
      exact zero_mem _
  have : M.IsMaximal := hM
  have hXM : algebraMap k[X] B X ∈ M := by
    have h : X ∈ M.under k[X] := hMX ▸ Ideal.mem_span_singleton_self X
    exact h
  have hXB0 : algebraMap k[X] B X ≠ 0 := fun h => X_ne_zero (hBinj (by rw [h, map_zero]))
  let v : HeightOneSpectrum B := ⟨M, hM.isPrime, fun h => hXB0 (by
    rw [← Ideal.mem_bot, ← h]
    exact hXM)⟩
  refine ⟨v.valuation K, fun a ha => v.valuation_algebraMap_eq_one ha,
    v.valuation_exists_uniformizer (K := K), ?_, fun x hx => v.exists_valuation_sub_lt_one hXM hx⟩
  have ht' : t = algebraMap B K (algebraMap k[X] B X) := by
    rw [← IsScalarTower.algebraMap_apply]
    exact (aeval_X t).symm
  rw [ht']
  exact (v.valuation_lt_one_iff_mem (K := K) _).mpr hXM

end Valuation
