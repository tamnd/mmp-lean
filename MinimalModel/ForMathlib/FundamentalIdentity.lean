/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.PlaceOfTranscendental
import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# Residue fields and the fundamental identity for a function field of one variable

Let `k` be an algebraically closed field of characteristic zero, and let `K` be a field over `k` of transcendence degree at most one that is essentially of finite type over `k`. A place of `K` is a normalized discrete valuation of `K` that is trivial on `k`. This file proves two facts about the places of `K`.

* Residue fields. Each place `w` has residue field `k`: each `x` with `w x ≤ 1` has `w (x - c) < 1` for some `c` in `k` (`Valuation.exists_sub_algebraMap_lt_one_of_trdeg_le_one`).
* The fundamental identity. Let `s` in `K` be transcendental over `k`. The poles of `s`, counted with their orders, add up to the degree `[K : k(s)]` (`Valuation.finsum_pole_eq_finrank`). Over `k(t)` with `t = 1 / s`, this is the identity `∑ e_i f_i = [K : k(t)]` for the primes over `(t)` in the integral closure of `k[t]`, and each inertia degree `f_i` is one because the residue field is `k`.

The proof works in a general tower `k[X] → B → K`, where `B` is a Dedekind domain with fraction field `K` that is finite over `k[X]`. A place with `w X < 1` is at most one on `B`, and so it is the valuation of the prime `{b | w b < 1}` of `B` (`IsDedekindDomain.HeightOneSpectrum.eq_valuation`). This prime lies over `(X)`. The order of `X` at the prime is its ramification index (`finsum_eq_finrank`).

These are general facts that are not in Mathlib. They can go upstream.
-/

open WithZero IsDedekindDomain Polynomial

section Tower

variable {k K B : Type*} [Field k] [Field K] [Algebra k K] [Algebra k[X] K]
  [IsScalarTower k k[X] K] [CommRing B] [IsDedekindDomain B] [Algebra B K] [IsFractionRing B K]
  [Algebra k[X] B] [IsScalarTower k[X] B K]

/-- Let `B` be a Dedekind domain with fraction field `K`. A normalized discrete valuation of `K` that is at most one on `B` is the valuation of its centre `{b | w b < 1}` in `B`, when the centre is a height-one prime `v`. -/
theorem IsDedekindDomain.HeightOneSpectrum.eq_valuation {w : Valuation K ℤᵐ⁰}
    (hw : ∀ c : B, w (algebraMap B K c) ≤ 1) (hπ : ∃ π, w π = exp (-1))
    (v : HeightOneSpectrum B) (hv : Valuation.ltOneIdeal w hw = v.asIdeal) :
    w = v.valuation K := by
  have hv' : ∀ c : B, v.valuation K (algebraMap B K c) ≤ 1 := fun c => v.valuation_le_one (K := K) c
  refine IsDedekindDomain.valuation_eq_of_ltOneIdeal_eq hw hv' hπ
    (v.valuation_exists_uniformizer (K := K)) (by rw [hv]; exact v.ne_bot) ?_
  rw [hv]
  exact Ideal.ext fun b => (v.valuation_lt_one_iff_mem (K := K) b).symm

/-- Let `k` be algebraically closed, and let `B` be integral over `k[X]`. A normalized discrete valuation `w` of `K` that is trivial on `k` with `w X < 1` has residue field `k`: each `x` with `w x ≤ 1` has `w (x - c) < 1` for some `c` in `k`. -/
theorem Valuation.exists_sub_lt_one_of_lt_one_X [IsAlgClosed k] [Algebra.IsIntegral k[X] B]
    [FaithfulSMul k[X] K] (w : Valuation K ℤᵐ⁰)
    (hw : ∀ a : k, a ≠ 0 → w (algebraMap k K a) = 1) (hπ : ∃ π, w π = exp (-1))
    (hX : w (algebraMap k[X] K X) < 1) {x : K} (hx : w x ≤ 1) :
    ∃ c : k, w (x - algebraMap k K c) < 1 := by
  have hle : ∀ b : B, w (algebraMap B K b) ≤ 1 := fun b => w.le_one_of_le_one_X hw hX.le b
  have hXB : algebraMap k[X] B X ∈ Valuation.ltOneIdeal w hle := by
    change w (algebraMap B K (algebraMap k[X] B X)) < 1
    rwa [← IsScalarTower.algebraMap_apply]
  have hXB0 : algebraMap k[X] B X ≠ 0 := fun h => X_ne_zero <|
    FaithfulSMul.algebraMap_injective k[X] K (by
      rw [IsScalarTower.algebraMap_apply k[X] B K, h, map_zero, map_zero])
  let v : HeightOneSpectrum B := ⟨Valuation.ltOneIdeal w hle, Valuation.ltOneIdeal_isPrime w hle,
    fun h => hXB0 (by
      rw [← Ideal.mem_bot, ← h]
      exact hXB)⟩
  rw [HeightOneSpectrum.eq_valuation hle hπ v rfl] at hx ⊢
  exact v.exists_valuation_sub_lt_one hXB hx

/-- The fundamental identity at `X`. Let `k` be algebraically closed, let `B` be a Dedekind domain with fraction field `K` that is finite over `k[X]`, and let `F` be the fraction field of `k[X]`. The zeros of `X` at the places of `K`, counted with their orders, add up to `[K : F]`. -/
theorem finsum_eq_finrank [IsAlgClosed k] [FaithfulSMul k[X] K] [Module.Finite k[X] B]
    (F : Type*) [Field F] [Algebra k[X] F] [IsFractionRing k[X] F] [Algebra F K]
    [IsScalarTower k[X] F K] :
    ∑ᶠ w : {w : Valuation K ℤᵐ⁰ // (∀ a : k, a ≠ 0 → w (algebraMap k K a) = 1) ∧
        ∃ π, w π = exp (-1)},
      (if w.1 (algebraMap k[X] K X) < 1 then -log (w.1 (algebraMap k[X] K X)) else 0) =
      (Module.finrank F K : ℤ) := by
  classical
  set p : Ideal k[X] := Ideal.span {X} with hp
  have hpmax : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  have hinj : Function.Injective (algebraMap k[X] B) := fun a b h =>
    FaithfulSMul.algebraMap_injective k[X] K (by
      rw [IsScalarTower.algebraMap_apply k[X] B K, h, ← IsScalarTower.algebraMap_apply])
  have : FaithfulSMul k[X] B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have hXB0 : algebraMap k[X] B X ≠ 0 := fun h => X_ne_zero (hinj (by rw [h, map_zero]))
  have hpmap : p.map (algebraMap k[X] B) = Ideal.span {algebraMap k[X] B X} := by
    rw [hp, Ideal.map_span, Set.image_singleton]
  have hpne : p.map (algebraMap k[X] B) ≠ ⊥ := by
    rw [hpmap, ne_eq, Ideal.span_singleton_eq_bot]
    exact hXB0
  have hXq : ∀ q : p.primesOver B, algebraMap k[X] B X ∈ q.1 := fun q => by
    have h : X ∈ q.1.under k[X] := by
      rw [← Ideal.over_def q.1 p]
      exact Ideal.mem_span_singleton_self X
    exact h
  let vq : p.primesOver B → HeightOneSpectrum B := fun q => ⟨q.1, inferInstance, fun h => hXB0 (by
    rw [← Ideal.mem_bot, ← h]
    exact hXq q)⟩
  let g : p.primesOver B → {w : Valuation K ℤᵐ⁰ // (∀ a : k, a ≠ 0 → w (algebraMap k K a) = 1) ∧
      ∃ π, w π = exp (-1)} := fun q =>
    ⟨(vq q).valuation K, fun a ha => (vq q).valuation_algebraMap_eq_one ha,
      (vq q).valuation_exists_uniformizer (K := K)⟩
  -- the order of `X` at the prime `q` is the ramification index of `q`
  have hval : ∀ q, (g q).1 (algebraMap k[X] K X) = exp (-(q.1.ramificationIdx k[X] : ℤ)) := by
    intro q
    have hram : q.1.ramificationIdx k[X] = multiplicity q.1 (Ideal.span {algebraMap k[X] B X}) :=
      (Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p q.1 hpne).trans (congrArg _ hpmap)
    change (vq q).valuation K (algebraMap k[X] K X) = _
    rw [IsScalarTower.algebraMap_apply k[X] B K, (vq q).valuation_of_algebraMap,
      (vq q).intValuation_eq_exp_neg_multiplicity hXB0, hram]
  have hlt : ∀ q, (g q).1 (algebraMap k[X] K X) < 1 := fun q => by
    change (vq q).valuation K (algebraMap k[X] K X) < 1
    rw [IsScalarTower.algebraMap_apply k[X] B K]
    exact ((vq q).valuation_lt_one_iff_mem (K := K) _).mpr (hXq q)
  have hfg : ∀ q, (if (g q).1 (algebraMap k[X] K X) < 1 then -log ((g q).1 (algebraMap k[X] K X))
      else 0) = (q.1.ramificationIdx k[X] : ℤ) := fun q => by
    rw [if_pos (hlt q), hval q, log_exp, neg_neg]
  -- each inertia degree is one, because the residue field is `k`
  have hinertia : ∀ q : p.primesOver B, q.1.inertiaDeg k[X] = 1 := by
    intro q
    rw [Ideal.inertiaDeg_eq_of_isMaximal p q.1]
    letI : Field (k[X] ⧸ p) := Ideal.Quotient.field p
    letI : Field (B ⧸ q.1) := Ideal.Quotient.field q.1
    refine (finrank_eq_one_iff_of_nonzero' (1 : B ⧸ q.1) one_ne_zero).mpr fun z => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨c, hc⟩ := (vq q).exists_sub_algebraMap_C_mem (hXq q) b
    refine ⟨Ideal.Quotient.mk p (C c), ?_⟩
    rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_mk_of_liesOver, Ideal.Quotient.eq,
      ← neg_mem_iff, neg_sub]
    exact hc
  have ginj : Function.Injective g := by
    intro q q' h
    have h1 : (vq q).valuation K = (vq q').valuation K := congrArg Subtype.val h
    apply Subtype.ext
    change (vq q).asIdeal = (vq q').asIdeal
    ext b
    rw [← (vq q).valuation_lt_one_iff_mem (K := K), ← (vq q').valuation_lt_one_iff_mem (K := K), h1]
  -- each place with `w X < 1` comes from a prime over `(X)`
  have hsupp : Function.support (fun w : {w : Valuation K ℤᵐ⁰ //
      (∀ a : k, a ≠ 0 → w (algebraMap k K a) = 1) ∧ ∃ π, w π = exp (-1)} =>
      if w.1 (algebraMap k[X] K X) < 1 then -log (w.1 (algebraMap k[X] K X)) else 0) ⊆
      ↑(Finset.univ.image g) := by
    intro w hw
    rw [Function.mem_support] at hw
    have hwX : w.1 (algebraMap k[X] K X) < 1 := by
      by_contra h
      exact hw (if_neg h)
    have hle : ∀ b : B, w.1 (algebraMap B K b) ≤ 1 := fun b =>
      w.1.le_one_of_le_one_X w.2.1 hwX.le b
    let Q := Valuation.ltOneIdeal w.1 hle
    have hXQ : algebraMap k[X] B X ∈ Q := by
      change w.1 (algebraMap B K (algebraMap k[X] B X)) < 1
      rwa [← IsScalarTower.algebraMap_apply]
    have hQ : Q.IsPrime := Valuation.ltOneIdeal_isPrime w.1 hle
    have hXu : X ∈ Q.under k[X] := hXQ
    have hover : Q.LiesOver p := ⟨hpmax.eq_of_le (Ideal.IsPrime.under k[X] Q).ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr hXu)⟩
    let q : p.primesOver B := ⟨Q, hQ, hover⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    refine ⟨q, Subtype.ext ?_⟩
    exact (HeightOneSpectrum.eq_valuation hle w.2.2 (vq q) rfl).symm
  have hfin : Module.finrank k[X] B = Module.finrank F K :=
    (IsFractionRing.finrank_left_eq (S := B) k[X] K).trans
      (IsFractionRing.finrank_right_eq (S := F) k[X] K).symm
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p B
  simp only [hinertia, mul_one] at hsum
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image fun a _ b _ h => ginj h,
    Finset.sum_congr rfl fun q _ => hfg q, ← Nat.cast_sum, hsum, hfin]

end Tower

/-- Let `t` be transcendental over `k`. Then `k(t)` is the fraction field of `k[X]`, through `X ↦ t`. -/
theorem IntermediateField.isFractionRing_adjoin_simple {k K : Type*} [Field k] [Field K]
    [Algebra k K] {t : K} (ht : Transcendental k t) :
    letI : Algebra k[X] (IntermediateField.adjoin k {t}) :=
      (aeval (IntermediateField.AdjoinSimple.gen k t)).toRingHom.toAlgebra
    IsFractionRing k[X] (IntermediateField.adjoin k {t}) := by
  letI : Algebra k[X] (IntermediateField.adjoin k {t}) :=
    (aeval (IntermediateField.AdjoinSimple.gen k t)).toRingHom.toAlgebra
  have hval : ∀ p : k[X], (IntermediateField.adjoin k {t}).val
      (algebraMap k[X] (IntermediateField.adjoin k {t}) p) = aeval t p := fun p =>
    (aeval_algHom_apply (IntermediateField.adjoin k {t}).val
      (IntermediateField.AdjoinSimple.gen k t) p).symm
  have hinj : Function.Injective (algebraMap k[X] (IntermediateField.adjoin k {t})) :=
    fun p q h => transcendental_iff_injective.mp ht (by rw [← hval, ← hval, h])
  have : FaithfulSMul k[X] (IntermediateField.adjoin k {t}) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  refine IsFractionRing.of_field k[X] (IntermediateField.adjoin k {t}) fun z => ?_
  obtain ⟨r, s, hz⟩ := (IntermediateField.mem_adjoin_simple_iff k (z : K)).mp z.2
  refine ⟨r, s, Subtype.ext ?_⟩
  change (z : K) = (IntermediateField.adjoin k {t}).val
    (algebraMap k[X] _ r / algebraMap k[X] _ s)
  rw [map_div₀, hval, hval]
  exact hz

namespace Valuation

variable {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K]
  [Algebra.EssFiniteType k K]

/-- Let `t` be transcendental over `k`. Each place `w` with `w t < 1` has residue field `k`. The zeros of `t`, counted with their orders, add up to `[K : k(t)]`. -/
theorem residue_and_finsum_of_transcendental (htr : Algebra.trdeg k K ≤ 1) {t : K}
    (ht : Transcendental k t) :
    (∀ w : Valuation K ℤᵐ⁰, (∀ a : k, a ≠ 0 → w (algebraMap k K a) = 1) →
      (∃ π, w π = exp (-1)) → w t < 1 → ∀ x, w x ≤ 1 → ∃ c : k, w (x - algebraMap k K c) < 1) ∧
    ∑ᶠ w : {w : Valuation K ℤᵐ⁰ // (∀ a : k, a ≠ 0 → w (algebraMap k K a) = 1) ∧
        ∃ π, w π = exp (-1)},
      (if w.1 t < 1 then -log (w.1 t) else 0) =
      (Module.finrank (IntermediateField.adjoin k {t}) K : ℤ) := by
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
  have : Module.Finite k[X] B := IsIntegralClosure.finite k[X] F K B
  have hXt : algebraMap k[X] K X = t := aeval_X t
  letI : Algebra k[X] (IntermediateField.adjoin k {t}) :=
    (aeval (IntermediateField.AdjoinSimple.gen k t)).toRingHom.toAlgebra
  have : IsFractionRing k[X] (IntermediateField.adjoin k {t}) :=
    IntermediateField.isFractionRing_adjoin_simple ht
  have : IsScalarTower k[X] (IntermediateField.adjoin k {t}) K :=
    IsScalarTower.of_algebraMap_eq fun p =>
      aeval_algHom_apply (IntermediateField.adjoin k {t}).val
        (IntermediateField.AdjoinSimple.gen k t) p
  refine ⟨fun w hw hπ hwt x hx =>
    w.exists_sub_lt_one_of_lt_one_X (B := B) hw hπ (by rwa [hXt]) hx, ?_⟩
  have h := finsum_eq_finrank (k := k) (K := K) (B := B) (IntermediateField.adjoin k {t})
  rw [hXt] at h
  exact h

/-- Let `K` have transcendence degree at most one over `k`. Each place `w` of `K` has residue field `k`: each `x` with `w x ≤ 1` has `w (x - c) < 1` for some `c` in `k`. -/
theorem exists_sub_algebraMap_lt_one_of_trdeg_le_one (htr : Algebra.trdeg k K ≤ 1)
    (w : Valuation K ℤᵐ⁰) (hw : ∀ a : k, a ≠ 0 → w (algebraMap k K a) = 1)
    (hπ : ∃ π, w π = exp (-1)) {x : K} (hx : w x ≤ 1) :
    ∃ c : k, w (x - algebraMap k K c) < 1 := by
  obtain ⟨π, hπ1⟩ := hπ
  have hlt : w π < 1 := by
    rw [hπ1, exp_lt_one_iff]
    norm_num
  have hle : ∀ a : k, w (algebraMap k K a) ≤ 1 := fun a => by
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
      exact zero_le
    · exact (hw a ha).le
  have htπ : Transcendental k π := fun halg => by
    have h := w.le_one_of_isIntegral hle
      (isAlgebraic_iff_isIntegral.mp (IsAlgebraic.inv_iff.mpr halg))
    rw [map_inv₀, hπ1, ← exp_neg, neg_neg, exp_le_one_iff] at h
    norm_num at h
  exact (residue_and_finsum_of_transcendental htr htπ).1 w hw ⟨π, hπ1⟩ hlt x hx

/-- The fundamental identity. Let `K` have transcendence degree at most one over `k`, and let `s` be transcendental over `k`. The poles of `s` at the places of `K`, counted with their orders, add up to `[K : k(s)]`. -/
theorem finsum_pole_eq_finrank (htr : Algebra.trdeg k K ≤ 1) {s : K} (hs : Transcendental k s) :
    ∑ᶠ w : {w : Valuation K ℤᵐ⁰ // (∀ a : k, a ≠ 0 → w (algebraMap k K a) = 1) ∧
        ∃ π, w π = exp (-1)},
      (if 1 < w.1 s then log (w.1 s) else 0) =
      (Module.finrank (IntermediateField.adjoin k {s}) K : ℤ) := by
  have hs0 : s ≠ 0 := fun h => hs (h ▸ isAlgebraic_zero)
  have ht : Transcendental k s⁻¹ := fun h => hs (IsAlgebraic.inv_iff.mp h)
  have hadj : IntermediateField.adjoin k {s⁻¹} = IntermediateField.adjoin k {s} := le_antisymm
    (IntermediateField.adjoin_simple_le_iff.mpr
      (inv_mem (IntermediateField.mem_adjoin_simple_self k s)))
    (IntermediateField.adjoin_simple_le_iff.mpr (by
      simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k s⁻¹)))
  have h := (residue_and_finsum_of_transcendental htr ht).2
  rw [hadj] at h
  rw [← h]
  refine finsum_congr fun w => ?_
  obtain ⟨n, hn⟩ : ∃ n : ℤ, w.1 s = exp n :=
    ⟨log (w.1 s), (exp_log ((Valuation.ne_zero_iff _).mpr hs0)).symm⟩
  rw [map_inv₀, hn, ← exp_neg, log_exp, log_exp, neg_neg]
  simp only [exp_lt_one_iff, one_lt_exp_iff, neg_lt_zero]

end Valuation
