/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Order.WellFoundedSet
import MinimalModel.Fidelity.PositiveNegative
import MinimalModel.Statements.HanLiuHypotheses

/-!
# The reduction of Han and Liu

This file proves S29 `HanLiuReduction` from the named hypotheses HL1 to HL5 of `MinimalModel/Statements/HanLiuHypotheses.lean`. The theorem is `MinimalModel.Reductions.hanLiu`, and its status is `proved-mod` (spec 14.2). The plan is `docs/reductions/S29-han-liu.md`.

The source is J. Han and J. Liu, "On termination of flips and exceptionally non-canonical singularities", Geom. Topol. 29 (2025), arXiv:2209.13122, the proof of Theorem 1.1.

## The klt case

Let `(X_i, B_i)` be a sequence of klt flips of dimension `d`. Each flip gives an isomorphism `σ_i : k(X_{i+1}) ≅ k(X_i)`, and their composites `τ_i : k(X_i) ≅ k(X_0)` identify the valuations of all the models with those of `k(X_0)`. Let `D_i` be the set `D(X_i, B_i)≤1` of HL3, moved to `k(X_0)` by `τ_i`.

* The sets `D_i` are finite and decrease, since log discrepancies do not decrease under a flip (HL3). So they are constant from some `i₀` on.
* For each `E` in `D_{i₀}`, the log discrepancies `a(E, X_i, B_i)` for `i ≥ i₀` form a nondecreasing sequence. Its values are in a set with the DCC. With Lemma 4.3 of the source (HL4) and the ACC for enc pairs, the set of values has the ACC too. So each sequence is constant from some `i₁` on.
* The claim of the source (HL5) lifts the flips from `i₁` on to an infinite sequence of `ℚ`-factorial terminal flips, which contradicts the second hypothesis of S29.

The combinatorial part is `MinimalModel.exists_stable_of_acc`, which has no geometry. The klt case is `MinimalModel.kltTermination_of_hypotheses`.

## The general case

The descent HL1 (Lemma 4.1 of the source) gives both hypotheses of S29 in each dimension `m` with `1 ≤ m ≤ d`. Induction on `m` and the klt case give the termination of klt flips in each dimension up to `m`. Special termination (HL2) then gives the termination of lc flips in dimension `m`. Dimension zero is `MinimalModel.termination_zero`.
-/

universe u v

namespace MinimalModel

open AlgebraicGeometry

/-! ## The combinatorial core -/

section Core

variable {W : Type v}

/-- An antitone sequence of finite sets is constant from some index on. -/
theorem exists_eq_of_antitone_of_finite {D : ℕ → Set W} (hfin : ∀ i, (D i).Finite)
    (hanti : ∀ i, D (i + 1) ⊆ D i) : ∃ i₀, ∀ i, i₀ ≤ i → D i = D i₀ := by
  classical
  have hex : ∃ n, ∃ i, (D i).ncard = n := ⟨_, 0, rfl⟩
  obtain ⟨i₀, hi₀⟩ := Nat.find_spec hex
  refine ⟨i₀, fun i hi => Set.eq_of_subset_of_ncard_le
    (antitone_nat_of_succ_le (f := D) hanti hi) ?_ (hfin i₀)⟩
  rw [hi₀]
  exact Nat.find_min' hex ⟨i, rfl⟩

/-- A monotone sequence of reals whose values lie in a set with the ACC is constant from some index on. -/
theorem exists_eq_of_monotone_of_acc {f : ℕ → ℝ} (hf : Monotone f) {U : Set ℝ}
    (hU : U.WellFoundedOn (· > ·)) (hfU : ∀ n, f n ∈ U) : ∃ n, ∀ m, n ≤ m → f m = f n := by
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    (Set.wellFoundedOn_iff.1 hU).has_min (Set.range f) (Set.range_nonempty f)
  exact ⟨n, fun m hm => le_antisymm (not_lt.1 fun h => hn _ ⟨m, rfl⟩ ⟨h, hfU m, hfU n⟩) (hf hm)⟩

/-- The range of a monotone sequence is partially well ordered. -/
theorem isPWO_range_of_monotone {α : Type*} [Preorder α] {f : ℕ → α} (hf : Monotone f) :
    (Set.range f).IsPWO := by
  rw [← Set.image_univ]
  exact (Set.isPWO_of_wellQuasiOrderedLE _).image_of_monotone hf

/-- A finite union of partially well ordered sets is partially well ordered. -/
theorem isPWO_biUnion_of_finite {α : Type*} [Preorder α] {S : Set W} (hS : S.Finite)
    {g : W → Set α} (hg : ∀ w ∈ S, (g w).IsPWO) : (⋃ w ∈ S, g w).IsPWO := by
  classical
  have key : ∀ T : Finset W, (∀ w ∈ T, (g w).IsPWO) → (⋃ w ∈ T, g w).IsPWO := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert a T _ ih =>
      intro h
      rw [Finset.set_biUnion_insert]
      exact (h a (Finset.mem_insert_self a T)).union
        (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
  simpa using key hS.toFinset fun w hw => hg w (hS.mem_toFinset.1 hw)

/-- The combinatorial core of the klt case of Han and Liu, Theorem 1.1. Let `D i` be finite sets that decrease, and `b i w` reals such that `b i w ≤ b (i + 1) w` for `w ∈ D (i + 1)`. Assume that whenever the sets are constant from `i₀` on and nonempty, the set of the values `b (i₀ + j) w` for `w ∈ D i₀`, if it has the DCC, also has the ACC. Then from some index `i₁` on, both the sets and the values on them are constant. -/
theorem exists_stable_of_acc {D : ℕ → Set W} {b : ℕ → W → ℝ} (hfin : ∀ i, (D i).Finite)
    (hanti : ∀ i, D (i + 1) ⊆ D i) (hmono : ∀ i, ∀ w ∈ D (i + 1), b i w ≤ b (i + 1) w)
    (hacc : ∀ i₀, (∀ i, i₀ ≤ i → D i = D i₀) → (D i₀).Nonempty →
      (⋃ j, b (i₀ + j) '' D i₀).IsWF → (⋃ j, b (i₀ + j) '' D i₀).WellFoundedOn (· > ·)) :
    ∃ i₁, ∀ i, i₁ ≤ i → D i = D i₁ ∧ ∀ w ∈ D i₁, b i w = b i₁ w := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_eq_of_antitone_of_finite hfin hanti
  have htrack : ∀ w ∈ D i₀, Monotone fun j => b (i₀ + j) w := fun w hw =>
    monotone_nat_of_le_succ fun j => hmono (i₀ + j) w (by rw [hi₀ (i₀ + j + 1) (by omega)]; exact hw)
  have hsub : (⋃ j, b (i₀ + j) '' D i₀) ⊆ ⋃ w ∈ D i₀, Set.range fun j => b (i₀ + j) w := by
    intro x hx
    obtain ⟨j, w, hw, rfl⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_biUnion hw ⟨j, rfl⟩
  have hwf : (⋃ j, b (i₀ + j) '' D i₀).IsWF :=
    ((isPWO_biUnion_of_finite (hfin i₀) fun w hw =>
      isPWO_range_of_monotone (htrack w hw)).mono hsub).isWF
  rcases (D i₀).eq_empty_or_nonempty with hempty | hne
  · exact ⟨i₀, fun i hi => ⟨hi₀ i hi, by simp [hempty]⟩⟩
  have hU := hacc i₀ hi₀ hne hwf
  have hconst : ∀ w ∈ D i₀, ∃ n, ∀ m, n ≤ m → b (i₀ + m) w = b (i₀ + n) w := fun w hw =>
    exists_eq_of_monotone_of_acc (htrack w hw) hU fun j => Set.mem_iUnion.2 ⟨j, w, hw, rfl⟩
  choose! n hn using hconst
  obtain ⟨M, hM⟩ := ((hfin i₀).image n).bddAbove
  refine ⟨i₀ + M, fun i hi => ⟨(hi₀ i (by omega)).trans (hi₀ (i₀ + M) (by omega)).symm,
    fun w hw => ?_⟩⟩
  rw [hi₀ (i₀ + M) (by omega)] at hw
  have hnw : n w ≤ M := hM ⟨w, hw, rfl⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = i₀ + j := ⟨i - i₀, by omega⟩
  rw [hn w hw j (by omega), hn w hw M hnw]

end Core

/-! ## Valuations along a sequence of flips -/

section Valuations

variable {k : Type u} [Field k]

/-- Pulling a valuation back along `σ` and then along `σ⁻¹` gives it back. -/
theorem comap_comap_symm {K L : Type*} [Field K] [Field L] [Algebra k K] [Algebra k L]
    (σ : K ≃ₐ[k] L) (v : Valuation L VZ) : (v.comap σ.toRingHom).comap σ.symm.toRingHom = v :=
  Valuation.ext fun x => congrArg v (σ.apply_symm_apply x)

/-- Pulling a valuation back along `σ⁻¹` and then along `σ` gives it back. -/
theorem comap_symm_comap {K L : Type*} [Field K] [Field L] [Algebra k K] [Algebra k L]
    (σ : K ≃ₐ[k] L) (v : Valuation K VZ) : (v.comap σ.symm.toRingHom).comap σ.toRingHom = v :=
  Valuation.ext fun x => congrArg v (σ.symm_apply_apply x)

/-- A divisorial valuation pulled back along an isomorphism of function fields over `k` of varieties of the same dimension is divisorial. -/
theorem IsDivisorial.comap {X Y : NormalVariety k} (σ : FF X ≃ₐ[k] FF Y) (h : X.dim = Y.dim)
    {v : Valuation (FF Y) VZ} (hv : IsDivisorial v) : IsDivisorial (v.comap σ.toRingHom) := by
  obtain ⟨h1, ⟨π, hπ⟩, a, ha, hp⟩ := hv
  refine ⟨fun c hc => ?_, ⟨σ.symm π, ?_⟩, ?_⟩
  · change v (σ (algebraMap k (FF X) c)) = 1
    rw [σ.commutes]
    exact h1 c hc
  · change v (σ (σ.symm π)) = _
    rw [σ.apply_symm_apply]
    exact hπ
  · rw [h]
    refine ⟨fun i => σ.symm (a i), fun i => ?_, fun p hp0 => ?_⟩
    · change v (σ (σ.symm (a i))) ≤ 1
      rw [σ.apply_symm_apply]
      exact ha i
    · have key : σ (MvPolynomial.aeval (fun i => σ.symm (a i)) p) = MvPolynomial.aeval a p := by
        simpa using MvPolynomial.comp_aeval_apply (f := fun i => σ.symm (a i))
          (σ : FF X →ₐ[k] FF Y) p
      change v (σ (MvPolynomial.aeval (fun i => σ.symm (a i)) p)) = 1
      rw [key]
      exact hp p hp0

/-- The coefficients of an `ℝ`-divisor form a finite set. -/
theorem finite_range_divisor {X : NormalVariety k} (D : Divisor ℝ X) : (Set.range D).Finite := by
  classical
  refine ((D.support.finite_toSet.image D).insert 0).subset ?_
  rintro _ ⟨Q, rfl⟩
  by_cases hQ : D Q = 0
  · exact Or.inl hQ
  · exact Or.inr ⟨Q, Finsupp.mem_support_iff.2 hQ, rfl⟩

/-- The composite `τ_i : k(X_i) ≅ k(X_0)` of the isomorphisms of function fields of the first `i` flips of a sequence. -/
noncomputable def flipChainEquiv {model : ℕ → PairModel k}
    (σ : ∀ i, FF (model (i + 1)).X ≃ₐ[k] FF (model i).X) : ∀ i, FF (model i).X ≃ₐ[k] FF (model 0).X
  | 0 => AlgEquiv.refl
  | i + 1 => (σ i).trans (flipChainEquiv σ i)

variable {model : ℕ → PairModel k} (σ : ∀ i, FF (model (i + 1)).X ≃ₐ[k] FF (model i).X)

/-- A valuation of `k(X_0)` seen on `X_{i+1}` is the one seen on `X_i`, pulled back along `σ_i`. -/
theorem comap_flipChainEquiv_succ (w : Valuation (FF (model 0).X) VZ) (i : ℕ) :
    w.comap (flipChainEquiv σ (i + 1)).toRingHom =
      (w.comap (flipChainEquiv σ i).toRingHom).comap (σ i).toRingHom :=
  Valuation.ext fun _ => rfl

/-- A valuation of `k(X_0)` seen on `X_{i+1}` and pulled back along `σ_i⁻¹` is the one seen on `X_i`. -/
theorem comap_flipChainEquiv_succ_symm (w : Valuation (FF (model 0).X) VZ) (i : ℕ) :
    (w.comap (flipChainEquiv σ (i + 1)).toRingHom).comap (σ i).symm.toRingHom =
      w.comap (flipChainEquiv σ i).toRingHom := by
  rw [comap_flipChainEquiv_succ, comap_comap_symm]

/-- The set `D(X_i, B_i)≤1` of Han and Liu, Definition 4.2, as a set of valuations of `k(X_0)`. -/
def flipChainDivisors (i : ℕ) : Set (Valuation (FF (model 0).X) VZ) :=
  (fun w => w.comap (flipChainEquiv σ i).toRingHom) ⁻¹' exceptionalDivisorsLeOne (model i).P

/-- Membership in `flipChainDivisors`, unfolded. -/
theorem mem_flipChainDivisors {i : ℕ} {w : Valuation (FF (model 0).X) VZ} :
    w ∈ flipChainDivisors σ i ↔ IsDivisorial (w.comap (flipChainEquiv σ i).toRingHom) ∧
      IsExceptional (w.comap (flipChainEquiv σ i).toRingHom) ∧
        ∃ a, LogDiscrepancyIs (model i).P (w.comap (flipChainEquiv σ i).toRingHom) a ∧ a ≤ 1 :=
  Iff.rfl

/-- The sets `flipChainDivisors` are finite when the models are klt, by HL3. -/
theorem finite_flipChainDivisors {i : ℕ}
    (hfin : (exceptionalDivisorsLeOne (model i).P).Finite) : (flipChainDivisors σ i).Finite := by
  refine Set.Finite.preimage (f := fun w => w.comap (flipChainEquiv σ i).toRingHom)
    (fun w _ w' _ h => ?_) hfin
  have h' : w.comap (flipChainEquiv σ i).toRingHom = w'.comap (flipChainEquiv σ i).toRingHom := h
  rw [← comap_comap_symm (flipChainEquiv σ i) w, h', comap_comap_symm]

open Classical in
/-- The log discrepancy `a(w, X_i, B_i)` of a valuation `w` of `k(X_0)`, and `0` if it has none. -/
noncomputable def flipChainLogDiscrepancy (i : ℕ) (w : Valuation (FF (model 0).X) VZ) : ℝ :=
  if h : ∃ a, LogDiscrepancyIs (model i).P (w.comap (flipChainEquiv σ i).toRingHom) a then
    h.choose else 0

end Valuations

/-! ## The klt case -/

section Klt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- `flipChainLogDiscrepancy` is the log discrepancy, when log discrepancies are unique. -/
theorem flipChainLogDiscrepancy_eq (h3 : FlipLogDiscrepancies k) {model : ℕ → PairModel k}
    (σ : ∀ i, FF (model (i + 1)).X ≃ₐ[k] FF (model i).X) {i : ℕ}
    {w : Valuation (FF (model 0).X) VZ} {a : ℝ}
    (h : LogDiscrepancyIs (model i).P (w.comap (flipChainEquiv σ i).toRingHom) a) :
    flipChainLogDiscrepancy σ i w = a := by
  have hex : ∃ a, LogDiscrepancyIs (model i).P (w.comap (flipChainEquiv σ i).toRingHom) a :=
    ⟨a, h⟩
  rw [flipChainLogDiscrepancy, dif_pos hex]
  exact h3.1 _ _ _ _ _ hex.choose_spec h

/-- A flip of a klt pair is klt, by HL3: the coefficients of the boundary are those of the source, and the log discrepancies do not decrease. -/
theorem isKlt_of_flip (h3 : FlipLogDiscrepancies k) {A B : PairModel k} (s : MMPStepData A B)
    (hs : IsSmallHom s.f) (hA : IsKlt A.P) : IsKlt B.P := by
  obtain ⟨hdim, σ, -, hv⟩ := h3.2.2 A B s hs
  refine ⟨fun Q => ?_, fun v hdiv b hb => ?_⟩
  · obtain ⟨P, -, hP⟩ := s.strict Q
    rw [hP]
    exact hA.1 P
  · obtain ⟨a, ha, hab⟩ := (hv v hdiv).2 b hb
    exact (hA.2 _ (hdiv.comap σ.symm hdim.symm) a ha).trans_le hab

/-- A klt pair is lc, so termination gives the termination of klt flips. -/
theorem kltTermination_of_termination {m : ℕ} (h : Termination k m) : KltTermination k m :=
  fun A hA hk => h A hA ⟨fun Q => (hk.1 Q).le, fun v hv a ha => (hk.2 v hv a ha).le⟩

/-- The klt case of Han and Liu, Theorem 1.1: with HL3, HL4 and HL5, the two hypotheses of S29 in dimension `d` give the termination of klt flips in dimension `d`. -/
theorem kltTermination_of_hypotheses (h3 : FlipLogDiscrepancies k) (h4 : HanLiuEncSequence k)
    (h5 : TerminalLiftOfFlips k) {d : ℕ} (hacc : EncMldACC k d)
    (hqt : QFactorialTerminalTermination k d) : KltTermination k d := by
  rintro A hA hklt ⟨model, rfl, hflip⟩
  have hflip' : ∀ i, ∃ s : MMPStepData (model i) (model (i + 1)), IsSmallHom s.f := hflip
  choose s hs using hflip'
  choose hdim σ hσ using fun i => h3.2.2 _ _ (s i) (hs i)
  have hdimd : ∀ i, (model i).X.dim = d := by
    intro i
    induction i with
    | zero => exact hA
    | succ i ih => rw [hdim i, ih]
  have hkltI : ∀ i, IsKlt (model i).P := by
    intro i
    induction i with
    | zero => exact hklt
    | succ i ih => exact isKlt_of_flip h3 (s i) (hs i) ih
  have hcoeff : ∀ i Q, (model i).P.Δ Q ∈ Set.range (model 0).P.Δ := by
    intro i
    induction i with
    | zero => exact fun Q => ⟨Q, rfl⟩
    | succ i ih =>
      intro Q
      obtain ⟨P, -, hP⟩ := (s i).strict Q
      rw [hP]
      exact ih P
  have hfin : ∀ i, (flipChainDivisors σ i).Finite := fun i =>
    finite_flipChainDivisors σ (h3.2.1 _ _ (hkltI i))
  -- One step of the sequence: what HL3 gives on `D (i + 1)`.
  have hstep : ∀ i, ∀ w ∈ flipChainDivisors σ (i + 1), w ∈ flipChainDivisors σ i ∧
      flipChainLogDiscrepancy σ i w ≤ flipChainLogDiscrepancy σ (i + 1) w := by
    intro i w hw
    obtain ⟨hdiv, hexc, b', hb', hb'1⟩ := (mem_flipChainDivisors σ).1 hw
    obtain ⟨hex', hmono⟩ := (hσ i).2 _ hdiv
    obtain ⟨a, ha, hab⟩ := hmono b' hb'
    rw [comap_flipChainEquiv_succ_symm] at ha hex'
    have hdiv' := hdiv.comap (σ i).symm (hdim i).symm
    rw [comap_flipChainEquiv_succ_symm] at hdiv'
    refine ⟨(mem_flipChainDivisors σ).2 ⟨hdiv', hex' hexc, a, ha, hab.trans hb'1⟩, ?_⟩
    rw [flipChainLogDiscrepancy_eq h3 σ ha, flipChainLogDiscrepancy_eq h3 σ hb']
    exact hab
  -- The set `Γ_i` of Han and Liu is the set of the values of `b i` on `D i`.
  have hΓ : ∀ i, exceptionalLogDiscrepanciesLeOne (model i).P =
      flipChainLogDiscrepancy σ i '' flipChainDivisors σ i := by
    intro i
    ext a
    constructor
    · rintro ⟨⟨v, hdiv, hexc, hv⟩, -, ha1⟩
      refine ⟨v.comap (flipChainEquiv σ i).symm.toRingHom, ?_, ?_⟩
      · rw [mem_flipChainDivisors, comap_symm_comap]
        exact ⟨hdiv, hexc, a, hv, ha1⟩
      · apply flipChainLogDiscrepancy_eq h3 σ
        rw [comap_symm_comap]
        exact hv
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨hdiv, hexc, a', ha', ha'1⟩ := (mem_flipChainDivisors σ).1 hw
      rw [flipChainLogDiscrepancy_eq h3 σ ha']
      exact ⟨⟨_, hdiv, hexc, ha'⟩, ((hkltI i).2 _ hdiv _ ha').le, ha'1⟩
  -- The ACC, from HL4 and the ACC for enc pairs.
  have hACC : ∀ i₀, (∀ i, i₀ ≤ i → flipChainDivisors σ i = flipChainDivisors σ i₀) →
      (flipChainDivisors σ i₀).Nonempty →
      (⋃ j, flipChainLogDiscrepancy σ (i₀ + j) '' flipChainDivisors σ i₀).IsWF →
      (⋃ j, flipChainLogDiscrepancy σ (i₀ + j) '' flipChainDivisors σ i₀).WellFoundedOn
        (· > ·) := by
    intro i₀ hst hne hwf
    by_contra hnot
    have hU : (⋃ j, exceptionalLogDiscrepanciesLeOne (model (i₀ + j)).P) =
        ⋃ j, flipChainLogDiscrepancy σ (i₀ + j) '' flipChainDivisors σ i₀ :=
      Set.iUnion_congr fun j => by rw [hΓ, hst (i₀ + j) (by omega)]
    have hΓ0 : Set.range (model 0).P.Δ ⊆ Set.Icc 0 1 := by
      rintro _ ⟨Q, rfl⟩
      have h0 := Finsupp.le_def.1 (model 0).P.nonneg Q
      exact ⟨by simpa using h0, ((hkltI 0).1 Q).le⟩
    obtain ⟨Γ', hΓ', hΓ'fin, a, ha, hpairs⟩ := h4 d (flipChainDivisors σ i₀).ncard _ hΓ0
      (finite_range_divisor _) (fun j => (model (i₀ + j)).X) (fun j => (model (i₀ + j)).P)
      (fun j => hdimd _) (fun j => hkltI _)
      (fun j Q => Set.mem_insert_of_mem _ (hcoeff _ Q))
      (fun j => by
        beta_reduce
        rw [hΓ, hst (i₀ + j) (by omega)]
        have hpos := (Set.ncard_pos ((hfin i₀).image (flipChainLogDiscrepancy σ (i₀ + j)))).2
          (hne.image _)
        exact ⟨Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 hpos),
          Set.ncard_image_le (hfin i₀)⟩)
      (by beta_reduce; rw [hU]; exact hwf) (by beta_reduce; rw [hU]; exact hnot)
    exact hacc Γ' hΓ' hΓ'fin a hpairs ha
  obtain ⟨i₁, hi₁⟩ := exists_stable_of_acc (D := flipChainDivisors σ)
    (b := flipChainLogDiscrepancy σ) hfin (fun i w hw => (hstep i w hw).1)
    (fun i w hw => (hstep i w hw).2) hACC
  -- The lift to `ℚ`-factorial terminal flips, from HL5.
  obtain ⟨A', hdA', hqA', htA', hinf⟩ := h5 d (fun j => model (i₁ + j)) (fun j => s (i₁ + j))
    (fun j => σ (i₁ + j)) (fun j => hdimd _) (fun j => hkltI _) (fun j => hs _)
    (fun j => (hσ _).1) (fun j v hv a ha => by
      beta_reduce at hv ha ⊢
      obtain ⟨hD1, hb1⟩ := hi₁ (i₁ + j) (by omega)
      obtain ⟨hD2, hb2⟩ := hi₁ (i₁ + j + 1) (by omega)
      have hwv := comap_symm_comap (flipChainEquiv σ (i₁ + j)) v
      have hwD : v.comap (flipChainEquiv σ (i₁ + j)).symm.toRingHom ∈
          flipChainDivisors σ (i₁ + j) := by
        rw [mem_flipChainDivisors, hwv]
        exact hv
      rw [hD1] at hwD
      have hwD' : v.comap (flipChainEquiv σ (i₁ + j)).symm.toRingHom ∈
          flipChainDivisors σ (i₁ + j + 1) := by
        rw [hD2]
        exact hwD
      obtain ⟨-, -, b', hb', -⟩ := (mem_flipChainDivisors σ).1 hwD'
      have e1 := flipChainLogDiscrepancy_eq h3 σ hb'
      have e2 : flipChainLogDiscrepancy σ (i₁ + j)
          (v.comap (flipChainEquiv σ (i₁ + j)).symm.toRingHom) = a :=
        flipChainLogDiscrepancy_eq h3 σ (by rw [hwv]; exact ha)
      have hba : b' = a := by rw [← e1, ← e2, hb2 _ hwD, hb1 _ hwD]
      rw [comap_flipChainEquiv_succ, hwv, hba] at hb'
      exact hb')
  exact hqt A' hdA' hqA' htA' hinf

end Klt

/-! ## The reduction -/

section Reduction

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- S29 `HanLiuReduction` (Han and Liu, Theorem 1.1), proved from the named hypotheses HL1 to HL5. The ACC for the global mlds of enc pairs of dimension `d` with finite coefficients and the termination of `ℚ`-factorial terminal flips in dimension `d` give the termination of lc flips in each dimension `m ≤ d`. Its status is `proved-mod`. -/
theorem Reductions.hanLiu (h1 : HanLiuDimensionDescent k) (h2 : LcTerminationOfKltTermination k)
    (h3 : FlipLogDiscrepancies k) (h4 : HanLiuEncSequence k) (h5 : TerminalLiftOfFlips k)
    (d : ℕ) : HanLiuReduction k d := by
  intro hacc hqt m hm
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact termination_zero k
    have hm' : EncMldACC k m ∧ QFactorialTerminalTermination k m := by
      rcases hm.eq_or_lt with rfl | hlt
      · exact ⟨hacc, hqt⟩
      · exact ⟨(h1 d (by omega)).1 hacc m hm, (h1 d (by omega)).2 hqt m hm⟩
    refine h2 m fun m' hm'' => ?_
    rcases hm''.eq_or_lt with rfl | hlt
    · exact kltTermination_of_hypotheses h3 h4 h5 hm'.1 hm'.2
    · exact kltTermination_of_termination (ih m' hlt (by omega))

end Reduction

end MinimalModel
