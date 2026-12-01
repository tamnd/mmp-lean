/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.GermSheets
import MinimalModel.Fidelity.GermPrimitive

/-!
# Fidelity: the local covering of a prime germ

Checks F2 and F3 of spec 06.3 for `MinimalModel/ForMathlib/GermCover.lean` and
`MinimalModel/ForMathlib/GermSheets.lean`, the steps B1–B4 of the local parametrization of a prime
germ in normal position. It does not state S59 `KahlerThreefoldMMP`.

* F2: for the cusp `w ^ 2 = z ^ 3` in `ℂ{z, w}`, the polynomial `Q` of the covering has degree
  two for every choice of the primitive element (`cusp_natDegree_eq_two`), so the covering of
  `exists_localCovering` has `b = 2` sheets: over each `y` near `0` with `δ(y) ≠ 0` the fibre has
  exactly two points (`cusp_localCovering`). The proof that `Q` is not linear uses that
  `δ ^ 2 z ^ 3` is never a square in `ℂ{z}` (`sq_ne_sq_mul_X_zero_pow_three`).
  For the local parametrization of B1–B4 (`exists_localParametrization`), the representative
  contains the singular point `0`, is near each point over `δ ≠ 0` the graph of an analytic map,
  and its part over `δ ≠ 0` is dense, so `0` is a limit of such points (`cusp_regular_dense`).
* F3: the germ `z₀ = 0` in `ℂ{z₀, w}`, projected to `z₀`, has an infinite fibre over `0` for every
  representative (`zAxis_fiber_infinite`). So the finiteness of the fibres in B1 needs normal
  position, and `exists_localCovering` shows that this germ is not in normal position
  (`not_isNoetherNormalization_zAxisIdeal`).
-/

open ConvergentPowerSeries Polynomial Filter Topology
open MvPowerSeries (sumAt)

noncomputable section

namespace MinimalModel

/-! ## F2: the cusp has two sheets -/

theorem not_sq_eq_X_zero_pow_mul_sq {a : ConvergentPowerSeries (Fin 1) ℂ} (ha : ¬X 0 ∣ a)
    (m : ℕ) (r : ConvergentPowerSeries (Fin 1) ℂ) : r ^ 2 ≠ X 0 ^ (2 * m + 1) * a ^ 2 := by
  have hz := prime_X_zero
  induction m generalizing r with
  | zero =>
    intro h
    obtain ⟨s, rfl⟩ : X 0 ∣ r := hz.dvd_of_dvd_pow (n := 2) ⟨a ^ 2, by rw [h]; ring⟩
    have h2 : X 0 * s ^ 2 = a ^ 2 :=
      mul_left_cancel₀ hz.ne_zero (by linear_combination h)
    exact ha (hz.dvd_of_dvd_pow ⟨s ^ 2, h2.symm⟩)
  | succ m ih =>
    intro h
    obtain ⟨s, rfl⟩ : X 0 ∣ r :=
      hz.dvd_of_dvd_pow (n := 2) ⟨X 0 ^ (2 * m + 2) * a ^ 2, by rw [h]; ring⟩
    exact ih s (mul_left_cancel₀ (pow_ne_zero 2 hz.ne_zero) (by linear_combination h))

/-- `δ ^ 2 z ^ 3` is not a square in `ℂ{z}` for `δ ≠ 0`: the power of `z` in it is odd. -/
theorem sq_ne_sq_mul_X_zero_pow_three {δ : ConvergentPowerSeries (Fin 1) ℂ} (hδ : δ ≠ 0)
    (r : ConvergentPowerSeries (Fin 1) ℂ) : r ^ 2 ≠ δ ^ 2 * X 0 ^ 3 := by
  obtain ⟨k, a, ha, rfl⟩ := WfDvdMonoid.max_power_factor hδ prime_X_zero.irreducible
  intro h
  exact not_sq_eq_X_zero_pow_mul_sq ha (k + 1) r (by rw [h]; ring)

/-- F2: for the cusp, the polynomial `Q` of A3 that `exists_localCovering` uses has degree two,
whatever the primitive element `c₀ w`, even `c₀ = 0`. It divides `X ^ 2 - c₀ ^ 2 z ^ 3`, and it is
not linear: else `δ w` is a series `a(z)` modulo the cusp, and `a ^ 2 = δ ^ 2 z ^ 3`. -/
theorem cusp_natDegree_eq_two {c : Fin 1 → ℂ} {Q H : (ConvergentPowerSeries (Fin 1) ℂ)[X]}
    {δ : ConvergentPowerSeries (Fin 1) ℂ}
    (hQd : Q.IsDistinguishedAt (IsLocalRing.maximalIdeal _)) (hirr : Irreducible Q)
    (hQ : ∀ G, evalInl (linearForm (Sum.elim 0 c)) G ∈ cuspIdeal ↔ Q ∣ G) (hδ : δ ≠ 0)
    (hH : rename Sum.inl δ * X (Sum.inr 0) - evalInl (linearForm (Sum.elim 0 c)) H ∈
      cuspIdeal) :
    Q.natDegree = 2 := by
  set ℓ := linearForm (Sum.elim 0 c : Fin 1 ⊕ Fin 1 → ℂ) with hℓdef
  have hℓ : ℓ = c 0 • X (Sum.inr 0) := by simp [ℓ, linearForm, Fintype.sum_sum_type]
  have hm : X (Sum.inr 0) ^ 2 - X (Sum.inl 0) ^ 3 ∈ cuspIdeal := by
    rw [← evalInl_cuspPoly]
    exact Ideal.mem_span_singleton_self _
  have hz : rename (𝕜 := ℂ) (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1) (X 0) = X (Sum.inl 0) :=
    rename_X _ _
  have hinj : ∀ a, rename (𝕜 := ℂ) (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1) a ∈ cuspIdeal → a = 0 := by
    intro a ha
    have h := isNoetherNormalization_cuspIdeal.1
    rw [linSubst_renameMatrix] at h
    apply h
    rw [map_zero, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact ha
  have hpos : 0 < Q.natDegree :=
    natDegree_pos_iff_degree_pos.mpr (hQd.monic.degree_pos_of_not_isUnit hirr.not_isUnit)
  -- `Q` divides `X ^ 2 - c₀ ^ 2 z ^ 3`
  have hle : Q.natDegree ≤ 2 := by
    have hG : Q ∣ Polynomial.X ^ 2 - C (c 0 ^ 2 • X 0 ^ 3) := by
      refine (hQ _).mp ?_
      have : evalInl ℓ (Polynomial.X ^ 2 - C (c 0 ^ 2 • X 0 ^ 3)) =
          c 0 ^ 2 • (X (Sum.inr 0) ^ 2 - X (Sum.inl 0) ^ 3) := by
        rw [evalInl_sub, map_pow (evalInl ℓ), evalInl_X, evalInl_C, map_smul, map_pow, hz, hℓ,
          smul_pow, smul_sub]
      rw [this, Algebra.smul_def]
      exact cuspIdeal.mul_mem_left _ hm
    have h := natDegree_le_of_dvd hG (monic_X_pow_sub_C _ two_ne_zero).ne_zero
    rwa [natDegree_X_pow_sub_C] at h
  refine le_antisymm hle (by_contra fun h1 => ?_)
  have hQ1 : Q.natDegree = 1 := by omega
  -- if `Q` is linear, then `δ w` is a series in `z` modulo the cusp
  have hR : H %ₘ Q = C ((H %ₘ Q).coeff 0) := by
    refine eq_C_of_natDegree_eq_zero ?_
    have h := natDegree_modByMonic_lt H hQd.monic (fun h => by
      rw [h, natDegree_one] at hQ1
      omega)
    omega
  set a := (H %ₘ Q).coeff 0
  have hHR : evalInl ℓ H - rename Sum.inl a ∈ cuspIdeal := by
    have h : Q * (H /ₘ Q) = H - H %ₘ Q := eq_sub_of_add_eq' (modByMonic_add_div H Q)
    have hdiv := (hQ (Q * (H /ₘ Q))).mpr (dvd_mul_right _ _)
    rwa [h, evalInl_sub, hR, evalInl_C] at hdiv
  have hDA : rename Sum.inl δ * X (Sum.inr 0) - rename Sum.inl a ∈ cuspIdeal := by
    have h := cuspIdeal.add_mem hH hHR
    rwa [sub_add_sub_cancel] at h
  have key : rename (𝕜 := ℂ) (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1) (δ ^ 2 * X 0 ^ 3 - a ^ 2) ∈
      cuspIdeal := by
    have e : rename (𝕜 := ℂ) (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1) (δ ^ 2 * X 0 ^ 3 - a ^ 2) =
        (rename Sum.inl δ * X (Sum.inr 0) - rename Sum.inl a) *
            (rename Sum.inl δ * X (Sum.inr 0) + rename Sum.inl a) -
          rename Sum.inl δ ^ 2 * (X (Sum.inr 0) ^ 2 - X (Sum.inl 0) ^ 3) := by
      rw [map_sub, map_mul, map_pow, map_pow, map_pow, hz]
      ring
    rw [e]
    exact cuspIdeal.sub_mem (cuspIdeal.mul_mem_right _ hDA) (cuspIdeal.mul_mem_left _ hm)
  exact sq_ne_sq_mul_X_zero_pow_three hδ a (sub_eq_zero.mp (hinj _ key)).symm

/-- F2: the cusp has `b = 2` sheets. The covering of B1–B2 over a connected neighbourhood `U` of
`0` in `ℂ_z` has, over each `y ∈ U` with `δ(y) ≠ 0`, a fibre of exactly two points, and such `y`
exist. -/
theorem cusp_localCovering :
    ∃ (δ : ConvergentPowerSeries (Fin 1) ℂ) (U : Set (Fin 1 → ℂ)) (W : Set (Fin 1 → ℂ))
      (V : Set (Fin 1 ⊕ Fin 1 → ℂ)),
      IsOpen U ∧ 0 ∈ U ∧ IsConnected U ∧ IsOpen W ∧ 0 ∈ W ∧ IsGermRep cuspIdeal U W V ∧
      (∃ y ∈ U, sumAt (δ : MvPowerSeries (Fin 1) ℂ) y ≠ 0) ∧
      ∀ y ∈ U, sumAt (δ : MvPowerSeries (Fin 1) ℂ) y ≠ 0 →
        {w : Fin 1 → ℂ | Sum.elim y w ∈ V}.ncard = 2 := by
  obtain ⟨c, Q, δ, H, U, W, V, hQd, hirr, hQ, hδ, hH, hU, hU0, hUc, hW, hW0, hrep, -, hy, -, -,
    hfib⟩ := exists_localCovering isNoetherNormalization_cuspIdeal
  have h2 := cusp_natDegree_eq_two hQd hirr hQ hδ (hH 0)
  exact ⟨δ, U, W, V, hU, hU0, hUc, hW, hW0, hrep, hy, fun y hyU hδy =>
    (hfib y hyU hδy).2.trans h2⟩

/-- F2, density: for the cusp, the representative `V` of the local parametrization of B1–B4
contains the singular point `0`, has two sheets over the points `y` with `δ(y) ≠ 0`, and its part
over `δ ≠ 0` is dense in `V`. So `0` is a limit of points of `V` over `δ ≠ 0`, where `V` is the
graph of an analytic map (B3). -/
theorem cusp_regular_dense :
    ∃ (δ : ConvergentPowerSeries (Fin 1) ℂ) (U : Set (Fin 1 → ℂ)) (W : Set (Fin 1 → ℂ))
      (V : Set (Fin 1 ⊕ Fin 1 → ℂ)),
      IsGermRep cuspIdeal U W V ∧ (0 : Fin 1 ⊕ Fin 1 → ℂ) ∈ V ∧
      (∀ y ∈ U, sumAt (δ : MvPowerSeries (Fin 1) ℂ) y ≠ 0 →
        {w : Fin 1 → ℂ | Sum.elim y w ∈ V}.ncard = 2) ∧
      (∀ y ∈ U, sumAt (δ : MvPowerSeries (Fin 1) ℂ) y ≠ 0 → ∀ w, Sum.elim y w ∈ V →
        ∃ φ : (Fin 1 → ℂ) → Fin 1 → ℂ, AnalyticAt ℂ φ y ∧ φ y = w ∧
          ∀ᶠ z in 𝓝 (Sum.elim y w), z ∈ V ↔ z ∘ Sum.inr = φ (z ∘ Sum.inl)) ∧
      V ⊆ closure {z ∈ V | sumAt (δ : MvPowerSeries (Fin 1) ℂ) (z ∘ Sum.inl) ≠ 0} ∧
      (0 : Fin 1 ⊕ Fin 1 → ℂ) ∈
        closure {z ∈ V | sumAt (δ : MvPowerSeries (Fin 1) ℂ) (z ∘ Sum.inl) ≠ 0} := by
  obtain ⟨c, Q, δ, H, U, W, V, hQd, hirr, hQ, hδ, hH, -, hU0, -, -, hW0, hrep, -, -, -, -,
    hfib, hsheet, hdense⟩ := exists_localParametrization isNoetherNormalization_cuspIdeal
  have h2 := cusp_natDegree_eq_two hQd hirr hQ hδ (hH 0)
  have h0 : (0 : Fin 1 ⊕ Fin 1 → ℂ) ∈ V := hrep.zero_mem Ideal.IsPrime.ne_top' hU0 hW0
  exact ⟨δ, U, W, V, hrep, h0, fun y hyU hδy => (hfib y hyU hδy).2.trans h2, hsheet, hdense,
    hdense h0⟩

/-! ## F3: without normal position a fibre can be infinite -/

/-- The germ `z₀ = 0` in `ℂ{z₀, w}`. -/
def zAxisIdeal : Ideal (ConvergentPowerSeries (Fin 1 ⊕ Fin 1) ℂ) :=
  Ideal.span {X (Sum.inl 0)}

instance isPrime_zAxisIdeal : zAxisIdeal.IsPrime := by
  have h : Prime (X (Sum.inl 0) : ConvergentPowerSeries (Fin 1 ⊕ Fin 1) ℂ) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (irreducible_of_coeff_single_ne_zero (i := Sum.inl 0) (by simp [ConvergentPowerSeries.coe_X])
        (by simp [ConvergentPowerSeries.coe_X]))
  exact (Ideal.span_singleton_prime h.ne_zero).mpr h

/-- F3: every representative of the germ `z₀ = 0` over a neighbourhood of `0` contains a
neighbourhood of `0` in the line `z₀ = 0`, so its fibre over `0` is infinite. -/
theorem zAxis_fiber_infinite {U : Set (Fin 1 → ℂ)} {W : Set (Fin 1 → ℂ)}
    {V : Set (Fin 1 ⊕ Fin 1 → ℂ)} (hU0 : 0 ∈ U) (hW : W ∈ 𝓝 0)
    (hrep : IsGermRep zAxisIdeal U W V) :
    {w : Fin 1 → ℂ | Sum.elim (0 : Fin 1 → ℂ) w ∈ V}.Infinite := by
  obtain ⟨k, g, hg, -, rfl⟩ := hrep
  have hmem : ∀ i, X (Sum.inl 0) ∣ g i := fun i => by
    have hi : g i ∈ zAxisIdeal := hg ▸ Ideal.subset_span ⟨i, rfl⟩
    exact Ideal.mem_span_singleton.mp hi
  choose h hh using hmem
  have hzero : ∀ᶠ z in 𝓝 (0 : Fin 1 ⊕ Fin 1 → ℂ), z (Sum.inl 0) = 0 →
      ∀ i, sumAt (g i : MvPowerSeries _ ℂ) z = 0 := by
    filter_upwards [eventually_all.mpr fun i => eventually_sumAt_mul (X (Sum.inl 0)) (h i)]
      with z hz h0 i
    rw [hh i, hz i, sumAt_X', h0, zero_mul]
  have hcont : Continuous fun w : Fin 1 → ℂ => (Sum.elim 0 w : Fin 1 ⊕ Fin 1 → ℂ) :=
    continuous_pi fun i => by
      rcases i with i | i
      · exact continuous_const
      · exact continuous_apply i
  have hz0 : (Sum.elim 0 0 : Fin 1 ⊕ Fin 1 → ℂ) = 0 := Sum.elim_zero_zero
  have hnhds : {w : Fin 1 → ℂ | w ∈ W ∧
      ∀ i, sumAt (g i : MvPowerSeries _ ℂ) (Sum.elim (0 : Fin 1 → ℂ) w) = 0} ∈ 𝓝 0 := by
    have h1 := hcont.tendsto 0
    rw [hz0] at h1
    filter_upwards [hW, h1.eventually hzero] with w hw hw'
    exact ⟨hw, hw' rfl⟩
  refine (infinite_of_mem_nhds 0 hnhds).mono fun w hw => ?_
  exact ⟨by simpa using hU0, by simpa using hw.1, hw.2⟩

/-- F3: by the finiteness of the fibres in `exists_localCovering`, the germ `z₀ = 0` is not in
normal position for the projection to `z₀`. -/
theorem not_isNoetherNormalization_zAxisIdeal :
    ¬IsNoetherNormalization zAxisIdeal (renameMatrix (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1)) := by
  intro hN
  obtain ⟨-, -, -, -, U, W, V, -, -, -, -, -, -, hU0, -, hW, hW0, hrep, -, -, -, hfin, -⟩ :=
    exists_localCovering hN
  exact zAxis_fiber_infinite hU0 (hW.mem_nhds hW0) hrep (hfin 0 hU0).1

end MinimalModel
