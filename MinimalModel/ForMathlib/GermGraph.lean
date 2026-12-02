/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.GermDimension

/-!
# The dimension of a germ at the points of its graph part

This file is step P7b of the plan `docs/fidelity/S59-instance.md` for the check F2 of S59
(`KahlerThreefoldMMP`). It computes the Krull dimension of the germ of a set at the points where
the set is the graph of an analytic map, and shows that these points are dense in the zero set of
a prime germ.

* **Germ dimension** (`ConvergentPowerSeries.germDimAt`): the Krull dimension of the quotient of
  the convergent power series by the ideal of the germ of `M` at `a`, after translation of `a` to
  the origin. It depends only on the germ of `M` at `a` (`germDimAt_congr`).
* **Graphs** (`ringKrullDim_quotient_vanishingIdeal_graph`, `germDimAt_eq_of_graph`): if `M` is
  near `a` the graph of an analytic map on an open set of `ℂ ^ k`, then the germ dimension is `k`.
  Weierstrass division by the series `X (inr j) - φ_j` shows that every series is a series in the
  first `k` variables modulo the ideal of the graph, and the identity theorem on the graph shows
  that no nonzero series in the first `k` variables lies in it.
* **Linear changes** (`germDimAt_preimage_mulVec`): an invertible linear change of coordinates
  does not change the germ dimension.
* **Density** (`eventually_mem_closure_germDimAt`): near the origin, each point of the zero set of
  a prime `p` is a limit of points where the germ dimension is the Krull dimension of the quotient
  by `p`. After a linear change of coordinates `p` is in normal position, and the graph points of
  `ringKrullDim_eq_and_dense_graph` are dense.

This file does not state S59 `KahlerThreefoldMMP` (Höring-Peternell).
-/

open Filter Topology Matrix
open MvPowerSeries (sumAt)

noncomputable section

namespace ConvergentPowerSeries

section GermDim

variable {σ : Type*} [Fintype σ]

/-- The dimension of the germ of `M` at `a`: the Krull dimension of the quotient of the convergent
power series by the ideal of the germ at the origin of the translate of `M` by `-a`. -/
def germDimAt (M : Set (σ → ℂ)) (a : σ → ℂ) : WithBot ℕ∞ :=
  ringKrullDim (ConvergentPowerSeries σ ℂ ⧸ vanishingIdeal (σ := σ) (𝕜 := ℂ) ((a + ·) ⁻¹' M))

/-- The germ dimension depends only on the germ of the set. -/
theorem germDimAt_congr {M M' : Set (σ → ℂ)} {a : σ → ℂ} (h : ∀ᶠ y in 𝓝 a, y ∈ M ↔ y ∈ M') :
    germDimAt M a = germDimAt M' a := by
  rw [← map_add_left_nhds_zero, eventually_map] at h
  have h' : vanishingIdeal ((a + ·) ⁻¹' M) = vanishingIdeal ((a + ·) ⁻¹' M') :=
    le_antisymm (vanishingIdeal_anti (h.mono fun _ hz => hz.2))
      (vanishingIdeal_anti (h.mono fun _ hz => hz.1))
  unfold germDimAt
  rw [h']

end GermDim

section Graph

variable {k : ℕ} {ι : Type*} [Fintype ι]

/-- **The dimension of a graph at the origin.** If near the origin `M` is the graph of a map `φ`
from `ℂ ^ k` that is analytic at `0` with `φ 0 = 0`, then the quotient by the ideal of the germ of
`M` is the ring of series in the first `k` variables, of Krull dimension `k`. -/
theorem ringKrullDim_quotient_vanishingIdeal_graph {M : Set (Fin k ⊕ ι → ℂ)}
    {φ : (Fin k → ℂ) → ι → ℂ} (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0)
    (hM : ∀ᶠ z in 𝓝 0, z ∈ M ↔ z ∘ Sum.inr = φ (z ∘ Sum.inl)) :
    ringKrullDim (ConvergentPowerSeries (Fin k ⊕ ι) ℂ ⧸ vanishingIdeal M) = k := by
  classical
  have ha : ∀ j, ∃ a : ConvergentPowerSeries (Fin k) ℂ,
      ∀ᶠ y in 𝓝 0, sumAt (a : MvPowerSeries (Fin k) ℂ) y = φ y j := fun j => by
    obtain ⟨a, ha⟩ := exists_germHom_eq (analyticAt_pi_iff.mp hφ j)
    rw [germHom_apply] at ha
    exact ⟨a, Germ.coe_eq.mp ha⟩
  choose a ha using ha
  have ha0 : ∀ j, MvPowerSeries.constantCoeff (a j : MvPowerSeries (Fin k) ℂ) = 0 := fun j => by
    rw [← MvPowerSeries.sumAt_zero_right, (ha j).self_of_nhds, hφ0, Pi.zero_apply]
  have hinl : Tendsto (fun z : Fin k ⊕ ι → ℂ => z ∘ Sum.inl) (𝓝 0) (𝓝 0) :=
    (continuous_pi fun i => continuous_apply (Sum.inl i)).tendsto' 0 0 rfl
  -- The coordinates `X (inr j)` agree with the series of `φ_j` modulo the ideal of the graph.
  have hrel : ∀ j, X (Sum.inr j) - rename Sum.inl (a j) ∈ vanishingIdeal M := fun j => by
    refine mem_vanishingIdeal.mpr ?_
    filter_upwards [hM, hinl.eventually (ha j),
      eventually_sumAt_sub (X (Sum.inr j)) (rename Sum.inl (a j))] with z hz hza hsub hzM
    rw [hsub, sumAt_X', sumAt_rename_inl, hza, ← hz.mp hzM, Function.comp_apply, sub_self]
  let ψ : ConvergentPowerSeries (Fin k) ℂ →+*
      ConvergentPowerSeries (Fin k ⊕ ι) ℂ ⧸ vanishingIdeal M :=
    (Ideal.Quotient.mk _).comp (rename (𝕜 := ℂ) (Sum.inl : Fin k → Fin k ⊕ ι)).toRingHom
  -- Injectivity: a series in the first variables that vanishes on the graph vanishes.
  have hinj : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).mpr fun f hf => ?_
    have hf' : rename Sum.inl f ∈ vanishingIdeal M := Ideal.Quotient.eq_zero_iff_mem.mp hf
    let j : (Fin k → ℂ) → Fin k ⊕ ι → ℂ := fun y => Sum.elim y (φ y)
    have hc : ContinuousAt j 0 := by
      refine continuousAt_pi.mpr fun i => ?_
      cases i with
      | inl i => exact (continuous_apply i).continuousAt
      | inr i => exact (continuous_apply i).continuousAt.comp hφ.continuousAt
    have h0 : j 0 = 0 := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact congrFun hφ0 i
    have hj : Tendsto j (𝓝 0) (𝓝 0) := h0 ▸ hc.tendsto
    refine eq_zero_of_eventually_sumAt_eq_zero ?_
    filter_upwards [hj.eventually (mem_vanishingIdeal.mp hf'), hj.eventually hM] with y hy hyM
    have h1 := hy (hyM.mpr rfl)
    rw [sumAt_rename_inl] at h1
    exact h1
  -- Surjectivity: Weierstrass division by the `X (inr j) - φ_j`.
  have hQ : ∀ j, (Polynomial.X - Polynomial.C (a j)).IsDistinguishedAt
      (IsLocalRing.maximalIdeal (ConvergentPowerSeries (Fin k) ℂ)) := fun j => by
    refine ⟨⟨fun {n} hn => ?_⟩, Polynomial.monic_X_sub_C _⟩
    rw [Polynomial.natDegree_X_sub_C, Nat.lt_one_iff] at hn
    subst hn
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
      Ideal.neg_mem_iff, mem_maximalIdeal_iff]
    exact ha0 j
  have hcoord : coordIdeal (fun j => Polynomial.X - Polynomial.C (a j)) ≤ vanishingIdeal M := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    have h1 : evalCoord j (Polynomial.X - Polynomial.C (a j)) =
        X (Sum.inr j) - rename Sum.inl (a j) := by
      simp [evalCoord]
    change evalCoord j (Polynomial.X - Polynomial.C (a j)) ∈ vanishingIdeal M
    rw [h1]
    exact hrel j
  have hrange : ∀ F : MvPolynomial ι (ConvergentPowerSeries (Fin k) ℂ),
      Ideal.Quotient.mk (vanishingIdeal M) (evalMv F) ∈ ψ.range := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C c => exact RingHom.mem_range.mpr ⟨c, by rw [evalMv_C]; rfl⟩
    | add p q hp hq =>
      rw [map_add, map_add]
      exact add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul, map_mul, evalMv_X]
      exact mul_mem hp (RingHom.mem_range.mpr ⟨a j, (Ideal.Quotient.eq.mpr (hrel j)).symm⟩)
  have hsurj : Function.Surjective ψ := by
    intro q
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨F, hF⟩ := exists_sub_evalMv_mem (fun j => Polynomial.X - Polynomial.C (a j)) hQ f
    obtain ⟨c, hc⟩ := RingHom.mem_range.mp (hrange F)
    exact ⟨c, hc.trans (Ideal.Quotient.eq.mpr (hcoord hF)).symm⟩
  have e : ConvergentPowerSeries (Fin k) ℂ ≃+*
      ConvergentPowerSeries (Fin k ⊕ ι) ℂ ⧸ vanishingIdeal M :=
    RingEquiv.ofBijective ψ ⟨hinj, hsurj⟩
  rw [← ringKrullDim_eq_of_ringEquiv e, ringKrullDim_eq_card, Fintype.card_fin]

/-- **The dimension of a graph.** If near a point `z₀` of `M` the set `M` is the graph of a map
`φ` from `ℂ ^ k` that is analytic at `z₀ ∘ inl`, then the germ dimension of `M` at `z₀` is `k`. -/
theorem germDimAt_eq_of_graph {M : Set (Fin k ⊕ ι → ℂ)} {z₀ : Fin k ⊕ ι → ℂ} (hz₀ : z₀ ∈ M)
    {φ : (Fin k → ℂ) → ι → ℂ} (hφ : AnalyticAt ℂ φ (z₀ ∘ Sum.inl))
    (hM : ∀ᶠ z in 𝓝 z₀, z ∈ M ↔ z ∘ Sum.inr = φ (z ∘ Sum.inl)) : germDimAt M z₀ = k := by
  have hz : z₀ ∘ Sum.inr = φ (z₀ ∘ Sum.inl) := hM.self_of_nhds.mp hz₀
  unfold germDimAt
  refine ringKrullDim_quotient_vanishingIdeal_graph
    (φ := fun v => φ (z₀ ∘ Sum.inl + v) - z₀ ∘ Sum.inr) ?_ ?_ ?_
  · have h1 : AnalyticAt ℂ (fun v : Fin k → ℂ => z₀ ∘ Sum.inl + v) 0 :=
      analyticAt_const.add analyticAt_id
    exact (hφ.comp_of_eq h1 (add_zero _)).sub analyticAt_const
  · rw [add_zero, ← hz, sub_self]
  · rw [← map_add_left_nhds_zero, eventually_map] at hM
    filter_upwards [hM] with v hv
    change z₀ + v ∈ M ↔ v ∘ Sum.inr = φ (z₀ ∘ Sum.inl + v ∘ Sum.inl) - z₀ ∘ Sum.inr
    rw [hv, eq_sub_iff_add_eq']
    exact Iff.rfl

end Graph

section Linear

variable {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
  {c : Matrix σ τ ℂ} {c' : Matrix τ σ ℂ}

/-- The substitution by an invertible matrix, as a ring isomorphism. -/
def linSubstEquiv (hcc' : c * c' = 1) (hc'c : c' * c = 1) :
    ConvergentPowerSeries σ ℂ ≃+* ConvergentPowerSeries τ ℂ where
  toFun := linSubst c
  invFun := linSubst c'
  left_inv f := by rw [linSubst_comp_apply, hcc', linSubst_one, AlgHom.id_apply]
  right_inv f := by rw [linSubst_comp_apply, hc'c, linSubst_one, AlgHom.id_apply]
  map_mul' := map_mul _
  map_add' := map_add _

/-- The ideal of the germ at the origin of the preimage of `M` under an invertible matrix is the
image of the ideal of the germ of `M` under the substitution. -/
theorem vanishingIdeal_preimage_mulVec (hcc' : c * c' = 1) (hc'c : c' * c = 1)
    (M : Set (σ → ℂ)) :
    vanishingIdeal ((c *ᵥ ·) ⁻¹' M) =
      (vanishingIdeal M).map (linSubstEquiv hcc' hc'c : _ →+* ConvergentPowerSeries τ ℂ) := by
  have hc : Tendsto (c *ᵥ · : (τ → ℂ) → σ → ℂ) (𝓝 0) (𝓝 0) :=
    (Continuous.matrix_mulVec continuous_const continuous_id).tendsto' 0 0 (Matrix.mulVec_zero c)
  have hc' : Tendsto (c' *ᵥ · : (σ → ℂ) → τ → ℂ) (𝓝 0) (𝓝 0) :=
    (Continuous.matrix_mulVec continuous_const continuous_id).tendsto' 0 0 (Matrix.mulVec_zero c')
  have hcomap : (vanishingIdeal ((c *ᵥ ·) ⁻¹' M)).comap
      (linSubstEquiv hcc' hc'c : _ →+* ConvergentPowerSeries τ ℂ) = vanishingIdeal M := by
    ext f
    rw [Ideal.mem_comap, mem_vanishingIdeal, mem_vanishingIdeal]
    change (∀ᶠ v in 𝓝 0, v ∈ (c *ᵥ ·) ⁻¹' M →
      sumAt (linSubst c f : MvPowerSeries τ ℂ) v = 0) ↔ _
    constructor
    · intro hf
      filter_upwards [hc'.eventually hf, hc'.eventually (eventually_sumAt_linSubst c f)]
        with z hz hz' hzM
      have hcz : c *ᵥ (c' *ᵥ z) = z := by rw [Matrix.mulVec_mulVec, hcc', Matrix.one_mulVec]
      have h1 := hz (show c *ᵥ (c' *ᵥ z) ∈ M by rw [hcz]; exact hzM)
      rwa [hz', hcz] at h1
    · intro hf
      filter_upwards [hc.eventually hf, eventually_sumAt_linSubst c f] with v hv hv' hvM
      rw [hv']
      exact hv hvM
  rw [← hcomap]
  exact (Ideal.map_comap_of_surjective _ (linSubstEquiv hcc' hc'c).surjective _).symm

/-- **Linear changes of coordinates.** The germ dimension of the preimage of `M` under an
invertible matrix `c` at `w₀` is the germ dimension of `M` at `c *ᵥ w₀`. -/
theorem germDimAt_preimage_mulVec (hcc' : c * c' = 1) (hc'c : c' * c = 1) (M : Set (σ → ℂ))
    (w₀ : τ → ℂ) : germDimAt ((c *ᵥ ·) ⁻¹' M) w₀ = germDimAt M (c *ᵥ w₀) := by
  have hpre : (w₀ + ·) ⁻¹' ((c *ᵥ ·) ⁻¹' M) = (c *ᵥ ·) ⁻¹' ((c *ᵥ w₀ + ·) ⁻¹' M) := by
    ext v
    simp only [Set.mem_preimage, Matrix.mulVec_add]
  unfold germDimAt
  rw [hpre, vanishingIdeal_preimage_mulVec hcc' hc'c]
  exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ _ rfl)).symm

end Linear

section Density

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **The graph points are dense.** Let `h` be a finite family of series that generates a prime
`p`. Near the origin, each point of the common zero set of `h` is a limit of points of the zero
set where its germ dimension is the Krull dimension of the quotient by `p`. -/
theorem eventually_mem_closure_germDimAt {κ : Type*} [Finite κ]
    (h : κ → ConvergentPowerSeries σ ℂ) (hp : (Ideal.span (Set.range h)).IsPrime) :
    ∀ᶠ z in 𝓝 0, z ∈ zeroSet h → z ∈ closure {y ∈ zeroSet h | germDimAt (zeroSet h) y =
      ringKrullDim (ConvergentPowerSeries σ ℂ ⧸ Ideal.span (Set.range h))} := by
  obtain ⟨d, m, A, B, hAB, hBA, hN, hdim⟩ :=
    exists_isNoetherNormalization_inl (Ideal.span (Set.range h)) hp.ne_top
  rw [hdim]
  have := hp
  have hBA' : ∀ f, linSubst A (linSubst B f) = f := fun f => by
    rw [linSubst_comp_apply, hBA, linSubst_one, AlgHom.id_apply]
  have hAB' : ∀ f, linSubst B (linSubst A f) = f := fun f => by
    rw [linSubst_comp_apply, hAB, linSubst_one, AlgHom.id_apply]
  -- The prime in normal position is generated by the substituted family.
  have hp' : Ideal.span (Set.range fun i => linSubst B (h i)) =
      (Ideal.span (Set.range h)).comap (linSubst A) := by
    refine le_antisymm (Ideal.span_le.mpr ?_) fun f hf => ?_
    · rintro _ ⟨i, rfl⟩
      change linSubst A (linSubst B (h i)) ∈ Ideal.span (Set.range h)
      rw [hBA']
      exact Ideal.subset_span ⟨i, rfl⟩
    · rw [← hAB' f, show (Set.range fun i => linSubst B (h i)) = linSubst B '' Set.range h from
        Set.range_comp (linSubst B) h, ← Ideal.map_span]
      exact Ideal.mem_map_of_mem _ hf
  obtain ⟨-, U, W, V, hU, h0U, hW, h0W, ⟨r, g, hg, -, hV⟩, hdense⟩ :=
    ringKrullDim_eq_and_dense_graph hN
  have hg1 : ∀ i, g i ∈ Ideal.span (Set.range fun i => linSubst B (h i)) := fun i => by
    rw [hp', ← hg]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hg2 : ∀ i, linSubst B (h i) ∈ Ideal.span (Set.range g) := fun i => by
    rw [hg, ← hp']
    exact Ideal.subset_span ⟨i, rfl⟩
  -- Near the origin, `V` is the preimage of the zero set of `h` under `B`.
  have hVT : ∀ᶠ w in 𝓝 (0 : Fin d ⊕ Fin m → ℂ), w ∈ V ↔ B *ᵥ w ∈ zeroSet h := by
    have hinl : ∀ᶠ w in 𝓝 (0 : Fin d ⊕ Fin m → ℂ), w ∘ Sum.inl ∈ U :=
      ((continuous_pi fun i => continuous_apply (Sum.inl i)).tendsto' 0 0 rfl).eventually
        (hU.mem_nhds h0U)
    have hinr : ∀ᶠ w in 𝓝 (0 : Fin d ⊕ Fin m → ℂ), w ∘ Sum.inr ∈ W :=
      ((continuous_pi fun i => continuous_apply (Sum.inr i)).tendsto' 0 0 rfl).eventually
        (hW.mem_nhds h0W)
    filter_upwards [hinl, hinr, eventually_zeroSet_subset hg1, eventually_zeroSet_subset hg2,
      eventually_all.mpr fun i => eventually_sumAt_linSubst B (h i)] with w hwU hwW h1 h2 h3
    rw [hV]
    constructor
    · rintro ⟨-, -, hw⟩ i
      rw [← h3 i]
      exact h2 hw i
    · intro hw
      have hw' : ∀ i, sumAt (h i : MvPowerSeries σ ℂ) (B *ᵥ w) = 0 := hw
      exact ⟨hwU, hwW, h1 fun i => (h3 i).trans (hw' i)⟩
  obtain ⟨N, hNsub, hNo, h0N⟩ := eventually_nhds_iff.mp hVT
  have hA : Tendsto (A *ᵥ · : (σ → ℂ) → Fin d ⊕ Fin m → ℂ) (𝓝 0) (𝓝 0) :=
    (Continuous.matrix_mulVec continuous_const continuous_id).tendsto' 0 0 (Matrix.mulVec_zero A)
  have hBc : Continuous (B *ᵥ · : (Fin d ⊕ Fin m → ℂ) → σ → ℂ) :=
    Continuous.matrix_mulVec continuous_const continuous_id
  filter_upwards [hA (hNo.mem_nhds h0N)] with z hzN hz
  have hBAz : B *ᵥ (A *ᵥ z) = z := by rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  have hwV : A *ᵥ z ∈ V := (hNsub _ hzN).mpr (by rw [hBAz]; exact hz)
  have h3 : B *ᵥ (A *ᵥ z) ∈ closure ((B *ᵥ ·) '' _) :=
    image_closure_subset_closure_image hBc
      (Set.mem_image_of_mem _ (hNo.inter_closure ⟨hzN, hdense hwV⟩))
  rw [hBAz] at h3
  refine closure_mono ?_ h3
  rintro _ ⟨w, ⟨hwN, hwV, φ, hφ, hφV⟩, rfl⟩
  refine ⟨(hNsub w hwN).mp hwV, ?_⟩
  refine (germDimAt_preimage_mulVec hBA hAB (zeroSet h) w).symm.trans ?_
  exact (germDimAt_congr (eventually_of_mem (hNo.mem_nhds hwN) fun y hy => (hNsub y hy).symm)).trans
    (germDimAt_eq_of_graph hwV hφ hφV)

omit [DecidableEq σ] in
/-- The germ dimension of a translate. -/
theorem germDimAt_preimage_add (M : Set (σ → ℂ)) (b u : σ → ℂ) :
    germDimAt ((b + ·) ⁻¹' M) u = germDimAt M (b + u) := by
  have h : (u + ·) ⁻¹' ((b + ·) ⁻¹' M) = (b + u + ·) ⁻¹' M := by
    ext v
    simp only [Set.mem_preimage, add_assoc]
  unfold germDimAt
  rw [h]

omit [DecidableEq σ] in
/-- If near `y` the set `M` is the translate of the common zero set of a finite family `h`, then
the germ dimension of `M` at `y` is the Krull dimension of the quotient by the ideal generated
by `h` (the Nullstellensatz `ringKrullDim_quotient_vanishingIdeal_zeroSet`). -/
theorem germDimAt_eq_ringKrullDim {M : Set (σ → ℂ)} {y : σ → ℂ} {κ : Type*} [Finite κ]
    {h : κ → ConvergentPowerSeries σ ℂ} (hM : ∀ᶠ v in 𝓝 0, y + v ∈ M ↔ v ∈ zeroSet h) :
    germDimAt M y = ringKrullDim (ConvergentPowerSeries σ ℂ ⧸ Ideal.span (Set.range h)) := by
  have h' : vanishingIdeal ((y + ·) ⁻¹' M) = vanishingIdeal (zeroSet h) :=
    le_antisymm (vanishingIdeal_anti (hM.mono fun _ hv => hv.2))
      (vanishingIdeal_anti (hM.mono fun _ hv => hv.1))
  unfold germDimAt
  rw [h', ringKrullDim_quotient_vanishingIdeal_zeroSet]

/-- **The graph points are dense, at a point `y`.** If near `y` the set `M` is the translate of
the common zero set of a finite family `h` that generates a prime `p`, then near `y` each point
of `M` is a limit of points of `M` where its germ dimension is the Krull dimension of the quotient
by `p`. -/
theorem eventually_mem_closure_germDimAt_of_eventually {M : Set (σ → ℂ)} {y : σ → ℂ} {κ : Type*}
    [Finite κ] {h : κ → ConvergentPowerSeries σ ℂ} (hp : (Ideal.span (Set.range h)).IsPrime)
    (hM : ∀ᶠ v in 𝓝 0, y + v ∈ M ↔ v ∈ zeroSet h) :
    ∀ᶠ z in 𝓝 y, z ∈ M → z ∈ closure {z' ∈ M | germDimAt M z' =
      ringKrullDim (ConvergentPowerSeries σ ℂ ⧸ Ideal.span (Set.range h))} := by
  obtain ⟨N, hNsub, hNo, h0N⟩ := eventually_nhds_iff.mp hM
  rw [← map_add_left_nhds_zero, eventually_map]
  filter_upwards [eventually_mem_closure_germDimAt h hp, hNo.mem_nhds h0N] with v hv hvN hvM
  have h1 := Set.mem_image_of_mem (y + ·)
    (hNo.inter_closure ⟨hvN, hv ((hNsub v hvN).mp hvM)⟩)
  refine closure_mono ?_
    (image_closure_subset_closure_image (continuous_const.add continuous_id) h1)
  rintro _ ⟨u, ⟨huN, huZ, hu⟩, rfl⟩
  refine ⟨(hNsub u huN).mpr huZ, (germDimAt_preimage_add M y u).symm.trans ?_⟩
  exact (germDimAt_congr (eventually_of_mem (hNo.mem_nhds huN) fun w hw => hNsub w hw)).trans hu

end Density

end ConvergentPowerSeries

end
