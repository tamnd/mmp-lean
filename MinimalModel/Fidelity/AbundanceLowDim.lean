/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.LogLc
import MinimalModel.Fidelity.MldFujita
import MinimalModel.Fidelity.Surfaces

/-!
# Fidelity: the checks F2, F3 and F4 of S14, S17, S43 and S45

Checks F2, F3 and F4 of spec 06.3 for four statements of milestone S1: abundance for surfaces S14 (`SurfaceAbundance`), abundance for 3-folds S17 (`ThreefoldAbundance`), abundance for numerical dimension zero S43 (`AbundanceNuZero`) and generalised abundance S45 (`GeneralizedAbundance`). The base field is algebraically closed of characteristic zero where the statements ask for it.

* The toric boundary `H₀ + ... + Hₙ₊₁` of `ℙⁿ⁺¹` is the sum of the coordinate hyperplanes, which are distinct (`hyperplane_injective`). With `K = -(n + 2) H₀`, the divisor `K + Δ` has degree `0`, so it is principal (`spaceToricPair_isPrincipal`). So `K + Δ` is nef and semiample (`spaceToricModel_isNef`, `spaceToricPair_isSemiample`).
* The pair `(ℙⁿ⁺¹, H₀ + ... + Hₙ₊₁)` is lc (`spaceToricPair_isLc`). On the chart `0` take the coordinates `Tₗ = Xₗ₊₁ / X₀` with `u = 1`. On the chart `p + 1` take the functions `spaceQuotCoord k n p` with `u = -Tₚ^(n + 2)`. In both cases `K + Δ = div(u) + ∑ div(aₗ)` near the point, so the criterion `Pair.isLc_of_logGeneratedAt` applies with all `δₗ = 1`.
* F2 for S14 and S17: `(ℙ², H₀ + H₁ + H₂)` and `(ℙ³, H₀ + ... + H₃)` are lc, their boundaries have rational coefficients, and `K + Δ` is nef and semiample (`spaceToricModel_surfaceAbundance`, `spaceToricModel_threefoldAbundance`).
* F3 for S14 and S17: S14 is S40 in dimension 2 (`surfaceAbundance_iff`), and S40 in dimension 3 implies S17 (`threefoldAbundance_of_abundance`).
* A pseudo-effective divisor `D` with `⌊m D⌋ = 0` for each `m` has numerical dimension `0` (`numericalDim_eq_zero_of_roundDown`): for `κ > 0`, the bound `c m^κ ≤ h⁰(A)` fails for large `m`.
* F2 for S43: on the point, `K = 0` is lc, nef, of numerical dimension `0`, and semiample (`pointModel_abundanceNuZero`). F3 for S43: S40 in each dimension implies S43 (`abundanceNuZero_of_abundance`). F4 for S43: `ν(K_{ℙ¹}) = ⊥ ≠ 0` (`projectiveLinePair_numericalDim`).
* F2 for S45: on `(ℙ¹, ⅘ [∞] + ⅘ [0] + ⅘ [1])` with `L = 0`, the divisor `K + Δ` of degree `⅖` is numerically equivalent to `M = ⅖ [∞]`, and `5 M = 2 [∞]` is free (`threePointModel_generalizedAbundance`). F3 for S45: the variant with an integral free divisor in place of `M` is false on the same pair, since `⅖` is not an integer (`not_generalizedAbundanceIntegral`). F4 for S45: the conclusion fails on `(ℙ¹, 0)` with `L = 0`, since a free divisor has a degree at least zero and `K` has degree `-2` (`not_generalizedAbundance_conclusion_projectiveLine`).
-/

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial Filter

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {n : ℕ}

/-! ## The toric boundary of `ℙⁿ⁺¹` -/

section Toric

variable (k n) in
/-- The coordinate hyperplanes `Xᵢ = 0` of `ℙⁿ⁺¹` are distinct. -/
theorem hyperplane_injective : Function.Injective (hyperplane k n) := by
  intro i j h
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · rw [hi, hj]
    · subst hi
      rw [hyperplane_of_ne_zero hj] at h
      exact absurd h (hyperplane_zero_ne _)
  · by_cases hj : j = 0
    · subst hj
      rw [hyperplane_of_ne_zero hi] at h
      exact absurd h.symm (hyperplane_zero_ne _)
    · rw [hyperplane_of_ne_zero hi, hyperplane_of_ne_zero hj] at h
      have h1 := congrArg (fun Q => (AffSpace.toPrime Q.1).asIdeal) (spaceChartDivisor_injective 0 h)
      change Ideal.span {(X (i.pred hi) : SpaceRing k (n + 1))} = Ideal.span {X (j.pred hj)} at h1
      have h2 : (X (i.pred hi) : SpaceRing k (n + 1)) ∈ Ideal.span {X (j.pred hj)} :=
        h1 ▸ Ideal.mem_span_singleton_self _
      rw [Ideal.mem_span_singleton, MvPolynomial.X_dvd_X] at h2
      exact (Fin.pred_inj.mp h2).symm

variable (k n) in
/-- The toric boundary `H₀ + ... + Hₙ₊₁` of `ℙⁿ⁺¹`, the sum of the coordinate hyperplanes. -/
def spaceToricBoundary : Divisor ℤ (projectiveSpace k (n + 1)) :=
  ∑ i : Fin (n + 1 + 1), Finsupp.single (hyperplane k n i) 1

open Classical in
/-- The coefficient of the toric boundary at `Q` is `1` when `Q` is a coordinate hyperplane, and `0` otherwise. -/
theorem spaceToricBoundary_apply (Q : PrimeDivisor (projectiveSpace k (n + 1))) :
    spaceToricBoundary k n Q = if ∃ i, hyperplane k n i = Q then 1 else 0 := by
  rw [spaceToricBoundary, Finsupp.finsetSum_apply]
  split_ifs with h
  · obtain ⟨i, rfl⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hj => Finsupp.single_eq_of_ne' ((hyperplane_injective k n).ne hj))
      (fun h => absurd (Finset.mem_univ i) h), Finsupp.single_eq_same]
  · exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne' fun h' => h ⟨i, h'⟩

variable (k n) in
/-- The pair `(ℙⁿ⁺¹, H₀ + ... + Hₙ₊₁)` with the canonical divisor `-(n + 2) H₀`. Each divisor of `ℙⁿ⁺¹` is Cartier, so `K + Δ` is `ℝ`-Cartier. -/
def spaceToricPair : Pair (projectiveSpace k (n + 1)) where
  K := projectiveSpaceCanonical k n
  Δ := Divisor.toReal (spaceToricBoundary k n)
  nonneg := fun Q => by
    change (0 : ℝ) ≤ ((spaceToricBoundary k n Q : ℤ) : ℝ)
    rw [spaceToricBoundary_apply]
    split_ifs <;> norm_num
  rCartier := Submodule.add_mem _ (Submodule.subset_span ⟨_, isCartier_projectiveSpace _, rfl⟩)
    (Submodule.subset_span ⟨_, isCartier_projectiveSpace _, rfl⟩)

variable (k n) in
/-- Let `k` have characteristic zero. The projective space `ℙⁿ⁺¹` with the pair `(ℙⁿ⁺¹, H₀ + ... + Hₙ₊₁)` and its intersection numbers is a `PairModel`. -/
def spaceToricModel [CharZero k] : PairModel k where
  X := projectiveSpace k (n + 1)
  P := spaceToricPair k n
  I := spaceIntersectionData k n
  projective := isProjective_projectiveSpace

/-- Each coefficient of the toric boundary is at most `1`. -/
theorem spaceToricPair_Δ_le_one (Q : PrimeDivisor (projectiveSpace k (n + 1))) :
    (spaceToricPair k n).Δ Q ≤ 1 := by
  change ((spaceToricBoundary k n Q : ℤ) : ℝ) ≤ 1
  rw [spaceToricBoundary_apply]
  split_ifs <;> norm_num

/-- The toric boundary has integral, so rational, coefficients. -/
theorem spaceToricPair_isRationalBoundary : (spaceToricPair k n).IsRationalBoundary := fun Q =>
  ⟨(spaceToricBoundary k n Q : ℚ), by
    change _ = ((spaceToricBoundary k n Q : ℤ) : ℝ)
    exact Rat.cast_intCast _⟩

/-- `K + Δ` of the toric pair is the integral divisor `K + H₀ + ... + Hₙ₊₁`. -/
theorem spaceToricPair_KΔ :
    (spaceToricPair k n).KΔ = Divisor.toReal ((projectiveSpaceCanonical k n).K + spaceToricBoundary k n) := by
  ext Q
  simp only [Pair.KΔ, spaceToricPair, Divisor.toReal, Finsupp.add_apply, Finsupp.mapRange_apply,
    Int.cast_add]

/-- The coefficient of `K + Δ` of the toric pair at `Q`. -/
theorem spaceToricPair_KΔ_apply (Q : PrimeDivisor (projectiveSpace k (n + 1))) :
    (spaceToricPair k n).KΔ Q = ((Finsupp.single (hyperplane k n 0) (-((n : ℤ) + 2)) Q : ℤ) : ℝ) +
      ∑ i : Fin (n + 1 + 1), ((Finsupp.single (hyperplane k n i) (1 : ℤ) Q : ℤ) : ℝ) := by
  change (((projectiveSpaceCanonical k n).K Q : ℤ) : ℝ) + ((spaceToricBoundary k n Q : ℤ) : ℝ) = _
  rw [projectiveSpaceCanonical_K, spaceToricBoundary, Finsupp.finsetSum_apply, Int.cast_sum]

/-- The divisor `K + H₀ + ... + Hₙ₊₁ = -(n + 2) H₀ + H₀ + ... + Hₙ₊₁` has degree `0`. -/
theorem spaceDegree_K_add_spaceToricBoundary :
    spaceDegree k n ((projectiveSpaceCanonical k n).K + spaceToricBoundary k n) = 0 := by
  rw [map_add, projectiveSpaceCanonical_K, spaceDegree_single, primeSpaceDegree_hyperplane_zero,
    spaceToricBoundary, map_sum]
  simp only [spaceDegree_hyperplane, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- `K + H₀ + ... + Hₙ₊₁` is principal, since its degree is `0`. -/
theorem spaceToricPair_isPrincipal :
    IsPrincipal ((projectiveSpaceCanonical k n).K + spaceToricBoundary k n) := by
  have h := isPrincipal_sub_spaceDegree ((projectiveSpaceCanonical k n).K + spaceToricBoundary k n)
  rwa [spaceDegree_K_add_spaceToricBoundary, zero_smul, sub_zero] at h

/-- `K + Δ` of the toric pair is nef: its intersection number with each curve is `0`. -/
theorem spaceToricModel_isNef [CharZero k] :
    IsNef (spaceToricModel k n).I (spaceToricModel k n).P.KΔ := by
  change IsNef (spaceIntersectionData k n) (spaceToricPair k n).KΔ
  intro C
  refine le_of_eq ?_
  rw [spaceIntersectionData_dot, spaceToricPair_KΔ, spaceDegreeReal_toReal,
    spaceDegree_K_add_spaceToricBoundary, Int.cast_zero, zero_mul]

/-- `K + Δ` of the toric pair is semiample: it is `ℝ`-linearly equivalent to `0`. -/
theorem spaceToricPair_isSemiample : IsSemiample (spaceToricPair k n).KΔ := by
  refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
  rw [Fin.sum_univ_zero, RLinEquiv, sub_zero, spaceToricPair_KΔ]
  exact Submodule.subset_span ⟨_, spaceToricPair_isPrincipal, rfl⟩

/-- Let the form of the toric pair be `u • da₀ ∧ ... ∧ daₙ` with nonzero `aₗ` in the stalk at `x`. If `K + Δ = div(u) + ∑ div(aₗ)` on the prime divisors through `x`, then the pair is generated by a log form at `x`, with all `δₗ = 1`. -/
theorem spaceToricPair_isLogGeneratedAt_of {x : (projectiveSpace k (n + 1)).toScheme}
    {u : FF (projectiveSpace k (n + 1))} (hu : u ≠ 0) (a : Fin (n + 1) → FF (projectiveSpace k (n + 1)))
    (ha0 : ∀ l, a l ≠ 0) (ha : ∀ l, a l ∈ stalkSubring x)
    (hω : (projectiveSpaceCanonical k n).ω = u • spaceWedge k (n + 1) a)
    (hK : ∀ Q : PrimeDivisor (projectiveSpace k (n + 1)), Q.1 ⤳ x →
      (spaceToricPair k n).KΔ Q = ordAt u Q + ∑ l, (ordAt (a l) Q : ℝ)) :
    (spaceToricPair k n).IsLogGeneratedAt x :=
  ⟨u, hu, fun i => a (spaceIndex i), fun i => ha0 _, fun i => ha _, fun _ => 1, fun _ => le_rfl, hω,
    fun Q hQ => by
      rw [hK Q hQ]
      congr 1
      simp only [one_mul]
      exact (Equiv.sum_comp spaceIndex (fun l => (ordAt (a l) Q : ℝ))).symm⟩

/-- Along a prime divisor through a point of the chart `p + 1`, the order of `spaceQuotCoord k n p l` is `1` on `Hₗ₊₁`, plus `1` on `H₀` when `l = p`. -/
theorem ordAt_spaceQuotCoord {p : Fin (n + 1)} {x : (projectiveSpace k (n + 1)).toScheme}
    (hx : x ∈ Set.range (spaceChart k (n + 1) p.succ)) (l : Fin (n + 1))
    {Q : PrimeDivisor (projectiveSpace k (n + 1))} (hQ : Q.1 ⤳ x) :
    ordAt (spaceQuotCoord k n p l) Q = Finsupp.single (hyperplane k n l.succ) 1 Q +
      if l = p then Finsupp.single (hyperplane k n 0) 1 Q else 0 := by
  have hp := Finsupp.single_eq_of_ne' (b := (1 : ℤ)) (ne_hyperplane_of_specializes hx hQ)
  have ht := spaceFun_X_ne_zero (k := k) p
  unfold spaceQuotCoord
  split_ifs with hl
  · subst hl
    rw [← zpow_neg_one, ordAt_zpow ht, ordAt_spaceFun_X, hp]
    ring
  · rw [ordAt_mul (spaceFun_X_ne_zero l) (inv_ne_zero ht), ← zpow_neg_one, ordAt_zpow ht,
      ordAt_spaceFun_X, ordAt_spaceFun_X, hp]
    ring

/-- The toric pair is generated by a log form at each point of `ℙⁿ⁺¹`. On the chart `0`, take `u = 1` and the coordinates `Tₗ`. On the chart `p + 1`, take `u = -Tₚ^(n + 2)` and the functions `spaceQuotCoord k n p`. -/
theorem spaceToricPair_isLogGeneratedAt (x : (projectiveSpace k (n + 1)).toScheme) :
    (spaceToricPair k n).IsLogGeneratedAt x := by
  by_cases hx : x ∈ Set.range (spaceChart k (n + 1) 0)
  · refine spaceToricPair_isLogGeneratedAt_of one_ne_zero (fun l => spaceFun (X l))
      (fun l => spaceFun_X_ne_zero l) (fun l => ?_) (one_smul _ _).symm (fun Q hQ => ?_)
    · obtain ⟨y, rfl⟩ := hx
      exact spaceCoord_mem 0 l y
    · have h0 := Finsupp.single_eq_of_ne' (b := (1 : ℤ)) (ne_hyperplane_of_specializes hx hQ)
      have h0' := Finsupp.single_eq_of_ne' (b := -((n : ℤ) + 2)) (ne_hyperplane_of_specializes hx hQ)
      rw [spaceToricPair_KΔ_apply, ordAt_one, Fin.sum_univ_succ (n := n + 1), h0, h0']
      simp [h0, ordAt_spaceFun_X]
  · obtain ⟨j, hj⟩ := exists_mem_range_spaceChart k (n + 1) x
    have hj0 : j ≠ 0 := fun h => hx (h ▸ hj)
    set p := j.pred hj0
    have hjp : j = p.succ := (Fin.succ_pred j hj0).symm
    rw [hjp] at hj
    set t : FF (projectiveSpace k (n + 1)) := spaceFun (X p)
    have ht : t ≠ 0 := spaceFun_X_ne_zero p
    have htn : t ^ (n + 2) ≠ 0 := pow_ne_zero _ ht
    have hq0 : ∀ l, spaceQuotCoord k n p l ≠ 0 := fun l => by
      unfold spaceQuotCoord
      split_ifs
      · exact inv_ne_zero ht
      · exact mul_ne_zero (spaceFun_X_ne_zero l) (inv_ne_zero ht)
    refine spaceToricPair_isLogGeneratedAt_of (neg_ne_zero.mpr htn) (spaceQuotCoord k n p) hq0
      (fun l => isHartogsAt_projectiveSpace x _ (hq0 l) fun Q hQ => ordAt_spaceQuotCoord_nonneg hj _ hQ)
      ?_ (fun Q hQ => ?_)
    · change spaceChartForm k (n + 1) 0 = _ • spaceWedge k (n + 1) (spaceQuotCoord k n p)
      rw [spaceWedge_spaceQuotCoord, smul_smul, neg_mul_neg, mul_inv_cancel₀ htn, one_smul]
    · have hp := Finsupp.single_eq_of_ne' (b := (1 : ℤ)) (ne_hyperplane_of_specializes hj hQ)
      have hq : ∀ l, ordAt (spaceQuotCoord k n p l) Q = Finsupp.single (hyperplane k n l.succ) 1 Q +
          if l = p then Finsupp.single (hyperplane k n 0) 1 Q else 0 :=
        fun l => ordAt_spaceQuotCoord hj l hQ
      have hsum : ∑ l, (ordAt (spaceQuotCoord k n p l) Q : ℝ) =
          ∑ l : Fin (n + 1), ((Finsupp.single (hyperplane k n l.succ) (1 : ℤ) Q : ℤ) : ℝ) +
            ((Finsupp.single (hyperplane k n 0) (1 : ℤ) Q : ℤ) : ℝ) := by
        simp only [hq, Int.cast_add, Int.cast_ite, Int.cast_zero, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hneg : ordAt (-(t ^ (n + 2))) Q = ordAt (t ^ (n + 2)) Q := by
        rw [← neg_one_smul k (t ^ (n + 2)), ordAt_smul (neg_ne_zero.mpr one_ne_zero) htn]
      rw [spaceToricPair_KΔ_apply, hsum, hneg, ← zpow_natCast, ordAt_zpow ht, ordAt_spaceFun_X, hp,
        Fin.sum_univ_succ (n := n + 1)]
      by_cases h0 : hyperplane k n 0 = Q
      · subst h0
        simp only [Finsupp.single_eq_same]
        push_cast
        ring
      · simp only [Finsupp.single_eq_of_ne' h0]
        push_cast
        all_goals ring

/-- The pair `(ℙⁿ⁺¹, H₀ + ... + Hₙ₊₁)` is lc. -/
theorem spaceToricPair_isLc : IsLc (spaceToricPair k n) :=
  (spaceToricPair k n).isLc_of_logGeneratedAt spaceToricPair_Δ_le_one spaceToricPair_isLogGeneratedAt
    isHartogsAt_projectiveSpace

end Toric

/-! ## S14 and S17 -/

section SurfaceThreefold

variable (k)

/-- F2 for S14: the model `(ℙ², H₀ + H₁ + H₂)` has dimension 2, it is lc, and `K + Δ` is nef and semiample. -/
theorem spaceToricModel_surfaceAbundance [CharZero k] :
    (spaceToricModel k 1).X.dim = 2 ∧ IsLc (spaceToricModel k 1).P ∧
      IsNef (spaceToricModel k 1).I (spaceToricModel k 1).P.KΔ ∧
        IsSemiample (spaceToricModel k 1).P.KΔ :=
  ⟨projectiveSpace_dim k 2, spaceToricPair_isLc, spaceToricModel_isNef, spaceToricPair_isSemiample⟩

/-- F3 for S14: S14 is S40 in dimension 2. -/
theorem surfaceAbundance_iff [IsAlgClosed k] [CharZero k] : SurfaceAbundance k ↔ Abundance k 2 :=
  Iff.rfl

/-- F2 for S17: the model `(ℙ³, H₀ + ... + H₃)` has dimension 3, it is lc, its boundary has rational coefficients, and `K + Δ` is nef and semiample. -/
theorem spaceToricModel_threefoldAbundance [CharZero k] :
    (spaceToricModel k 2).X.dim = 3 ∧ IsLc (spaceToricModel k 2).P ∧
      (spaceToricModel k 2).P.IsRationalBoundary ∧
        IsNef (spaceToricModel k 2).I (spaceToricModel k 2).P.KΔ ∧
          IsSemiample (spaceToricModel k 2).P.KΔ :=
  ⟨projectiveSpace_dim k 3, spaceToricPair_isLc, spaceToricPair_isRationalBoundary, spaceToricModel_isNef,
    spaceToricPair_isSemiample⟩

/-- F3 for S17: S40 in dimension 3 implies S17, which adds the hypothesis that the boundary has rational coefficients. -/
theorem threefoldAbundance_of_abundance [IsAlgClosed k] [CharZero k] (h : Abundance k 3) :
    ThreefoldAbundance k :=
  fun A hd hlc _ hnef => h A hd hlc hnef

end SurfaceThreefold

/-! ## S43 -/

section NuZero

/-- A pseudo-effective divisor `D` with `⌊m D⌋ = 0` for each `m` has numerical dimension `0`. For `κ > 0`, an ample `A` and `c > 0`, the bound `c m^κ ≤ h⁰(⌊m D⌋ + A) = h⁰(A)` fails for each large `m`. -/
theorem numericalDim_eq_zero_of_roundDown {X : NormalVariety k} {D : Divisor ℝ X}
    (hD : IsPseudoEffective D) (h : ∀ m : ℕ, D.roundDown m = 0) : numericalDim D = 0 := by
  have hS : sSup {κ : ℕ | ∃ A : Divisor ℤ X, IsRelAmple A X.str ∧ ∃ c : ℝ, 0 < c ∧
      ∃ᶠ m : ℕ in atTop, c * (m : ℝ) ^ κ ≤ h0 (D.roundDown m + A)} = 0 := by
    refine Nat.le_zero.mp (csSup_le' (mem_upperBounds.mpr fun κ hκ => ?_))
    obtain ⟨A, -, c, hc, hfreq⟩ := hκ
    by_contra hpos
    have hκ1 : κ ≠ 0 := by omega
    have hev : ∀ᶠ m : ℕ in atTop, (h0 A : ℝ) < c * (m : ℝ) ^ κ := by
      refine eventually_atTop.mpr ⟨⌈(h0 A : ℝ) / c⌉₊ + 1, fun m hm => ?_⟩
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hceil := Nat.le_ceil ((h0 A : ℝ) / c)
      have hmc : ((⌈(h0 A : ℝ) / c⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
      push_cast at hmc
      have hlt : (h0 A : ℝ) / c < m := by linarith
      rw [div_lt_iff₀ hc] at hlt
      have hpow := mul_le_mul_of_nonneg_left (le_self_pow₀ hm1 hκ1) hc.le
      linarith
    obtain ⟨m, hm, hm'⟩ := (hfreq.and_eventually hev).exists
    rw [h m, zero_add] at hm
    linarith
  rw [numericalDim, if_neg (not_not.mpr hD), hS]
  all_goals first | rfl | simp

variable (k)

/-- F2 for S43: on the point, `K = 0` is lc, nef, of numerical dimension `0`, and semiample. -/
theorem pointModel_abundanceNuZero :
    IsLc (pointModel k).P ∧ IsNef (pointModel k).I (pointModel k).P.KΔ ∧
      numericalDim (pointModel k).P.KΔ = 0 ∧ IsSemiample (pointModel k).P.KΔ :=
  ⟨pointPair_isLc k, fun C => isEmptyElim (α := Curve (pointVariety k)) C,
    numericalDim_eq_zero_of_roundDown (X := pointVariety k) (pointPair_isPseudoEffective k)
      fun _ => Subsingleton.elim _ _,
    0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, rLinEquiv_of_isEmpty (X := pointVariety k) _ _⟩

/-- F3 for S43: S40 in each dimension implies S43, which adds the hypothesis `ν(K + Δ) = 0`. -/
theorem abundanceNuZero_of_abundance [IsAlgClosed k] [CharZero k] (h : ∀ n, Abundance k n) :
    AbundanceNuZero k :=
  fun A hlc hnef _ => h A.X.dim A rfl hlc hnef

/-- F4 for S43: `K_{ℙ¹}` is not pseudo-effective, so its numerical dimension is `⊥`, not `0`. -/
theorem projectiveLinePair_numericalDim [IsAlgClosed k] :
    numericalDim (projectiveLinePair k).KΔ = ⊥ :=
  numericalDim_of_not_isPseudoEffective (projectiveLinePair_not_isPseudoEffective k)

end NuZero

/-! ## S45 -/

section Generalized

/-- The `ℝ`-divisor of the integral divisor `0` is `0`. -/
theorem toReal_zero_divisor {X : NormalVariety k} : Divisor.toReal (0 : Divisor ℤ X) = 0 :=
  Finsupp.mapRange_zero

/-- Numerically equivalent divisors of `ℙ¹` have the same degree: the degree is the intersection number with the only curve. -/
theorem curveDegree_eq_of_numEquiv {D D' : Divisor ℝ (projectiveLine k)}
    (h : NumEquiv (intersectionDataProjectiveLine k) D D') :
    curveDegree (hη := height_genericPoint_projectiveLine) D =
      curveDegree (hη := height_genericPoint_projectiveLine) D' := by
  have h1 := h.2.2 default
  rwa [intersectionDataProjectiveLine_dot, intersectionDataProjectiveLine_dot] at h1

variable (k)

/-- The boundary `⅘ [∞] + ⅘ [0] + ⅘ [1]` has rational coefficients. -/
theorem threePointPair_isRationalBoundary : (threePointPair k).IsRationalBoundary := fun Q => by
  classical
  refine ⟨(Finsupp.single (infinity k) (4 / 5 : ℚ) + Finsupp.single (p1Point 0) (4 / 5) +
    Finsupp.single (p1Point 1) (4 / 5) : Divisor ℚ (projectiveLine k)) Q, ?_⟩
  simp only [threePointPair, threePointBoundary, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- `K + Δ` of the pair `(ℙ¹, ⅘ [∞] + ⅘ [0] + ⅘ [1])` has degree `⅖`. -/
theorem curveDegree_threePointPair_KΔ [IsAlgClosed k] :
    curveDegree (hη := height_genericPoint_projectiveLine) (threePointPair k).KΔ = 2 / 5 := by
  have h : RLinEquiv (threePointPair k).KΔ
      ((2 / 5 : ℝ) • Divisor.toReal (Finsupp.single (infinity k) (1 : ℤ))) := by
    rw [RLinEquiv, threePointPair_KΔ_sub]
    exact threePointDiff_mem_span k
  rw [h.curveDegree_eq, curveDegree_smul, curveDegree_toReal, curveDegree_single_projectiveLine]
  norm_num

/-- The divisor `0` of `ℙ¹` is nef. -/
theorem isNef_toReal_zero_projectiveLine :
    IsNef (intersectionDataProjectiveLine k) (Divisor.toReal (0 : Divisor ℤ (projectiveLine k))) :=
  fun C => by
    rw [intersectionDataProjectiveLine_dot, toReal_zero_divisor]
    simp [curveDegree]

/-- On `(ℙ¹, ⅘ [∞] + ⅘ [0] + ⅘ [1])`, `K + Δ + 0` is numerically equivalent to `⅖ [∞]`. -/
theorem threePointPair_numEquiv [IsAlgClosed k] :
    NumEquiv (intersectionDataProjectiveLine k)
      ((threePointPair k).KΔ + Divisor.toReal (0 : Divisor ℤ (projectiveLine k)))
      (Divisor.ratToReal (Finsupp.single (infinity k) (2 / 5 : ℚ))) := by
  refine ⟨isRCartier_projectiveLine _, isRCartier_projectiveLine _, fun C => ?_⟩
  rw [intersectionDataProjectiveLine_dot, intersectionDataProjectiveLine_dot, toReal_zero_divisor, add_zero,
    curveDegree_threePointPair_KΔ, Divisor.ratToReal, Finsupp.mapRange_single,
    curveDegree_single_projectiveLine]
  norm_num

/-- `5 · ⅖ [∞] = 2 [∞]` as `ℝ`-divisors of `ℙ¹`. -/
theorem threePoint_free_multiple :
    ((5 : ℕ) : ℝ) • Divisor.ratToReal (Finsupp.single (infinity k) (2 / 5 : ℚ)) =
      Divisor.toReal (((2 : ℕ) : ℤ) • Finsupp.single (infinity k) (1 : ℤ) :
        Divisor ℤ (projectiveLine k)) := by
  classical
  ext Q
  by_cases h : infinity k = Q <;>
    simp [Divisor.ratToReal, Divisor.toReal, Finsupp.single_apply, h] <;> norm_num

/-- F2 for S45: the model `(ℙ¹, ⅘ [∞] + ⅘ [0] + ⅘ [1])` with `L = 0` meets the hypotheses of S45, and the conclusion holds with `M = ⅖ [∞]` and `m = 5`, since `5 M = 2 [∞]` is free. -/
theorem threePointModel_generalizedAbundance [IsAlgClosed k] :
    (threePointModel k).X.dim = 1 ∧ IsKlt (threePointModel k).P ∧
      (threePointModel k).P.IsRationalBoundary ∧ IsPseudoEffective (threePointModel k).P.KΔ ∧
      IsCartier (0 : Divisor ℤ (threePointModel k).X) ∧
      IsNef (threePointModel k).I (Divisor.toReal (0 : Divisor ℤ (threePointModel k).X)) ∧
      IsNef (threePointModel k).I
        ((threePointModel k).P.KΔ + Divisor.toReal (0 : Divisor ℤ (threePointModel k).X)) ∧
      ∃ (M : Divisor ℚ (threePointModel k).X) (m : ℕ) (E : Divisor ℤ (threePointModel k).X), 0 < m ∧
        IsFree E ∧ (m : ℝ) • M.ratToReal = E.toReal ∧
        NumEquiv (threePointModel k).I
          ((threePointModel k).P.KΔ + Divisor.toReal (0 : Divisor ℤ (threePointModel k).X))
          M.ratToReal := by
  classical
  refine ⟨projectiveLine_dim k, threePointPair_isKlt, threePointPair_isRationalBoundary k,
    threePointPair_isPseudoEffective k, isCartier_projectiveLine 0, isNef_toReal_zero_projectiveLine k,
    ?_, Finsupp.single (infinity k) (2 / 5), 5, ((2 : ℕ) : ℤ) • Finsupp.single (infinity k) 1,
    by norm_num, isFree_nsmul_infinity 2, ?_, threePointPair_numEquiv k⟩
  · change IsNef (intersectionDataProjectiveLine k)
      ((threePointPair k).KΔ + Divisor.toReal (0 : Divisor ℤ (projectiveLine k)))
    rw [toReal_zero_divisor, add_zero]
    exact threePointModel_isNef_KΔ k
  · exact threePoint_free_multiple k

/-- S45 with an integral free divisor `E` numerically equivalent to `K + Δ + L`, in place of a `ℚ`-divisor `M` with a free multiple. -/
def GeneralizedAbundanceIntegral [IsAlgClosed k] [CharZero k] (n : ℕ) : Prop :=
  ∀ A : PairModel k, A.X.dim = n → IsKlt A.P → A.P.IsRationalBoundary →
    IsPseudoEffective A.P.KΔ → ∀ L : Divisor ℤ A.X, IsCartier L → IsNef A.I L.toReal →
      IsNef A.I (A.P.KΔ + L.toReal) →
        ∃ E : Divisor ℤ A.X, IsFree E ∧ NumEquiv A.I (A.P.KΔ + L.toReal) E.toReal

/-- On `(ℙ¹, ⅘ [∞] + ⅘ [0] + ⅘ [1])`, `K + Δ` has degree `⅖`, so it is not numerically equivalent to an integral divisor. -/
theorem not_numEquiv_threePointPair_toReal [IsAlgClosed k] (E : Divisor ℤ (projectiveLine k)) :
    ¬ NumEquiv (intersectionDataProjectiveLine k)
      ((threePointPair k).KΔ + Divisor.toReal (0 : Divisor ℤ (projectiveLine k))) E.toReal := by
  intro hE
  have h1 := curveDegree_eq_of_numEquiv hE
  rw [toReal_zero_divisor, add_zero, curveDegree_threePointPair_KΔ, curveDegree_toReal] at h1
  have h2 : ((5 * curveDegree (hη := height_genericPoint_projectiveLine) E : ℤ) : ℝ) = 2 := by
    push_cast
    linarith
  have h3 : 5 * curveDegree (hη := height_genericPoint_projectiveLine) E = 2 := by
    exact_mod_cast h2
  omega

/-- F3 for S45: the variant with an integral free divisor is false in dimension one. On `(ℙ¹, ⅘ [∞] + ⅘ [0] + ⅘ [1])` with `L = 0`, the degree of `K + Δ` is `⅖`, which is not the degree of an integral divisor. -/
theorem not_generalizedAbundanceIntegral [IsAlgClosed k] [CharZero k] :
    ¬ GeneralizedAbundanceIntegral k 1 := fun h => by
  obtain ⟨-, hklt, hrat, hpsef, hL, hnefL, hnef, -⟩ := threePointModel_generalizedAbundance k
  obtain ⟨E, -, hE⟩ := h (threePointModel k) (projectiveLine_dim k) hklt hrat hpsef 0 hL hnefL hnef
  exact not_numEquiv_threePointPair_toReal k E hE

/-- F4 for S45: the conclusion of S45 fails on `(ℙ¹, 0)` with `L = 0`. A free divisor has a degree at least zero, so `M` has a degree at least zero, and `K` has degree `-2`. The hypothesis that `K + Δ` is pseudo-effective fails there (`projectiveLinePair_not_isPseudoEffective`). -/
theorem not_generalizedAbundance_conclusion_projectiveLine [IsAlgClosed k] :
    ¬ ∃ (M : Divisor ℚ (projectiveLine k)) (m : ℕ) (E : Divisor ℤ (projectiveLine k)), 0 < m ∧
      IsFree E ∧ (m : ℝ) • M.ratToReal = E.toReal ∧
      NumEquiv (intersectionDataProjectiveLine k)
        ((projectiveLinePair k).KΔ + Divisor.toReal (0 : Divisor ℤ (projectiveLine k))) M.ratToReal := by
  rintro ⟨M, m, E, hm, hE, hME, hnum⟩
  have h1 := curveDegree_eq_of_numEquiv hnum
  rw [toReal_zero_divisor, add_zero, curveDegree_projectiveLinePair_KΔ] at h1
  have h2 : curveDegree (hη := height_genericPoint_projectiveLine) ((m : ℝ) • M.ratToReal) =
      curveDegree (hη := height_genericPoint_projectiveLine) E.toReal := by
    rw [hME]
  rw [curveDegree_smul, curveDegree_toReal, ← h1] at h2
  have h3 : (0 : ℝ) ≤ (curveDegree (hη := height_genericPoint_projectiveLine) E : ℤ) := by
    exact_mod_cast curveDegree_nonneg_of_isFree hE
  have h4 : (0 : ℝ) < m := by exact_mod_cast hm
  linarith

end Generalized

end MinimalModel

end
