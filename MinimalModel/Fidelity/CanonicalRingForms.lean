/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.CanonicalRing

/-!
# Fidelity check F2 for S32 for each canonical divisor of the projective space

This file completes the check F2 of spec 06.3 for S32 (`FiniteGenerationCanonical`) on `ℙⁿ⁺¹` and on `ℙ²`. The file `MinimalModel/Fidelity/CanonicalRing.lean` shows that the canonical ring of the standard canonical divisor `K = -(n + 2) H` is `k`. The conclusion of S32 is about each canonical divisor `K'`, that is the divisor of each nonzero top form `ω'`. This file shows that the canonical ring of each `K'` is `k` too.

* The one-forms `dT₀, ..., dTₙ₋₁` of the chart `0` span the Kähler differentials of `k(ℙⁿ)` over `k(ℙⁿ)` (`span_D_spaceCoord`). Each element of `k(ℙⁿ)` is a quotient of two polynomials in the `Tₗ`, and the Leibniz rule writes its differential in terms of the `dTₗ`.
* So the top forms of `ℙⁿ` are a line over `k(ℙⁿ)`: each top form is `g • ω₀` for a fixed nonzero top form `ω₀` (`exists_eq_smul_of_ne_zero`). This uses that the `n`-fold wedges of a spanning family span the `n`-th exterior power (`exteriorPower.ιMulti_family_span_of_span`).
* The divisor of the form `g • ω` is the divisor of `ω` plus the divisor of `g` (`IsDivOfForm.eq_add_ordAt`). So each canonical divisor of `ℙⁿ⁺¹` is `K + div g` for a nonzero rational function `g` (`exists_canonicalDivisor_eq`).
* A section `φ` of `m (K + div g)` gives the section `gᵐ φ` of `m K`. So for `m ≥ 1` the divisor `m K'` has no section (`sections_canonicalDivisor_eq_bot`), and the canonical ring of `K'` is `k` (`canonicalRing_eq_bot`).
* F2 for S32: `ℙⁿ⁺¹` and `ℙ²` are smooth and projective, and the canonical ring of each of their canonical divisors is finitely generated (`projectiveSpace_finiteGenerationCanonical` and `projectivePlane_finiteGenerationCanonical`). This is still the degenerate case where the ring is `k`.
-/

universe u

open AlgebraicGeometry MvPolynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {n : ℕ}

/-! ## The top forms of `ℙⁿ` are a line -/

section Forms

/-- The one-forms `dT₀, ..., dTₙ₋₁` of the chart `0` span the Kähler differentials of `k(ℙⁿ)` over `k(ℙⁿ)`. -/
theorem span_D_spaceCoord :
    Submodule.span (FF (projectiveSpace k n))
      (Set.range fun l => KaehlerDifferential.D k (FF (projectiveSpace k n)) (spaceCoord k n 0 l)) =
      ⊤ := by
  set S := Submodule.span (FF (projectiveSpace k n))
    (Set.range fun l => KaehlerDifferential.D k (FF (projectiveSpace k n)) (spaceCoord k n 0 l))
  let D := KaehlerDifferential.D k (FF (projectiveSpace k n))
  let ψ : SpaceRing k n → FF (projectiveSpace k n) := fun a =>
    (spaceChartEquiv k n 0).symm (algebraMap (SpaceRing k n) (FF (affineSpace k n)) a)
  have hpoly : ∀ a, D (ψ a) ∈ S := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
      have hc : ψ (C c) = algebraMap k _ c := by
        simp only [ψ]
        rw [RingEquiv.symm_apply_eq, spaceChartEquiv_algebraMap, ← MvPolynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply]
      rw [hc, Derivation.map_algebraMap]
      exact S.zero_mem
    | add p q hp hq =>
      have hpq : ψ (p + q) = ψ p + ψ q := by simp only [ψ, map_add]
      rw [hpq, map_add]
      exact S.add_mem hp hq
    | mul_X p l hp =>
      have hpl : ψ (p * X l) = ψ p * spaceCoord k n 0 l := by simp only [ψ, map_mul, spaceCoord]
      rw [hpl, Derivation.leibniz]
      exact S.add_mem (S.smul_mem _ (Submodule.subset_span ⟨l, rfl⟩)) (S.smul_mem _ hp)
  refine eq_top_iff.mpr ?_
  rw [← KaehlerDifferential.span_range_derivation k (FF (projectiveSpace k n)), Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  obtain ⟨a, b, -, hab⟩ :=
    IsFractionRing.div_surjective (A := SpaceRing k n) (spaceChartEquiv k n 0 x)
  have hx : x = ψ a * (ψ b)⁻¹ := by
    rw [← div_eq_mul_inv]
    simp only [ψ]
    rw [← map_div₀, hab, RingEquiv.symm_apply_apply]
  change D x ∈ S
  rw [hx, Derivation.leibniz, Derivation.leibniz_inv]
  exact S.add_mem (S.smul_mem _ (S.smul_mem _ (hpoly b))) (S.smul_mem _ (hpoly a))

/-- The top forms of `ℙⁿ` are a line over `k(ℙⁿ)`: each top form is a multiple of a fixed nonzero top form `ω₀`. -/
theorem exists_eq_smul_of_ne_zero {ω₀ : TopForm (projectiveSpace k n)} (h₀ : ω₀ ≠ 0)
    (ω : TopForm (projectiveSpace k n)) : ∃ g : FF (projectiveSpace k n), ω = g • ω₀ := by
  let v : Fin (projectiveSpace k n).dim → KaehlerDifferential k (FF (projectiveSpace k n)) :=
    fun i => KaehlerDifferential.D k _ (spaceCoord k n 0 (spaceIndex i))
  have hv : Submodule.span (FF (projectiveSpace k n)) (Set.range v) = ⊤ := by
    rw [← span_D_spaceCoord (k := k) (n := n)]
    congr 1
    exact (spaceIndex (k := k) (n := n)).surjective.range_comp
      fun l => KaehlerDifferential.D k (FF (projectiveSpace k n)) (spaceCoord k n 0 l)
  have htop := exteriorPower.ιMulti_family_span_of_span (FF (projectiveSpace k n))
    (n := (projectiveSpace k n).dim) hv
  let s₀ : Set.powersetCard (Fin (projectiveSpace k n).dim) (projectiveSpace k n).dim :=
    ⟨Finset.univ, Set.powersetCard.mem_iff.mpr (by simp)⟩
  have hline : ∀ ω : TopForm (projectiveSpace k n),
      ∃ c : FF (projectiveSpace k n), c • exteriorPower.ιMulti_family _ _ v s₀ = ω := by
    intro ω
    have hω : ω ∈ Submodule.span (FF (projectiveSpace k n))
        (Set.range (exteriorPower.ιMulti_family (FF (projectiveSpace k n))
          (projectiveSpace k n).dim v)) := by
      rw [htop]
      exact Submodule.mem_top
    have hsub : Set.range (exteriorPower.ιMulti_family (FF (projectiveSpace k n))
        (projectiveSpace k n).dim v) ⊆ {exteriorPower.ιMulti_family _ _ v s₀} := by
      rintro _ ⟨s, rfl⟩
      rw [Set.mem_singleton_iff]
      congr 1
      exact Set.powersetCard.eq_iff_subset.mpr (Finset.subset_univ _)
    exact Submodule.mem_span_singleton.mp (Submodule.span_mono hsub hω)
  obtain ⟨c, hc⟩ := hline ω₀
  obtain ⟨c', hc'⟩ := hline ω
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact h₀ hc.symm
  refine ⟨c' / c, ?_⟩
  rw [← hc, ← hc', smul_smul, div_mul_cancel₀ _ hc0]

end Forms

/-! ## The divisor of a multiple of a form -/

/-- The divisor of the form `g • ω` is the divisor of `ω` plus the divisor of `g`. Write the coefficients at `P` through the powers of a uniformizer `π` at `P`: the form `πᵐ • (g • ω)` is regular at `P` exactly when `-D' P ≤ m`, and exactly when `-D P ≤ m + ord_P g`. -/
theorem IsDivOfForm.eq_add_ordAt {X : NormalVariety k} {D D' : Divisor ℤ X} {ω : TopForm X}
    {g : FF X} (hD : IsDivOfForm D ω) (hD' : IsDivOfForm D' (g • ω)) (hg : g ≠ 0)
    (P : PrimeDivisor X) : D' P = D P + ordAt g P := by
  obtain ⟨π, hπ⟩ := exists_primeValuation_eq P
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hord : ordAt π P = 1 := by
    have h1 := (primeValuation_eq P hπ0).symm.trans hπ
    rw [WithZero.exp_inj, neg_inj] at h1
    exact h1
  have key : ∀ m : ℤ, (-D' P ≤ m ↔ -D P ≤ m + ordAt g P) := fun m => by
    have h1 := hD'.2 P (π ^ m) (zpow_ne_zero m hπ0)
    rw [smul_smul, hD.2 P _ (mul_ne_zero (zpow_ne_zero m hπ0) hg),
      ordAt_mul (zpow_ne_zero m hπ0) hg, ordAt_zpow hπ0, hord, mul_one] at h1
    exact h1.symm
  have h1 := (key (-D' P)).mp le_rfl
  have h2 := (key (-D P - ordAt g P)).mpr (by omega)
  omega

/-! ## The canonical ring of each canonical divisor of `ℙⁿ⁺¹` -/

/-- Each canonical divisor of `ℙⁿ⁺¹` is `K + div g` for a nonzero rational function `g`, where `K = -(n + 2) H` is the standard canonical divisor. -/
theorem exists_canonicalDivisor_eq (K : CanonicalDivisor (projectiveSpace k (n + 1))) :
    ∃ g : FF (projectiveSpace k (n + 1)), g ≠ 0 ∧
      ∀ P, K.K P = (projectiveSpaceCanonical k n).K P + ordAt g P := by
  obtain ⟨g, hg⟩ := exists_eq_smul_of_ne_zero (projectiveSpaceCanonical k n).isDiv.1 K.ω
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hg
    exact K.isDiv.1 hg
  have hK := K.isDiv
  rw [hg] at hK
  exact ⟨g, hg0, (projectiveSpaceCanonical k n).isDiv.eq_add_ordAt hK hg0⟩

/-- For `m ≥ 1`, the divisor `m K'` of `ℙⁿ⁺¹` has no section, for each canonical divisor `K'`. Write `K' = K + div g`. A section `φ` of `m K'` gives the section `gᵐ φ` of `m K`, and `m K` has no section. -/
theorem sections_canonicalDivisor_eq_bot (K : CanonicalDivisor (projectiveSpace k (n + 1)))
    {m : ℕ} (hm : m ≠ 0) : sections ((m : ℤ) • K.K) = ⊥ := by
  obtain ⟨g, hg, hK⟩ := exists_canonicalDivisor_eq K
  rw [sections, Submodule.span_eq_bot]
  rintro φ ⟨hφ, h⟩
  exfalso
  have hgm : g ^ m ≠ 0 := pow_ne_zero m hg
  have hgφ : g ^ m * φ ≠ 0 := mul_ne_zero hgm hφ
  have hmem : g ^ m * φ ∈ sections ((m : ℤ) • (projectiveSpaceCanonical k n).K) := by
    refine Submodule.subset_span ⟨hgφ, fun P => ?_⟩
    have h1 := h P
    rw [Finsupp.smul_apply, smul_eq_mul, hK P, mul_add] at h1
    rw [Finsupp.smul_apply, smul_eq_mul, ordAt_mul hgm hφ, ← zpow_natCast, ordAt_zpow hg]
    linarith
  rw [sections_projectiveSpaceCanonical_eq_bot hm, Submodule.mem_bot] at hmem
  exact hgφ hmem

/-- The canonical ring of each canonical divisor of `ℙⁿ⁺¹` is `k`. -/
theorem canonicalRing_eq_bot (K : CanonicalDivisor (projectiveSpace k (n + 1))) :
    canonicalRing K = ⊥ := by
  refine eq_bot_iff.mpr (Algebra.adjoin_le ?_)
  rintro p ⟨m, φ, hφ, rfl⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : ((0 : ℕ) : ℤ) • K.K = ((0 : ℕ) : ℤ) • (projectiveSpaceCanonical k n).K := by simp
    rw [h0] at hφ
    obtain ⟨c, rfl⟩ := exists_eq_algebraMap_of_mem_sections_zero hφ
    exact Algebra.mem_bot.mpr ⟨c, by rw [Polynomial.algebraMap_apply, Polynomial.monomial_zero_left]⟩
  · rw [sections_canonicalDivisor_eq_bot K hm.ne', Submodule.mem_bot] at hφ
    rw [hφ, Polynomial.monomial_zero_right]
    exact Subalgebra.zero_mem _

/-- F2 for S32, for each canonical divisor of `ℙⁿ⁺¹`. The projective space `ℙⁿ⁺¹` is smooth and projective, and the canonical ring of each of its canonical divisors is finitely generated. This is the degenerate case where the ring is `k`. -/
theorem projectiveSpace_finiteGenerationCanonical :
    (projectiveSpace k (n + 1)).IsSmooth ∧ IsProjective (projectiveSpace k (n + 1)) ∧
      ∀ K : CanonicalDivisor (projectiveSpace k (n + 1)), (canonicalRing K).FG :=
  ⟨isSmooth_projectiveSpace k (n + 1), isProjective_projectiveSpace, fun K => by
    rw [canonicalRing_eq_bot K]
    exact Subalgebra.fg_bot⟩

/-- F2 for S32 on `ℙ²`, for each canonical divisor. The projective plane is smooth and projective, and the canonical ring of each of its canonical divisors is finitely generated: it is `k`. This is the instance of S32 for `X = ℙ²`, with each `K` that the conclusion `∀ K` of S32 asks for. -/
theorem projectivePlane_finiteGenerationCanonical :
    (projectivePlane k).IsSmooth ∧ IsProjective (projectivePlane k) ∧
      ∀ K : CanonicalDivisor (projectivePlane k), (canonicalRing K).FG :=
  ⟨isSmooth_projectivePlane k, isProjective_projectivePlane, fun K => by
    rw [show canonicalRing K = ⊥ from canonicalRing_eq_bot (n := 1) K]
    exact Subalgebra.fg_bot⟩

end MinimalModel
