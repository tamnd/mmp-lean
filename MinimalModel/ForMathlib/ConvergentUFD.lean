/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import MinimalModel.ForMathlib.NoetherNormalization

/-!
# The convergent power series are a unique factorization domain

Let `𝕜` be an infinite normed field, for example `ℂ`, and `σ` a finite type. This file proves that `ConvergentPowerSeries σ 𝕜` is a unique factorization domain (`ConvergentPowerSeries.uniqueFactorizationMonoid`). So it is integrally closed, by Mathlib's `UniqueFactorizationMonoid.instIsIntegrallyClosed`. For `𝕜 = ℂ`, this is the classical fact that the ring of germs of holomorphic functions at a point of `ℂⁿ` is factorial. It is the second step to the irreducible components of analytic germs, after Noether normalization, and the global map from Cartier divisors to Weil divisors needs it.

The proof is the induction on the number of variables, with Weierstrass preparation and Gauss's lemma.

1. The polynomials in `w = X none` over `ConvergentPowerSeries τ 𝕜` map to `ConvergentPowerSeries (Option τ) 𝕜` by `evalOption`, which is injective (`ConvergentPowerSeries.evalOption_injective`). A Weierstrass polynomial, a polynomial `P` that is distinguished at the maximal ideal in Mathlib's sense (`Polynomial.IsDistinguishedAt`), goes to a series regular in `w` of order the degree of `P`.
2. Weierstrass preparation says that a series regular in `w` is a unit times `evalOption P` for a Weierstrass polynomial `P` (`ConvergentPowerSeries.exists_isDistinguishedAt_evalOption`). Weierstrass division by `evalOption P` shows that `P` divides `G` when `evalOption P` divides `evalOption G` (`ConvergentPowerSeries.dvd_of_evalOption_dvd`).
3. Modulo the maximal ideal, a Weierstrass polynomial is `X ^ d`, so its factors whose images under `evalOption` are units are units. Hence `P` is irreducible when `evalOption P` is (`ConvergentPowerSeries.irreducible_of_irreducible_evalOption`). If the series in `τ` form a UFD, then so do the polynomials over them, so `P` is prime, and division by `evalOption P` shows that `evalOption P` is prime too (`ConvergentPowerSeries.prime_of_irreducible_of_isRegularOfOrder`).
4. A shear makes each nonzero series regular in `w`, so each irreducible series in the variables `Option τ` is prime (`ConvergentPowerSeries.prime_of_irreducible_option`). With no variables, the ring is a field. The noetherian ring `ConvergentPowerSeries σ 𝕜` has the ascending chain condition on principal ideals, so it is a UFD.

The file also shows that a series with no constant term and a nonzero linear term is irreducible (`ConvergentPowerSeries.irreducible_of_coeff_single_ne_zero`), so prime.

These general facts are not in Mathlib. They can go upstream with the convergent power series.
-/

open MvPowerSeries

noncomputable section

namespace ConvergentPowerSeries

variable {σ τ 𝕜 : Type*} [Fintype σ] [Fintype τ] [NormedField 𝕜]

/-- The convergent power series are a domain, as a subring of the formal power series. -/
instance : IsDomain (ConvergentPowerSeries σ 𝕜) :=
  have : IsDomain (MvPowerSeries σ 𝕜) := NoZeroDivisors.to_isDomain _
  inferInstance

section EvalOption

/-- The coefficients of `evalOption P`: the coefficient of `z ^ n * w ^ k` is the coefficient of
`z ^ n` in the coefficient of `w ^ k` of `P`. -/
theorem coeff_evalOption (P : Polynomial (ConvergentPowerSeries τ 𝕜)) (m : Option τ →₀ ℕ) :
    coeff m (evalOption P : MvPowerSeries (Option τ) 𝕜) =
      coeff m.some (P.coeff (m none) : MvPowerSeries τ 𝕜) := by
  classical
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, Subalgebra.coe_add, map_add, hP, hQ, Polynomial.coeff_add, Subalgebra.coe_add,
      map_add]
  | monomial k a =>
    have hev : (evalOption (Polynomial.monomial k a) : MvPowerSeries (Option τ) 𝕜) =
        MvPowerSeries.rename (Function.Embedding.some : τ ↪ Option τ) (a : MvPowerSeries τ 𝕜) *
          monomial (Finsupp.single none k) 1 := by
      simp [evalOption, Polynomial.eval₂_monomial, X_pow_eq, coe_X]
    rw [hev, coeff_mul_monomial, Polynomial.coeff_monomial, mul_one]
    have hsome : (m - Finsupp.single none k).some = m.some := by
      ext a
      simp [Finsupp.some_apply]
    by_cases hk : k = m none
    · subst hk
      simp only [show Finsupp.single none (m none) ≤ m by simp [Finsupp.single_le_iff],
        ↓reduceIte]
      have he : m - Finsupp.single none (m none) =
          Finsupp.embDomain (Function.Embedding.some : τ ↪ Option τ)
            (m - Finsupp.single none (m none)).some := by
        ext o
        cases o with
        | none =>
          rw [Finsupp.embDomain_of_notMem_range _ _ _ (by simp)]
          simp
        | some a =>
          rw [show (some a : Option τ) = (Function.Embedding.some : τ ↪ Option τ) a from rfl,
            Finsupp.embDomain_apply_self, Finsupp.some_apply]
          rfl
      rw [he, coeff_embDomain_rename, hsome]
    · simp only [hk, ↓reduceIte, ZeroMemClass.coe_zero, map_zero]
      split_ifs with hle
      · rw [coeff_rename_eq_zero]
        rintro ⟨x, hx⟩
        have h0 : (Finsupp.mapDomain (Function.Embedding.some : τ ↪ Option τ) x) none =
            (m - Finsupp.single none k : Option τ →₀ ℕ) none := by rw [hx]
        rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at h0
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same] at h0
        have : k ≤ m none := by simpa [Finsupp.single_le_iff] using hle
        omega
      · rfl

/-- The coefficient of `z ^ n * w ^ k` in `evalOption P` is the coefficient of `z ^ n` in the
coefficient of `w ^ k` of `P`. -/
theorem coeff_evalOption_embDomain_add (P : Polynomial (ConvergentPowerSeries τ 𝕜))
    (n : τ →₀ ℕ) (k : ℕ) :
    coeff (Finsupp.embDomain (Function.Embedding.some : τ ↪ Option τ) n + Finsupp.single none k)
      (evalOption P : MvPowerSeries (Option τ) 𝕜) = coeff n (P.coeff k : MvPowerSeries τ 𝕜) := by
  classical
  rw [coeff_evalOption]
  congr
  · ext a
    rw [Finsupp.some_apply, Finsupp.add_apply,
      show (some a : Option τ) = (Function.Embedding.some : τ ↪ Option τ) a from rfl,
      Finsupp.embDomain_apply_self]
    simp
  · rw [Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ _ (by simp)]
    simp

/-- The evaluation of the polynomials in `w` is injective. -/
theorem evalOption_injective : Function.Injective (evalOption (τ := τ) (𝕜 := 𝕜)) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  ext k : 1
  apply Subtype.ext
  ext n
  rw [← coeff_evalOption_embDomain_add, hP]
  rfl

/-- The coefficient of `w ^ k` in `evalOption P` is the constant coefficient of the coefficient
of `w ^ k` of `P`. -/
theorem coeff_single_evalOption (P : Polynomial (ConvergentPowerSeries τ 𝕜)) (k : ℕ) :
    coeff (Finsupp.single none k) (evalOption P : MvPowerSeries (Option τ) 𝕜) =
      constantCoeff (P.coeff k : MvPowerSeries τ 𝕜) := by
  have h := coeff_evalOption_embDomain_add P 0 k
  rwa [Finsupp.embDomain_zero, zero_add, coeff_zero_eq_constantCoeff_apply] at h

/-- The constant coefficient of `evalOption P` is that of the constant coefficient of `P`. -/
theorem constantCoeff_evalOption (P : Polynomial (ConvergentPowerSeries τ 𝕜)) :
    constantCoeff (evalOption P : MvPowerSeries (Option τ) 𝕜) =
      constantCoeff (P.coeff 0 : MvPowerSeries τ 𝕜) := by
  rw [← coeff_single_evalOption, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply]

/-- If the coefficients of `w ^ k` of `P` vanish for `d ≤ k`, then `evalOption P` has degree
less than `d` in `w`. -/
theorem coeff_evalOption_eq_zero {P : Polynomial (ConvergentPowerSeries τ 𝕜)} {d : ℕ}
    (hP : ∀ k, d ≤ k → P.coeff k = 0) (m : Option τ →₀ ℕ) (hm : d ≤ m none) :
    coeff m (evalOption P : MvPowerSeries (Option τ) 𝕜) = 0 := by
  rw [coeff_evalOption, hP _ hm, ZeroMemClass.coe_zero, map_zero]

/-- If `evalOption P` has degree less than `d` in `w`, then so has `P`. -/
theorem coeff_eq_zero_of_coeff_evalOption {P : Polynomial (ConvergentPowerSeries τ 𝕜)} {d : ℕ}
    (hP : ∀ m : Option τ →₀ ℕ, d ≤ m none → coeff m (evalOption P : MvPowerSeries (Option τ) 𝕜) = 0)
    (k : ℕ) (hk : d ≤ k) : P.coeff k = 0 := by
  apply Subtype.ext
  ext n
  rw [← coeff_evalOption_embDomain_add, hP]
  · rfl
  · rw [Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ _ (by simp)]
    simpa using hk

variable {P : Polynomial (ConvergentPowerSeries τ 𝕜)}

/-- A Weierstrass polynomial, a monic polynomial whose lower coefficients lie in the maximal
ideal, is regular in `w` of order its degree. -/
theorem isRegularOfOrder_evalOption
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal (ConvergentPowerSeries τ 𝕜))) :
    IsRegularOfOrder none P.natDegree (evalOption P : MvPowerSeries (Option τ) 𝕜) := by
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [coeff_single_evalOption]
    exact (mem_maximalIdeal_iff _).mp (hP.mem hk)
  · rw [coeff_single_evalOption, hP.monic.coeff_natDegree, OneMemClass.coe_one, map_one]
    exact one_ne_zero

/-- Division by a Weierstrass polynomial: if `evalOption P` divides `evalOption G`, then `P`
divides `G`. -/
theorem dvd_of_evalOption_dvd
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal (ConvergentPowerSeries τ 𝕜)))
    {G : Polynomial (ConvergentPowerSeries τ 𝕜)} (h : evalOption P ∣ evalOption G) : P ∣ G := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨_, -, huniq⟩ := existsUnique_div (isRegularOfOrder_evalOption hP) (evalOption G)
  have h1 := huniq (c, 0) ⟨fun m _ => rfl, by rw [hc, add_zero, mul_comm]⟩
  have hmod : ∀ k, P.natDegree ≤ k → (G %ₘ P).coeff k = 0 := fun k hk => by
    nontriviality ConvergentPowerSeries τ 𝕜
    refine Polynomial.coeff_eq_zero_of_degree_lt
      ((Polynomial.degree_modByMonic_lt G hP.monic).trans_le ?_)
    rw [Polynomial.degree_eq_natDegree hP.monic.ne_zero]
    exact_mod_cast hk
  have h2 := huniq (evalOption (G /ₘ P), evalOption (G %ₘ P))
    ⟨coeff_evalOption_eq_zero hmod, by
      conv_lhs => rw [← Polynomial.modByMonic_add_div G P]
      rw [map_add, map_mul]
      ring⟩
  have h3 : evalOption (G %ₘ P) = 0 := congrArg Prod.snd (h2.trans h1.symm)
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hP.monic]
  exact evalOption_injective (by rw [h3, map_zero])

/-- **Weierstrass preparation** in terms of polynomials: a series regular of order `d` in `w`
is a unit times `evalOption P` for a Weierstrass polynomial `P` of degree `d`. -/
theorem exists_isDistinguishedAt_evalOption {f : ConvergentPowerSeries (Option τ) 𝕜} {d : ℕ}
    (hf : IsRegularOfOrder none d (f : MvPowerSeries (Option τ) 𝕜)) :
    ∃ u : ConvergentPowerSeries (Option τ) 𝕜, ∃ P : Polynomial (ConvergentPowerSeries τ 𝕜),
      IsUnit u ∧ P.IsDistinguishedAt (IsLocalRing.maximalIdeal (ConvergentPowerSeries τ 𝕜)) ∧
      P.natDegree = d ∧ f = u * evalOption P := by
  classical
  obtain ⟨v, r, hv, hv0, hr, hrd, hr0, hfvr⟩ := hf.exists_weierstrass f.isConvergent
  let v' : ConvergentPowerSeries (Option τ) 𝕜 := ⟨v, hv⟩
  let r' : ConvergentPowerSeries (Option τ) 𝕜 := ⟨r, hr⟩
  obtain ⟨R₀, hR₀⟩ := exists_evalOption_eq d r' hrd
  have hR₀d : ∀ k, d ≤ k → R₀.coeff k = 0 :=
    coeff_eq_zero_of_coeff_evalOption (by rw [hR₀]; exact hrd)
  have hdeg : R₀.degree < d := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    exact hR₀d k (by exact_mod_cast hk)
  have hmon : (Polynomial.X ^ d - R₀).Monic := Polynomial.monic_X_pow_sub hdeg
  have hnat : (Polynomial.X ^ d - R₀).natDegree = d := by
    nontriviality ConvergentPowerSeries τ 𝕜
    refine Polynomial.natDegree_eq_of_degree_eq_some ?_
    rw [Polynomial.degree_sub_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.degree_X_pow]
  refine ⟨v', Polynomial.X ^ d - R₀, (isUnit_iff _).mpr hv0,
    ⟨⟨fun {k} hk => ?_⟩, hmon⟩, hnat, ?_⟩
  · rw [hnat] at hk
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, hk.ne, ↓reduceIte, zero_sub,
      neg_mem_iff]
    rw [mem_maximalIdeal_iff, ← coeff_single_evalOption, hR₀]
    exact hr0 k
  · have hX : evalOption (Polynomial.X : Polynomial (ConvergentPowerSeries τ 𝕜)) = X none := by
      simp [evalOption]
    have hP : evalOption (Polynomial.X ^ d - R₀) = X none ^ d - r' := by
      have : evalOption (Polynomial.X ^ d - R₀) =
          evalOption (Polynomial.X ^ d) - evalOption R₀ := by
        simp only [evalOption, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub]
      rw [this, map_pow, hX, hR₀]
    apply Subtype.ext
    rw [hP, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow, coe_X]
    exact hfvr

/-- A factor of a Weierstrass polynomial `P` whose image under `evalOption` is a unit is a unit:
modulo the maximal ideal, `P` is `X ^ d`. -/
theorem isUnit_of_dvd_of_isUnit_evalOption
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal (ConvergentPowerSeries τ 𝕜)))
    {a : Polynomial (ConvergentPowerSeries τ 𝕜)} (ha : a ∣ P) (hu : IsUnit (evalOption a)) :
    IsUnit a := by
  obtain ⟨b, rfl⟩ := ha
  set M := IsLocalRing.maximalIdeal (ConvergentPowerSeries τ 𝕜)
  have hlc : IsUnit a.leadingCoeff := by
    have h := hP.monic.leadingCoeff
    rw [Polynomial.leadingCoeff_mul] at h
    exact IsUnit.of_mul_eq_one _ h
  have hdvd : a.map (Ideal.Quotient.mk M) ∣ Polynomial.X ^ (a * b).natDegree :=
    ⟨b.map (Ideal.Quotient.mk M), by rw [← hP.map_eq_X_pow, Polynomial.map_mul]⟩
  obtain ⟨i, -, hassoc⟩ :=
    (dvd_prime_pow (Polynomial.prime_X (R := ConvergentPowerSeries τ 𝕜 ⧸ M)) _).mp hdvd
  have h0 : (a.map (Ideal.Quotient.mk M)).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map, Ne, Ideal.Quotient.eq_zero_iff_mem, mem_maximalIdeal_iff,
      ← constantCoeff_evalOption]
    exact (isUnit_iff _).mp hu
  have hi0 : i = 0 := by
    by_contra hne
    obtain ⟨u, hu'⟩ := hassoc.symm
    apply h0
    rw [← hu', Polynomial.coeff_X_pow_mul']
    simp only [show ¬ i ≤ 0 by omega, ↓reduceIte]
  rw [hi0, pow_zero] at hassoc
  have hunit : IsUnit (a.map (Ideal.Quotient.mk M)) := hassoc.isUnit_iff.mpr isUnit_one
  have hdeg : (a.map (Ideal.Quotient.mk M)).natDegree = a.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
      exact fun h => (IsLocalRing.mem_maximalIdeal _).mp h hlc)
  have ha0 : a.natDegree = 0 := by
    rw [← hdeg]
    exact Polynomial.natDegree_eq_zero_of_isUnit hunit
  rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
  rw [Polynomial.leadingCoeff, ha0] at hlc
  exact Polynomial.isUnit_C.mpr hlc

/-- A Weierstrass polynomial whose image under `evalOption` is irreducible is irreducible. -/
theorem irreducible_of_irreducible_evalOption
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal (ConvergentPowerSeries τ 𝕜)))
    (h : Irreducible (evalOption P)) : Irreducible P := by
  refine ⟨fun hu => h.not_isUnit (hu.map _), fun a b hab => ?_⟩
  rcases h.isUnit_or_isUnit (by rw [hab, map_mul]) with ha | hb
  · exact Or.inl (isUnit_of_dvd_of_isUnit_evalOption hP ⟨b, hab⟩ ha)
  · exact Or.inr (isUnit_of_dvd_of_isUnit_evalOption hP ⟨a, by rw [hab, mul_comm]⟩ hb)

end EvalOption

section Factorial

/-- The induction step: if the ring in the variables `τ` is a UFD, then an irreducible series
in the variables `Option τ` that is regular in `w` is prime. -/
theorem prime_of_irreducible_of_isRegularOfOrder
    [UniqueFactorizationMonoid (ConvergentPowerSeries τ 𝕜)]
    {f : ConvergentPowerSeries (Option τ) 𝕜} (hf : Irreducible f) {d : ℕ}
    (hreg : IsRegularOfOrder none d (f : MvPowerSeries (Option τ) 𝕜)) : Prime f := by
  obtain ⟨u, P, hu, hP, -, rfl⟩ := exists_isDistinguishedAt_evalOption hreg
  have hirr : Irreducible (evalOption P) := (irreducible_isUnit_mul hu).mp hf
  have hPp : Prime P :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (irreducible_of_irreducible_evalOption hP hirr)
  have hreg' := isRegularOfOrder_evalOption hP
  have key : Prime (evalOption P) := by
    refine ⟨hirr.ne_zero, hirr.not_isUnit, fun g h hgh => ?_⟩
    obtain ⟨⟨q, r⟩, ⟨hrd, hg⟩, -⟩ := existsUnique_div hreg' g
    obtain ⟨⟨q', r'⟩, ⟨hrd', hh⟩, -⟩ := existsUnique_div hreg' h
    dsimp only at hrd hg hrd' hh
    obtain ⟨G, rfl⟩ := exists_evalOption_eq _ r hrd
    obtain ⟨H, rfl⟩ := exists_evalOption_eq _ r' hrd'
    have hGH : evalOption P ∣ evalOption (G * H) := by
      have : evalOption (G * H) = g * h - evalOption P *
          (q * q' * evalOption P + q * evalOption H + q' * evalOption G) := by
        rw [map_mul, hg, hh]
        ring
      rw [this]
      exact dvd_sub hgh (dvd_mul_right _ _)
    rcases hPp.2.2 G H (dvd_of_evalOption_dvd hP hGH) with hG | hH
    · left
      rw [hg]
      exact dvd_add (dvd_mul_left _ _) (map_dvd evalOption hG)
    · right
      rw [hh]
      exact dvd_add (dvd_mul_left _ _) (map_dvd evalOption hH)
  exact Associated.prime ⟨hu.unit, mul_comm _ _⟩ key

/-- The induction step: if the ring in the variables `τ` is a UFD, then each irreducible series
in the variables `Option τ` is prime. A shear makes it regular in `w`. -/
theorem prime_of_irreducible_option [Infinite 𝕜]
    [UniqueFactorizationMonoid (ConvergentPowerSeries τ 𝕜)]
    {f : ConvergentPowerSeries (Option τ) 𝕜} (hf : Irreducible f) : Prime f := by
  classical
  have hf0 : (f : MvPowerSeries (Option τ) 𝕜) ≠ 0 := fun h => hf.ne_zero (Subtype.ext h)
  obtain ⟨b, -, d, hreg⟩ := exists_isRegularOfOrder_subst_shear none hf0
  let e := (shearEquiv none b).toMulEquiv
  have h1 : Irreducible (e f) := (MulEquiv.irreducible_iff e).mpr hf
  have h2 : Prime (e f) := prime_of_irreducible_of_isRegularOfOrder h1 (d := d) (by
    change IsRegularOfOrder none d ((shearEquiv none b f : ConvergentPowerSeries (Option τ) 𝕜) :
      MvPowerSeries (Option τ) 𝕜)
    rwa [coe_shearEquiv])
  exact (MulEquiv.prime_iff e).mp h2

/-- The induction step for unique factorization. -/
theorem uniqueFactorizationMonoid_option [Infinite 𝕜]
    [UniqueFactorizationMonoid (ConvergentPowerSeries τ 𝕜)] :
    UniqueFactorizationMonoid (ConvergentPowerSeries (Option τ) 𝕜) where
  irreducible_iff_prime := ⟨prime_of_irreducible_option, Prime.irreducible⟩

/-- With no variables, each nonzero series is a unit, so there is no irreducible series. -/
theorem uniqueFactorizationMonoid_of_isEmpty [Infinite 𝕜] [IsEmpty σ] :
    UniqueFactorizationMonoid (ConvergentPowerSeries σ 𝕜) where
  irreducible_iff_prime := ⟨fun hf => absurd (isUnit_of_isEmpty hf.ne_zero) hf.not_isUnit,
    Prime.irreducible⟩

/-- **The convergent power series are a UFD**: the proof is by induction on the number of
variables, with Weierstrass preparation and Gauss's lemma for the polynomials in `w`. -/
instance uniqueFactorizationMonoid [Infinite 𝕜] :
    UniqueFactorizationMonoid (ConvergentPowerSeries σ 𝕜) := by
  classical
  refine Fintype.induction_empty_option
    (P := fun α _ => UniqueFactorizationMonoid (ConvergentPowerSeries α 𝕜))
    (fun α β _ e h => ?_) uniqueFactorizationMonoid_of_isEmpty
    (fun α _ h => uniqueFactorizationMonoid_option) σ
  let := Fintype.ofEquiv _ e.symm
  exact (renameEquiv (𝕜 := 𝕜) e).toMulEquiv.uniqueFactorizationMonoid h

/-- A series without constant term and with a nonzero linear term is irreducible: in a product of
two series without constant term, the linear terms vanish. -/
theorem irreducible_of_coeff_single_ne_zero {f : ConvergentPowerSeries σ 𝕜}
    (h0 : constantCoeff (f : MvPowerSeries σ 𝕜) = 0) {i : σ}
    (hi : coeff (Finsupp.single i 1) (f : MvPowerSeries σ 𝕜) ≠ 0) : Irreducible f := by
  classical
  refine ⟨fun hu => (isUnit_iff _).mp hu h0, fun a b hab => ?_⟩
  by_contra hne
  rw [not_or, isUnit_iff, isUnit_iff, not_not, not_not] at hne
  apply hi
  rw [hab, Subalgebra.coe_mul, MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single,
    Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
  simp [coeff_zero_eq_constantCoeff_apply, hne.1, hne.2]

end Factorial

end ConvergentPowerSeries
