/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectiveLine
import MinimalModel.Fidelity.Places

/-!
# Divisors on the projective line

This file studies the divisors of the projective line `ℙ¹` over a field `k`.

* Each prime divisor `Q` of the affine line is the divisor of a polynomial (`isDivOn_primeGen`).
* Each valuation of `k(t)` that is trivial on `k`, takes a value `exp (-1)` and is at most one on `t` has a centre on the affine line (`exists_isCentre_affineLine`).
* The two charts of `ℙ¹` glue by `t ↦ 1 / t` (`chartEquiv_one_P1coord_mul_coord`).
* Each divisor of `ℙ¹` is Cartier (`isCartier_projectiveLine`).
* The divisor `[∞]` is ample relative to `ℙ¹ → Spec k`, so `ℙ¹` is projective (`isProjective_projectiveLine`).
* Each place of the generic curve of `ℙ¹` has a centre (`exists_isCentre_projectiveLine`). Thus the intersection numbers of `ℙ¹` are the degrees of divisors (`intersectionDataProjectiveLine`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

/-! ## Prime divisors of the affine line -/

section AffineLine

open Polynomial

variable {k : Type u} [Field k]

/-- The prime ideal of a prime divisor of the affine line is not zero. -/
theorem toPrime_ne_bot (Q : PrimeDivisor (affineLine k)) : (toPrime Q.1).asIdeal ≠ ⊥ := by
  intro hb
  have : IsDomain (CommRingCat.of k[X]) := inferInstanceAs (IsDomain k[X])
  have h : Q.1 = genericPoint (affineLine k).toScheme := by
    change Q.1 = genericPoint (Spec (CommRingCat.of k[X]))
    rw [genericPoint_eq_bot_of_affine]
    exact PrimeSpectrum.ext hb
  have h1 := Q.2
  rw [h, coheight_genericPoint (X := affineLine k)] at h1
  exact zero_ne_one h1

/-- A generator of the prime ideal of a prime divisor `Q` of the affine line. -/
def primeGen (Q : PrimeDivisor (affineLine k)) : k[X] :=
  Submodule.IsPrincipal.generator (toPrime Q.1).asIdeal

/-- The polynomial `primeGen Q` generates the prime ideal of `Q`. -/
theorem span_primeGen (Q : PrimeDivisor (affineLine k)) :
    Ideal.span {primeGen Q} = (toPrime Q.1).asIdeal :=
  Ideal.span_singleton_generator _

/-- The polynomial `primeGen Q` is not zero. -/
theorem primeGen_ne_zero (Q : PrimeDivisor (affineLine k)) : primeGen Q ≠ 0 := fun h =>
  toPrime_ne_bot Q (by rw [← span_primeGen, h, Ideal.span_singleton_eq_bot])

/-- The polynomial `primeGen Q` is not in the prime ideal of a prime divisor other than `Q`. -/
theorem primeGen_notMem_of_ne {Q Q' : PrimeDivisor (affineLine k)} (h : Q' ≠ Q) :
    primeGen Q ∉ (toPrime Q'.1).asIdeal := by
  intro hm
  have : (toPrime Q.1).asIdeal.IsPrime := (toPrime Q.1).isPrime
  have hmax : (toPrime Q.1).asIdeal.IsMaximal := IsPrime.to_maximal_ideal (toPrime_ne_bot Q)
  have heq := hmax.eq_of_le (toPrime Q'.1).isPrime.ne_top
    (by rw [← span_primeGen, Ideal.span_singleton_le_iff_mem]; exact hm)
  exact h (Subtype.ext (PrimeSpectrum.ext heq.symm : toPrime Q'.1 = toPrime Q.1))

/-- The rational function `primeGen Q` on the affine line. -/
def primeFun (Q : PrimeDivisor (affineLine k)) : FF (affineLine k) :=
  algebraMap k[X] (FF (affineLine k)) (primeGen Q)

/-- The rational function `primeFun Q` is not zero. -/
theorem primeFun_ne_zero (Q : PrimeDivisor (affineLine k)) : primeFun Q ≠ 0 := by
  rw [primeFun, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective k[X] _)]
  exact primeGen_ne_zero Q

/-- The order of `primeFun Q` along `Q` is one. -/
theorem ordAt_primeFun_self (Q : PrimeDivisor (affineLine k)) : ordAt (primeFun Q) Q = 1 := by
  have := isDiscreteValuationRing_stalk Q
  have hirr : Irreducible
      (algebraMap k[X] ((affineLine k).toScheme.presheaf.stalk Q.1) (primeGen Q)) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal (toPrime Q.1).asIdeal
        ((affineLine k).toScheme.presheaf.stalk Q.1),
      ← span_primeGen, Ideal.map_span, Set.image_singleton]
  unfold ordAt
  rw [Scheme.ord_eq_iff Q.2 (primeFun_ne_zero Q)]
  change Ring.ordFrac ((affineLine k).toScheme.presheaf.stalk Q.1) (primeFun Q) = _
  rw [primeFun,
    IsScalarTower.algebraMap_apply k[X] ((affineLine k).toScheme.presheaf.stalk Q.1),
    Ring.ordFrac_irreducible hirr]
  rfl

/-- The order of `primeFun Q` along a prime divisor other than `Q` is zero. -/
theorem ordAt_primeFun_of_ne {Q Q' : PrimeDivisor (affineLine k)} (h : Q' ≠ Q) :
    ordAt (primeFun Q) Q' = 0 := by
  have := isDiscreteValuationRing_stalk Q'
  have hu : IsUnit (algebraMap k[X] ((affineLine k).toScheme.presheaf.stalk Q'.1) (primeGen Q)) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (S := (affineLine k).toScheme.presheaf.stalk Q'.1)
      (toPrime Q'.1).asIdeal (primeGen Q)).mpr (primeGen_notMem_of_ne h)
  unfold ordAt
  rw [Scheme.ord_eq_iff Q'.2 (primeFun_ne_zero Q)]
  change Ring.ordFrac ((affineLine k).toScheme.presheaf.stalk Q'.1) (primeFun Q) = _
  rw [primeFun, IsScalarTower.algebraMap_apply k[X] ((affineLine k).toScheme.presheaf.stalk Q'.1),
    Ring.ordFrac_of_isUnit hu]
  rfl

/-- Each prime divisor `Q` of the affine line is the divisor of `primeFun Q`. -/
theorem isDivOn_primeFun (Q : PrimeDivisor (affineLine k)) :
    IsDivOn (Finsupp.single Q 1) (primeFun Q) Set.univ := by
  classical
  refine ⟨primeFun_ne_zero Q, fun Q' _ => ?_⟩
  rw [Finsupp.single_apply]
  split_ifs with h
  · rw [← h, ordAt_primeFun_self]
  · rw [ordAt_primeFun_of_ne (Ne.symm h)]

/-- Let `v` be a valuation of `k(t)` that is trivial on `k`, is at most one on `t` and takes the value `exp (-1)`. Then `v` has a centre on the affine line: the prime ideal of the polynomials `f` with `v f < 1`. -/
theorem exists_isCentre_affineLine (v : Valuation (FF (affineLine k)) VZ)
    (hk : ∀ c : k, c ≠ 0 → v (algebraMap k (FF (affineLine k)) c) = 1)
    (hX : v (coord k) ≤ 1) (hπ : ∃ π, v π = WithZero.exp (-1 : ℤ)) :
    ∃ Q : PrimeDivisor (affineLine k), IsCentre v Q.1 := by
  have hle : ∀ f : k[X], v (algebraMap k[X] (FF (affineLine k)) f) ≤ 1 := by
    intro f
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact v.map_add_le hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Valuation.map_mul, Valuation.map_pow]
      refine mul_le_one' ?_ (pow_le_one' hX n)
      by_cases ha : a = 0
      · rw [ha, map_zero, map_zero, v.map_zero]
        exact zero_le_one
      · rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, hk a ha]
  let p : Ideal k[X] :=
    { carrier := {f | v (algebraMap k[X] (FF (affineLine k)) f) < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact v.map_add_lt ha hb
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hle c)) ha }
  have hmem : ∀ f, f ∈ p ↔ v (algebraMap k[X] (FF (affineLine k)) f) < 1 := fun _ => Iff.rfl
  have heq1 : ∀ f, f ∉ p → v (algebraMap k[X] (FF (affineLine k)) f) = 1 :=
    fun f hf => le_antisymm (hle f) (not_lt.mp hf)
  have hp : p.IsPrime := by
    refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
    · have h1 := (hmem 1).mp (h ▸ Submodule.mem_top)
      rw [map_one, v.map_one] at h1
      exact lt_irrefl _ h1
    · by_contra hc
      rw [not_or] at hc
      rw [hmem, map_mul, v.map_mul, heq1 a hc.1, heq1 b hc.2, one_mul] at hab
      exact lt_irrefl _ hab
  have hbot : p ≠ ⊥ := by
    intro hb
    obtain ⟨π, hπ⟩ := hπ
    obtain ⟨a, b, hb0, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) π
    have h0 : ∀ f : k[X], f ≠ 0 → v (algebraMap k[X] (FF (affineLine k)) f) = 1 :=
      fun f hf => heq1 f fun h => hf ((Submodule.mem_bot _).mp (hb ▸ h))
    have ha : a ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_div, v.map_zero] at hπ
      exact WithZero.exp_ne_zero hπ.symm
    rw [v.map_div, h0 a ha, h0 b (nonZeroDivisors.ne_zero hb0), div_one] at hπ
    have h1 := WithZero.exp_eq_one.mp hπ.symm
    norm_num at h1
  let y : (affineLine k).toScheme := (⟨p, hp⟩ : PrimeSpectrum k[X])
  have hy : y ≠ genericPoint (affineLine k).toScheme := by
    intro h
    apply hbot
    have : IsDomain (CommRingCat.of k[X]) := inferInstanceAs (IsDomain k[X])
    have h' : y = genericPoint (Spec (CommRingCat.of k[X])) := h
    rw [genericPoint_eq_bot_of_affine] at h'
    exact congrArg PrimeSpectrum.asIdeal h'
  have key : ∀ s : (affineLine k).toScheme.presheaf.stalk y, ∃ a : k[X],
      (s ∈ IsLocalRing.maximalIdeal _ ↔ a ∈ p) ∧
        v (algebraMap _ (FF (affineLine k)) s) = v (algebraMap k[X] _ a) := by
    intro s
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (toPrime y).asIdeal.primeCompl s
    refine ⟨a, IsLocalization.AtPrime.mk'_mem_maximal_iff
      ((affineLine k).toScheme.presheaf.stalk y) (toPrime y).asIdeal a b inferInstance, ?_⟩
    have h1 := IsLocalization.mk'_spec ((affineLine k).toScheme.presheaf.stalk y) a b
    have h2 := congrArg (fun z => v (algebraMap _ (FF (affineLine k)) z)) h1
    simp only [map_mul, ← IsScalarTower.algebraMap_apply] at h2
    rwa [heq1 b b.2, mul_one] at h2
  refine ⟨⟨y, coheight_affineLine_of_ne hy⟩, fun s => ?_, fun s hs => ?_⟩
  · obtain ⟨a, -, ha⟩ := key s
    rw [ha]
    exact hle a
  · obtain ⟨a, hm, ha⟩ := key s
    rw [ha]
    exact hm.mp hs

end AffineLine

/-! ## The two charts of the projective line -/

section ProjectiveLine

attribute [local instance] MvPolynomial.gradedAlgebra

open MvPolynomial HomogeneousLocalization

variable (k : Type u) [Field k]

/-- The isomorphism of the function field of `ℙ¹` with the function field of the chart `i`. -/
def chartEquiv (i : Fin 2) : FF (projectiveLine k) ≃+* FF (affineLine k) :=
  functionFieldEquivOfIsOpenImmersion (chart k i)

/-- The ring `A_(X₀ X₁)` of the open set `X₀ X₁ ≠ 0` of `ℙ¹`. -/
abbrev Away01 : Type u := Away (grading2 k) (X 0 * X 1 : MvPolynomial (Fin 2) k)

/-- The ring `A_(X₀ X₁)` is a domain, because it is a subring of the localization `A[1 / (X₀ X₁)]`. -/
instance : IsDomain (Away01 k) := by
  have hne : (X 0 * X 1 : MvPolynomial (Fin 2) k) ≠ 0 := mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)
  have : IsDomain (Localization.Away (X 0 * X 1 : MvPolynomial (Fin 2) k)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  exact Function.Injective.isDomain (algebraMap (Away01 k) (Localization.Away _))
    fun a b h => val_injective _ h

/-- The open immersion of `Spec A_(X₀ X₁)` onto the open set `X₀ X₁ ≠ 0` of `ℙ¹`. -/
def ι01 : Spec (CommRingCat.of (Away01 k)) ⟶ P1 k :=
  Proj.awayι (grading2 k) (X 0 * X 1)
    (SetLike.mul_mem_graded (X_mem_grading2 k 0) (X_mem_grading2 k 1)) (Nat.lt_add_right 1 one_pos)

/-- The map `ι01` is an open immersion. -/
instance : IsOpenImmersion (ι01 k) := by
  unfold ι01
  infer_instance

/-- The chart `i` is an open immersion into the scheme of `projectiveLine k`. -/
instance isOpenImmersion_chart' (i : Fin 2) :
    @IsOpenImmersion (affineLine k).toScheme (projectiveLine k).toScheme (chart k i) :=
  inferInstanceAs (IsOpenImmersion (chart k i))

variable {k}

/-- The isomorphism `chartEquiv k 0` is `functionFieldEquiv k`. -/
theorem chartEquiv_zero : chartEquiv k 0 = functionFieldEquiv k := rfl

/-- The isomorphism `chartEquiv k i` is `k`-linear. -/
theorem chartEquiv_algebraMap (i : Fin 2) (c : k) :
    chartEquiv k i (algebraMap k (FF (projectiveLine k)) c) = algebraMap k (FF (affineLine k)) c :=
  functionFieldEquivOfIsOpenImmersion_algebraMap_of_comp (X := projectiveLine k) (chart k i)
    (chart_comp_P1Str k i) c

/-- The order of a rational function along the prime divisor `chartDivisor i Q` is its order along `Q` on the chart `i`. -/
theorem ordAt_chartDivisor (i : Fin 2) (Q : PrimeDivisor (affineLine k))
    (φ : FF (projectiveLine k)) : ordAt φ (chartDivisor i Q) = ordAt (chartEquiv k i φ) Q :=
  ordAt_isOpenImmersion (X := projectiveLine k) (chart k i) rfl φ

/-- Let `g : A_(Xᵢ) → A_(X₀ X₁)` be the restriction map. Then the function field of `ℙ¹` and the function field of the chart `i` map to the function field of `Spec A_(X₀ X₁)` in the same way, and `t` goes to the class of `g (Xⱼ / Xᵢ)`. -/
theorem exists_chartEquiv_transition (i : Fin 2) (g : Away (grading2 k) (X i) →+* Away01 k)
    (hg : Spec.map (CommRingCat.ofHom g) ≫
      Proj.awayι (grading2 k) (X i) (X_mem_grading2 k i) one_pos = ι01 k) :
    ∃ e : FF (affineLine k) ≃+* (Spec (CommRingCat.of (Away01 k))).functionField,
      (∀ φ : FF (projectiveLine k),
        functionFieldEquivOfIsOpenImmersion (ι01 k) φ = e (chartEquiv k i φ)) ∧
      e (coord k) = (Spec (CommRingCat.of (Away01 k))).presheaf.germ ⊤ (genericPoint _) trivial
        ((Scheme.ΓSpecIso (CommRingCat.of (Away01 k))).inv.hom (g (awayCoord i))) := by
  let φJ : CommRingCat.of (Polynomial k) ⟶ CommRingCat.of (Away01 k) :=
    CommRingCat.ofHom (g.comp (awayEquiv i).toRingHom)
  let J : Spec (CommRingCat.of (Away01 k)) ⟶ (affineLine k).toScheme := Spec.map φJ
  have hJ : J ≫ chart k i = ι01 k := by
    rw [← hg]
    change Spec.map φJ ≫ Spec.map (chartRingIso k i).hom ≫ _ = _
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    change g ((awayEquiv i) ((awayEquiv i).symm a)) = g a
    rw [RingEquiv.apply_symm_apply]
  have : IsOpenImmersion (J ≫ chart k i) := by
    rw [hJ]
    infer_instance
  have : IsOpenImmersion J := IsOpenImmersion.of_comp J (chart k i)
  refine ⟨functionFieldEquivOfIsOpenImmersion J, fun φ => ?_, ?_⟩
  · exact (functionFieldEquivOfIsOpenImmersion_congr _ hJ.symm φ).trans
      (functionFieldEquivOfIsOpenImmersion_comp (chart k i) J φ)
  · refine (functionFieldEquivOfIsOpenImmersion_germ_top J
      ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv.hom Polynomial.X)).trans ?_
    congr 1
    have h := congrArg (fun f => f.hom Polynomial.X) (Scheme.ΓSpecIso_inv_naturality φJ)
    refine h.symm.trans ?_
    change (Scheme.ΓSpecIso (CommRingCat.of (Away01 k))).inv.hom (g (awayEquiv i Polynomial.X)) = _
    rw [awayEquiv_X]

/-- On `ℙ¹` the rational function `X₁ / X₀` is `t` on the chart `0` and `1 / t` on the chart `1`. -/
theorem chartEquiv_one_P1coord_mul_coord : chartEquiv k 1 (P1coord k) * coord k = 1 := by
  obtain ⟨e0, h0, hc0⟩ := exists_chartEquiv_transition (k := k) 0
    (awayMap (grading2 k) (X_mem_grading2 k 1) rfl)
    (Proj.SpecMap_awayMap_awayι (grading2 k) (f_deg := X_mem_grading2 k 0) (hm := one_pos)
      (g_deg := X_mem_grading2 k 1) (hx := rfl))
  obtain ⟨e1, h1, hc1⟩ := exists_chartEquiv_transition (k := k) 1
    (awayMap (grading2 k) (X_mem_grading2 k 0) (mul_comm (X 0) (X 1)))
    (Proj.SpecMap_awayMap_awayι (grading2 k) (f_deg := X_mem_grading2 k 1) (hm := one_pos)
      (g_deg := X_mem_grading2 k 0) (hx := mul_comm (X 0) (X 1)))
  have hprod : awayMap (grading2 k) (X_mem_grading2 k 1)
      (rfl : (X 0 * X 1 : MvPolynomial (Fin 2) k) = X 0 * X 1) (awayCoord 0) *
      awayMap (grading2 k) (X_mem_grading2 k 0) (mul_comm (X 0) (X 1)) (awayCoord 1) = 1 := by
    have ho0 : other (0 : Fin 2) = 1 := rfl
    have ho1 : other (1 : Fin 2) = 0 := rfl
    apply val_injective
    simp only [val_mul, val_one, awayCoord, awayMap_mk, Away.val_mk, Localization.mk_mul, ho0, ho1]
    rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [Submonoid.coe_mul, OneMemClass.coe_one]; ring⟩
  apply e1.injective
  rw [map_mul, map_one, ← h1, h0, chartEquiv_zero, functionFieldEquiv_P1coord, hc0, hc1,
    ← map_mul, ← map_mul, hprod, map_one, map_one]

/-! ## The points of the two charts -/

/-- The preimage of the open set `Xⱼ ≠ 0` under the chart `i` is the open set `t ≠ 0`, where `j ≠ i`. -/
theorem chart_preimage_basicOpen (i : Fin 2) :
    chart k i ⁻¹ᵁ Proj.basicOpen (grading2 k) (X (other i)) =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k) := by
  change chartSpec k i ⁻¹ᵁ Proj.basicOpen (grading2 k) (X (other i)) = _
  rw [chartSpec, Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen (grading2 k)
    (X_mem_grading2 k i) one_pos (X_mem_grading2 k (other i)) one_pos, SpecMap_preimage_basicOpen]
  congr 1
  change (awayEquiv (k := k) i).symm _ = _
  rw [RingEquiv.symm_apply_eq, awayEquiv_X]
  apply val_injective
  simp [awayCoord]

/-- A point of the chart `i` lies in the range of the other chart exactly when `t` is not in its prime ideal. -/
theorem chart_mem_range_other_iff (i : Fin 2) (y : (affineLine k).toScheme) :
    chart k i y ∈ Set.range (chart k (other i)) ↔ Polynomial.X ∉ (toPrime y).asIdeal := by
  change chart k i y ∈ ((chart k (other i)).opensRange : Set (P1 k)) ↔ _
  rw [opensRange_chart k (other i)]
  change y ∈ chart k i ⁻¹ᵁ Proj.basicOpen (grading2 k) (X (other i)) ↔ _
  rw [chart_preimage_basicOpen]
  rfl

/-- The point `0` of the chart `i` is not in the other chart. -/
theorem chart_zeroPoint_notMem (i : Fin 2) :
    chart k i (zeroPoint k) ∉ Set.range (chart k (other i)) := by
  rw [chart_mem_range_other_iff, toPrime_zeroPoint, not_not]
  exact Ideal.subset_span rfl

/-- A point of `ℙ¹` that is not in the chart `other i` is the point `0` of the chart `i`. -/
theorem eq_chart_zeroPoint_of_notMem (i : Fin 2) {x : P1 k}
    (hx : x ∉ Set.range (chart k (other i))) : x = chart k i (zeroPoint k) := by
  obtain ⟨l, hl⟩ := exists_mem_range_chart k x
  rcases eq_or_eq_other i l with rfl | rfl
  · obtain ⟨y, rfl⟩ := hl
    rw [chart_mem_range_other_iff, not_not] at hx
    have hmax : (Ideal.span {Polynomial.X} : Ideal (Polynomial k)).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
    have heq := hmax.eq_of_le (toPrime y).isPrime.ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr hx)
    have h' : toPrime y = toPrime (zeroPoint k) := PrimeSpectrum.ext heq.symm
    exact congrArg (chart k l) h'
  · exact absurd hl hx

/-- A prime divisor of `ℙ¹` in the range of the chart `i` comes from a prime divisor of the chart. -/
theorem exists_eq_chartDivisor (i : Fin 2) {P : PrimeDivisor (projectiveLine k)}
    (h : P.1 ∈ Set.range (chart k i)) : ∃ Q : PrimeDivisor (affineLine k), P = chartDivisor i Q := by
  obtain ⟨y, hy⟩ := h
  have hQ : coheight y = 1 := by rw [← coheight_chart i y, hy]; exact P.2
  exact ⟨⟨y, hQ⟩, Subtype.ext hy.symm⟩

/-- The points of the prime divisors of `ℙ¹` are closed: a specialization of such a point is the point. -/
theorem eq_of_specializes (P : PrimeDivisor (projectiveLine k)) {y : (projectiveLine k).toScheme}
    (h : P.1 ⤳ y) : y = P.1 :=
  (Specializes.antisymm
    (isMin_of_forall coheight_eq_one_of_ne_genericPoint ((coheight_eq_one_iff P.1).mp P.2) h) h).eq

/-! ## Divisors on the projective line -/

/-- Each prime divisor of `ℙ¹` is the divisor of a rational function on the chart `i`. -/
theorem exists_isDivOn_single_chart (i : Fin 2) (P : PrimeDivisor (projectiveLine k)) :
    ∃ φ, IsDivOn (Finsupp.single P 1) φ (Set.range (chart k i)) := by
  classical
  by_cases hP : P.1 ∈ Set.range (chart k i)
  · obtain ⟨Q, rfl⟩ := exists_eq_chartDivisor i hP
    refine ⟨(chartEquiv k i).symm (primeFun Q), fun h => primeFun_ne_zero Q
      ((chartEquiv k i).symm.injective (h.trans (map_zero _).symm)), fun P' hP' => ?_⟩
    obtain ⟨Q', rfl⟩ := exists_eq_chartDivisor i hP'
    rw [ordAt_chartDivisor, RingEquiv.apply_symm_apply, ← (isDivOn_primeFun Q).2 Q' trivial,
      Finsupp.single_apply, Finsupp.single_apply, (chartDivisor_injective i).eq_iff]
  · refine ⟨1, one_ne_zero, fun P' hP' => ?_⟩
    rw [ordAt_one, Finsupp.single_eq_of_ne']
    rintro rfl
    exact hP hP'

/-- Each divisor of `ℙ¹` is Cartier. -/
theorem isCartier_projectiveLine (D : Divisor ℤ (projectiveLine k)) : IsCartier D := fun x => by
  obtain ⟨i, hi⟩ := exists_mem_range_chart k x
  obtain ⟨φ, hφ⟩ := exists_isDivOn_of_single (exists_isDivOn_single_chart i) D
  exact ⟨(chart k i).opensRange, hi, φ, hφ⟩

variable (k) in
/-- The prime divisor `[0]` of `ℙ¹`: the point `0` of the chart `0`, where `X₁ = 0`. -/
def zeroP1 : PrimeDivisor (projectiveLine k) := chartDivisor 0 (zeroDivisor k)

/-- The rational function `X₁ / X₀` is not zero on the chart `1`. -/
theorem chartEquiv_one_P1coord_ne_zero : chartEquiv k 1 (P1coord k) ≠ 0 :=
  left_ne_zero_of_mul_eq_one chartEquiv_one_P1coord_mul_coord

/-- The rational function `X₁ / X₀` has a pole of order one at `∞`. -/
theorem ordAt_P1coord_infinity : ordAt (P1coord k) (infinity k) = -1 := by
  have h := ordAt_mul chartEquiv_one_P1coord_ne_zero (coord_ne_zero k) (zeroDivisor k)
  rw [chartEquiv_one_P1coord_mul_coord, ordAt_one, ordAt_coord_zeroDivisor] at h
  rw [infinity, ordAt_chartDivisor]
  omega

/-- On the chart `0` the order of `X₁ / X₀` is the order of `t`. -/
theorem ordAt_P1coord_chartDivisor_zero (Q : PrimeDivisor (affineLine k)) :
    ordAt (P1coord k) (chartDivisor 0 Q) = ordAt (coord k) Q := by
  rw [ordAt_chartDivisor, chartEquiv_zero, functionFieldEquiv_P1coord]

/-- The divisor of `X₁ / X₀` is `[0] - [∞]`. -/
theorem isDivOn_P1coord :
    IsDivOn (Finsupp.single (zeroP1 k) 1 - Finsupp.single (infinity k) 1) (P1coord k) Set.univ := by
  classical
  refine ⟨fun h => chartEquiv_one_P1coord_ne_zero (by rw [h, map_zero]), fun P _ => ?_⟩
  rcases eq_infinity_or_mem_range_chart_zero P with rfl | ⟨Q, rfl⟩
  · rw [Finsupp.sub_apply, zeroP1, Finsupp.single_eq_of_ne' (infinity_ne_chartDivisor_zero _).symm,
      Finsupp.single_eq_same, ordAt_P1coord_infinity]
    norm_num
  · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne' (infinity_ne_chartDivisor_zero Q),
      ordAt_P1coord_chartDivisor_zero, sub_zero]
    by_cases hQ : Q = zeroDivisor k
    · subst hQ
      rw [zeroP1, Finsupp.single_eq_same, ordAt_coord_zeroDivisor]
    · rw [zeroP1, Finsupp.single_eq_of_ne' fun h => hQ (chartDivisor_injective 0 h).symm,
        ordAt_coord_of_ne hQ]

/-- On a set `W` that contains `y`, the point `y` is in the nonvanishing locus of the section of a prime divisor `P` exactly when `y` is not the point of `P`. -/
theorem mem_nonvanishing_single_iff {W : Set (projectiveLine k).toScheme}
    (P : PrimeDivisor (projectiveLine k)) {y : (projectiveLine k).toScheme} (hy : y ∈ W) :
    y ∈ nonvanishing (Finsupp.single P 1) W ↔ y ≠ P.1 := by
  classical
  refine ⟨fun h hyP => ?_, fun h => ⟨hy, fun P' hP' => ?_⟩⟩
  · have h1 := h.2 P (by subst hyP; exact specializes_rfl)
    rw [Finsupp.single_eq_same] at h1
    exact one_ne_zero h1
  · rw [Finsupp.single_eq_of_ne']
    rintro rfl
    exact h (eq_of_specializes P hP')

/-- The divisor `[∞]` is ample relative to the structure morphism `ℙ¹ → Spec k`. Near a point of the chart `0` the section `1` of `[∞]` works, and near `∞` the section `X₁ / X₀` works. Their nonvanishing loci are the two charts. -/
theorem isRelAmple_infinity : IsRelAmple (Finsupp.single (infinity k) 1) (projectiveLine k).str := by
  classical
  have : IsAffine (affineLine k).toScheme :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (Polynomial k))))
  refine ⟨isCartier_projectiveLine _, fun V _ => ⟨isCartier_projectiveLine _, fun x hx => ?_⟩⟩
  have hW : ∀ y, y ∈ (projectiveLine k).str ⁻¹ᵁ V := fun y => by
    change (projectiveLine k).str y ∈ V
    rw [Subsingleton.elim ((projectiveLine k).str y) ((projectiveLine k).str x)]
    exact hx
  have hE : ∀ P' : PrimeDivisor (projectiveLine k), ∀ P : PrimeDivisor (projectiveLine k),
      0 ≤ Finsupp.single P' (1 : ℤ) P := fun P' P => by
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  refine ⟨1, one_pos, ?_⟩
  by_cases hx0 : x ∈ Set.range (chart k 0)
  · refine ⟨1, Finsupp.single (infinity k) 1, ⟨one_ne_zero, fun P _ => ?_⟩, fun P _ => hE _ P,
      (mem_nonvanishing_single_iff _ (hW x)).mpr fun h => infinityPoint_notMem_range_chart_zero
        (h ▸ hx0), (chart k 0).opensRange, isAffineOpen_opensRange _, ?_⟩
    · rw [Nat.cast_one, one_smul, sub_self, Finsupp.zero_apply, ordAt_one]
    · ext y
      rw [mem_nonvanishing_single_iff _ (hW y)]
      change y ∈ Set.range (chart k 0) ↔ _
      exact ⟨fun h hy => infinityPoint_notMem_range_chart_zero (hy ▸ h),
        fun h => by_contra fun hc => h (eq_infinityPoint_of_notMem hc)⟩
  · have hx' : x = infinityPoint k := eq_infinityPoint_of_notMem hx0
    have hx1 : x ≠ (zeroP1 k).1 := fun h => chart_zeroPoint_notMem 0
      (show chart k 0 (zeroPoint k) ∈ Set.range (chart k 1) from
        ⟨zeroPoint k, hx'.symm.trans h⟩)
    refine ⟨P1coord k, Finsupp.single (zeroP1 k) 1, ?_, fun P _ => hE _ P,
      (mem_nonvanishing_single_iff _ (hW x)).mpr hx1,
      (chart k 1).opensRange, isAffineOpen_opensRange _, ?_⟩
    · rw [Nat.cast_one, one_smul]
      exact isDivOn_P1coord.mono (Set.subset_univ _)
    · ext y
      rw [mem_nonvanishing_single_iff _ (hW y)]
      change y ∈ Set.range (chart k 1) ↔ y ≠ chart k 0 (zeroPoint k)
      exact ⟨fun h hy => chart_zeroPoint_notMem 0 (hy ▸ h),
        fun h => by_contra fun hc => h (eq_chart_zeroPoint_of_notMem 0 hc)⟩

/-- The projective line is projective. -/
theorem isProjective_projectiveLine : IsProjective (projectiveLine k) :=
  ⟨isProper_projectiveLine k, Finsupp.single (infinity k) 1, isRelAmple_infinity⟩

/-! ## Places and intersection numbers -/

/-- Each valuation of the function field of `ℙ¹` that is trivial on `k` and takes the value `exp (-1)` has a centre on `ℙ¹`. It is on the chart `0` when the valuation is at most one on `X₁ / X₀`, and on the chart `1` otherwise. -/
theorem exists_isCentre_projectiveLine (v : Valuation (FF (projectiveLine k)) VZ)
    (hk : ∀ c : k, c ≠ 0 → v (algebraMap k (FF (projectiveLine k)) c) = 1)
    (hπ : ∃ π, v π = WithZero.exp (-1 : ℤ)) :
    ∃ P : PrimeDivisor (projectiveLine k), IsCentre v P.1 := by
  have key : ∀ i : Fin 2, v ((chartEquiv k i).symm (coord k)) ≤ 1 →
      ∃ P : PrimeDivisor (projectiveLine k), IsCentre v P.1 := by
    intro i hi
    obtain ⟨Q, hQ⟩ := exists_isCentre_affineLine (v.comap (chartEquiv k i).symm.toRingHom)
      (fun c hc => by
        change v ((chartEquiv k i).symm (algebraMap k _ c)) = 1
        rw [← chartEquiv_algebraMap i c, RingEquiv.symm_apply_apply, hk c hc])
      hi
      (by
        obtain ⟨π, hπ⟩ := hπ
        refine ⟨chartEquiv k i π, ?_⟩
        change v ((chartEquiv k i).symm (chartEquiv k i π)) = _
        rw [RingEquiv.symm_apply_apply, hπ])
    exact ⟨chartDivisor i Q, IsCentre.of_isOpenImmersion (X := projectiveLine k) (chart k i) hQ⟩
  by_cases h0 : v (P1coord k) ≤ 1
  · refine key 0 ?_
    rwa [chartEquiv_zero, ← functionFieldEquiv_P1coord, RingEquiv.symm_apply_apply]
  · refine key 1 ?_
    have h1 : (chartEquiv k 1).symm (coord k) * P1coord k = 1 := by
      apply (chartEquiv k 1).injective
      rw [map_mul, RingEquiv.apply_symm_apply, map_one, mul_comm, chartEquiv_one_P1coord_mul_coord]
    have h2 : v ((chartEquiv k 1).symm (coord k)) * v (P1coord k) = 1 := by
      rw [← v.map_mul, h1, v.map_one]
    by_contra h3
    have h4 := one_lt_mul_of_lt_of_le' (not_le.mp h3) (not_le.mp h0).le
    rw [h2] at h4
    exact lt_irrefl _ h4

/-- Each place of the generic curve of `ℙ¹` has a centre on `ℙ¹`. -/
theorem exists_isCentre_place (w : Place (genericCurve (height_genericPoint_projectiveLine (k := k)))) :
    ∃ P : PrimeDivisor (projectiveLine k), IsCentre w.toFF P.1 :=
  exists_isCentre_projectiveLine w.toFF (fun c hc => w.2.1 c hc) (Place.exists_toFF_eq w)

variable (k) in
/-- The intersection numbers on `ℙ¹`. The intersection number of a divisor with the only curve of `ℙ¹` is the degree of the divisor. -/
def intersectionDataProjectiveLine : IntersectionData (projectiveLine k) :=
  intersectionDataOfCurve height_genericPoint_projectiveLine
    (fun C => congrArg Subtype.val (Unique.eq_default C)) exists_isCentre_place

/-- The intersection number of a divisor with the only curve of `ℙ¹` is the degree of the divisor. -/
theorem intersectionDataProjectiveLine_dot (D : Divisor ℝ (projectiveLine k))
    (C : Curve (projectiveLine k)) :
    (intersectionDataProjectiveLine k).dot D C =
      curveDegree (hη := height_genericPoint_projectiveLine) D :=
  rfl

/-- Each Cartier divisor of `ℙ¹` has the intersection number given by its degree with the only curve of `ℙ¹`. -/
theorem isIntersectionNumber_projectiveLine (D : Divisor ℤ (projectiveLine k))
    (C : Curve (projectiveLine k)) :
    IsIntersectionNumber D C (curveDegree (hη := height_genericPoint_projectiveLine) D) :=
  isIntersectionNumber_curveDegree height_genericPoint_projectiveLine
    (fun C => congrArg Subtype.val (Unique.eq_default C)) exists_isCentre_place
    (isCartier_projectiveLine D) C

end ProjectiveLine

end MinimalModel
