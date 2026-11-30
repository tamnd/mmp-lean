/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.AffineSpaceDivisors
import MinimalModel.Fidelity.ProjectivePlaneDivisors
import MinimalModel.ForMathlib.MvPolynomialDehomogenize

/-!
# Divisors on the projective space

This file studies the divisors of the projective space `ℙⁿ⁺¹` over a field `k`. The method is the method of `MinimalModel/Fidelity/ProjectivePlaneDivisors.lean` for `ℙ²`, for each `n`. The space has dimension `n + 1`, so that the hyperplane `X₀ = 0` is in the chart `1`.

* Each prime divisor of `ℙⁿ⁺¹` is the hyperplane `Xᵢ = 0` or comes from a prime divisor of a chart (`MinimalModel.eq_hyperplane_of_notMem`).
* Each divisor of `ℙⁿ⁺¹` is Cartier (`MinimalModel.isCartier_projectiveSpace`).
* The degree of a divisor of `ℙⁿ⁺¹` (`MinimalModel.spaceDegree`). A principal divisor has degree zero (`MinimalModel.spaceDegree_eq_zero_of_isPrincipal`), and each divisor `D` is linearly equivalent to `deg D · H`, where `H` is the hyperplane `X₀ = 0` (`MinimalModel.isPrincipal_sub_spaceDegree`).
* The hyperplane `H` is ample relative to `ℙⁿ⁺¹ → Spec k`, so `ℙⁿ⁺¹` is projective (`MinimalModel.isProjective_projectiveSpace`).

The degree comes from the chart `0`. In the coordinates `Sⱼ` of the chart `1`, a polynomial `f` of total degree `d` on the chart `0` is `f (1 / S₀, S₁ / S₀, ..., Sₙ / S₀)`, and it has order `-d` along the hyperplane `S₀ = 0` (`MinimalModel.AffSpace.ordAt_aeval_inv_coordDivisor`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order HomogeneousLocalization MvPolynomial MvPolynomial.ProjSpace

noncomputable section

namespace MinimalModel

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ## The order along the hyperplane `T₀ = 0` of the affine space -/

namespace AffSpace

variable {k : Type u} [Field k] {n : ℕ}

/-- Two generators of the prime ideal of a prime divisor have the same total degree. -/
theorem totalDegree_gen {Q : PrimeDivisor (affineSpace k n)} {p : SpaceRing k n}
    (h : Ideal.span {p} = (toPrime Q.1).asIdeal) : (gen Q).totalDegree = p.totalDegree :=
  totalDegree_eq_of_associated (Ideal.span_singleton_eq_span_singleton.mp ((span_gen Q).trans h.symm))

variable (k n) in
/-- The coordinates `(1, T₁, ..., Tₙ)` of the affine space `𝔸ⁿ⁺¹`: the coordinate `T₀` is replaced by `1`. -/
def oneCoord : Fin (n + 1) → SpaceRing k (n + 1) :=
  Function.update X 0 1

/-- Let `f` have total degree `d` and homogeneous components `fₘ`. This is the polynomial `∑ₘ T₀ ^ (d - m) fₘ (1, T₁, ..., Tₙ)`. It is `T₀ ^ d f (1 / T₀, T₁ / T₀, ..., Tₙ / T₀)`. -/
def flipPoly (f : SpaceRing k (n + 1)) : SpaceRing k (n + 1) :=
  ∑ m ∈ Finset.range (f.totalDegree + 1),
    X 0 ^ (f.totalDegree - m) * aeval (oneCoord k n) (homogeneousComponent m f)

/-- The polynomial `flipPoly f` of a nonzero polynomial `f` is not divisible by `T₀`. Put `T₀ = 0`: what remains is the leading form of `f` at `(1, T₁, ..., Tₙ)`, and this is not zero. -/
theorem flipPoly_notMem {f : SpaceRing k (n + 1)} (hf : f ≠ 0) :
    flipPoly f ∉ (toPrime (coordDivisor k (n + 1) 0).1).asIdeal := by
  intro hm
  change flipPoly f ∈ Ideal.span {X 0} at hm
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hm
  let ρ : SpaceRing k (n + 1) →ₐ[k] SpaceRing k (n + 1) := aeval (Function.update X 0 0)
  have hρ : ∀ h : SpaceRing k (n + 1), ρ (aeval (oneCoord k n) h) = aeval (oneCoord k n) h := by
    intro h
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext i
    by_cases hi : i = 0
    · subst hi
      simp [oneCoord]
    · simp [ρ, oneCoord, Function.update_of_ne hi]
  have hρ0 : ρ (X 0) = 0 := by simp [ρ]
  have h0 : ρ (flipPoly f) = 0 := by rw [hr, map_mul, hρ0, zero_mul]
  rw [flipPoly, map_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, map_mul, map_pow,
    Nat.sub_self, pow_zero, one_mul, hρ] at h0
  · exact homogeneousComponent_totalDegree_ne_zero hf
      ((homogeneousComponent_isHomogeneous _ _).eq_zero_of_aeval_update_one 0 h0)
  · intro m hm
    rw [map_mul, map_pow, hρ0, zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hm)), zero_mul]

/-- Let `u = T₀`. Then `u ^ d f (1 / u, T₁ / u, ..., Tₙ / u) = flipPoly f`, where `d` is the total degree of `f`. -/
theorem pow_mul_aeval_inv (f : SpaceRing k (n + 1)) :
    algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1))) (X 0) ^ f.totalDegree *
      aeval (fun l => algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1))) (oneCoord k n l) *
        (algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1))) (X 0))⁻¹) f =
      algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1))) (flipPoly f) := by
  set u := algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1))) (X 0)
  have hu : u ≠ 0 := algebraMap_ne_zero (X_ne_zero 0)
  have hA : ∀ h : SpaceRing k (n + 1),
      algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1))) (aeval (oneCoord k n) h) =
        aeval (fun l => algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1)))
          (oneCoord k n l)) h := by
    intro h
    rw [← IsScalarTower.coe_toAlgHom' k (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1))),
      ← AlgHom.comp_apply, comp_aeval]
  have hsum := congrArg (aeval (fun l => algebraMap (SpaceRing k (n + 1))
    (FF (affineSpace k (n + 1))) (oneCoord k n l) * u⁻¹)) (sum_homogeneousComponent f)
  rw [← hsum, map_sum, Finset.mul_sum, flipPoly, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmd : m ≤ f.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [(homogeneousComponent_isHomogeneous m f).aeval_mul_const, map_mul, map_pow, hA, ← mul_assoc]
  congr 1
  rw [show u ^ f.totalDegree = u ^ (f.totalDegree - m) * u ^ m by
    rw [← pow_add, Nat.sub_add_cancel hmd], mul_assoc, ← mul_pow, mul_inv_cancel₀ hu, one_pow,
    mul_one]

/-- Let `f` be a nonzero polynomial of total degree `d`. Then `f (1 / T₀, T₁ / T₀, ..., Tₙ / T₀)` has order `-d` along the hyperplane `T₀ = 0`. -/
theorem ordAt_aeval_inv_coordDivisor {f : SpaceRing k (n + 1)} (hf : f ≠ 0) :
    ordAt (aeval (fun l => algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1)))
        (oneCoord k n l) * (algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1))) (X 0))⁻¹)
        f) (coordDivisor k (n + 1) 0) = -(f.totalDegree : ℤ) := by
  have hu : algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1))) (X 0) ≠ 0 :=
    algebraMap_ne_zero (X_ne_zero 0)
  have hg := flipPoly_notMem hf
  have hg0 : flipPoly f ≠ 0 := fun h => hg (h ▸ Ideal.zero_mem _)
  have hne : aeval (fun l => algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1)))
      (oneCoord k n l) * (algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1))) (X 0))⁻¹)
      f ≠ 0 := by
    intro h
    have h1 := pow_mul_aeval_inv f
    rw [h, mul_zero] at h1
    exact algebraMap_ne_zero hg0 h1.symm
  have h1 := ordAt_mul (pow_ne_zero f.totalDegree hu) hne (coordDivisor k (n + 1) 0)
  rw [pow_mul_aeval_inv, ordAt_algebraMap_of_notMem hg, ← zpow_natCast,
    ordAt_zpow hu, ordAt_algebraMap_of_span_eq rfl] at h1
  omega

end AffSpace

/-! ## The charts of the projective space -/

section Charts

variable (k : Type u) [Field k] (n : ℕ)

/-- The chart `i` is an open immersion into the scheme of `projectiveSpace k n`. -/
instance isOpenImmersion_spaceChart' (i : Fin (n + 1)) :
    @IsOpenImmersion (affineSpace k n).toScheme (projectiveSpace k n).toScheme (spaceChart k n i) :=
  inferInstanceAs (IsOpenImmersion (spaceChart k n i))

/-- The isomorphism of the function field of `ℙⁿ` with the function field of the chart `i`. -/
def spaceChartEquiv (i : Fin (n + 1)) : FF (projectiveSpace k n) ≃+* FF (affineSpace k n) :=
  functionFieldEquivOfIsOpenImmersion (spaceChart k n i)

variable {k n}

/-- The isomorphism `spaceChartEquiv k n i` is `k`-linear. -/
theorem spaceChartEquiv_algebraMap (i : Fin (n + 1)) (c : k) :
    spaceChartEquiv k n i (algebraMap k (FF (projectiveSpace k n)) c) =
      algebraMap k (FF (affineSpace k n)) c :=
  functionFieldEquivOfIsOpenImmersion_algebraMap_of_comp (X := projectiveSpace k n)
    (spaceChart k n i) (spaceChart_comp_PSpaceStr k n i) c

/-- The prime divisor of `ℙⁿ` given by a prime divisor `Q` of the chart `i`. -/
def spaceChartDivisor (i : Fin (n + 1)) (Q : PrimeDivisor (affineSpace k n)) :
    PrimeDivisor (projectiveSpace k n) :=
  ⟨spaceChart k n i Q.1, (coheight_isOpenImmersion (spaceChart k n i) Q.1).trans Q.2⟩

/-- The chart `i` is injective on prime divisors. -/
theorem spaceChartDivisor_injective (i : Fin (n + 1)) :
    Function.Injective (spaceChartDivisor (k := k) (n := n) i) := fun a b h => by
  have h' := congrArg Subtype.val h
  exact Subtype.ext ((spaceChart k n i).isOpenEmbedding.injective h')

/-- The order of a rational function along `spaceChartDivisor i Q` is its order along `Q` on the chart `i`. -/
theorem ordAt_spaceChartDivisor (i : Fin (n + 1)) (Q : PrimeDivisor (affineSpace k n))
    (φ : FF (projectiveSpace k n)) :
    ordAt φ (spaceChartDivisor i Q) = ordAt (spaceChartEquiv k n i φ) Q :=
  ordAt_isOpenImmersion (X := projectiveSpace k n) (spaceChart k n i) rfl φ

/-- A prime divisor of `ℙⁿ` in the range of the chart `i` comes from a prime divisor of the chart. -/
theorem exists_eq_spaceChartDivisor (i : Fin (n + 1)) {P : PrimeDivisor (projectiveSpace k n)}
    (h : P.1 ∈ Set.range (spaceChart k n i)) :
    ∃ Q : PrimeDivisor (affineSpace k n), P = spaceChartDivisor i Q := by
  obtain ⟨y, hy⟩ := h
  have hQ : coheight y = 1 := by
    rw [← coheight_isOpenImmersion (spaceChart k n i) y]
    exact (congrArg coheight hy).trans P.2
  exact ⟨⟨y, hQ⟩, Subtype.ext hy.symm⟩

/-- The preimage of the open set `X_{s l} ≠ 0` under the chart `i` is the open set `Tₗ ≠ 0`, where `s = Fin.succAbove i`. -/
theorem spaceChart_preimage_basicOpen (i : Fin (n + 1)) (l : Fin n) :
    spaceChart k n i ⁻¹ᵁ Proj.basicOpen (grading k n) (X (i.succAbove l)) =
      PrimeSpectrum.basicOpen (X l : SpaceRing k n) := by
  change spaceChartSpec k n i ⁻¹ᵁ Proj.basicOpen (grading k n) (X (i.succAbove l)) = _
  rw [spaceChartSpec, Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen (grading k n)
    (X_mem_grading k n i) one_pos (X_mem_grading k n (i.succAbove l)) one_pos,
    SpecMap_preimage_basicOpen]
  congr 1
  change (awayEquiv (k := k) i).symm _ = _
  rw [RingEquiv.symm_apply_eq, awayEquiv_X]
  apply val_injective
  simp [awayCoord]

/-- A point of the chart `i` lies in the range of the chart `s l` exactly when `Tₗ` is not in its prime ideal, where `s = Fin.succAbove i`. -/
theorem spaceChart_mem_range_iff (i : Fin (n + 1)) (l : Fin n) (y : (affineSpace k n).toScheme) :
    spaceChart k n i y ∈ Set.range (spaceChart k n (i.succAbove l)) ↔
      (X l : SpaceRing k n) ∉ (AffSpace.toPrime y).asIdeal := by
  change spaceChart k n i y ∈ ((spaceChart k n (i.succAbove l)).opensRange : Set (PSpace k n)) ↔ _
  rw [opensRange_spaceChart k n (i.succAbove l)]
  change y ∈ spaceChart k n i ⁻¹ᵁ Proj.basicOpen (grading k n) (X (i.succAbove l)) ↔ _
  rw [spaceChart_preimage_basicOpen]
  rfl

end Charts

/-! ## The hyperplanes `Xᵢ = 0` -/

section Hyperplanes

variable {k : Type u} [Field k] {n : ℕ}

/-- Let `P` be a prime divisor in the chart `j` and not in the chart `s l`, where `s = Fin.succAbove j`. Then `P` is the hyperplane `Tₗ = 0` of the chart `j`. -/
theorem eq_spaceChartDivisor_coord {j : Fin (n + 1)} {l : Fin n}
    {P : PrimeDivisor (projectiveSpace k n)} (hj : P.1 ∈ Set.range (spaceChart k n j))
    (hP : P.1 ∉ Set.range (spaceChart k n (j.succAbove l))) :
    P = spaceChartDivisor j (AffSpace.coordDivisor k n l) := by
  obtain ⟨Q, rfl⟩ := exists_eq_spaceChartDivisor j hj
  change spaceChart k n j Q.1 ∉ _ at hP
  rw [spaceChart_mem_range_iff, not_not] at hP
  have hle : (AffSpace.toPrime (AffSpace.coordDivisor k n l).1).asIdeal ≤
      (AffSpace.toPrime Q.1).asIdeal := by
    change Ideal.span {X l} ≤ _
    rw [Ideal.span_singleton_le_iff_mem]
    exact hP
  rw [PrimeDivisor.eq_of_specializes ((PrimeSpectrum.le_iff_specializes
    (AffSpace.toPrime (AffSpace.coordDivisor k n l).1) (AffSpace.toPrime Q.1)).mp hle)]

/-- The hyperplane `Tₗ = 0` of the chart `j` is not in the chart `s l`, where `s = Fin.succAbove j`. -/
theorem spaceChartDivisor_coord_notMem (j : Fin (n + 1)) (l : Fin n) :
    (spaceChartDivisor j (AffSpace.coordDivisor k n l)).1 ∉
      Set.range (spaceChart k n (j.succAbove l)) := by
  change spaceChart k n j (AffSpace.coordDivisor k n l).1 ∉ _
  rw [spaceChart_mem_range_iff, not_not]
  exact Ideal.subset_span rfl

/-- Let `i = s l`, where `s = Fin.succAbove j`. A prime divisor that is not in the chart `i` is the hyperplane `Tₗ = 0` of the chart `j`. This is the hyperplane `Xᵢ = 0`. -/
theorem eq_spaceChartDivisor_coord_of_notMem {i j : Fin (n + 1)} {l : Fin n}
    (h : j.succAbove l = i) {P : PrimeDivisor (projectiveSpace k n)}
    (hP : P.1 ∉ Set.range (spaceChart k n i)) :
    P = spaceChartDivisor j (AffSpace.coordDivisor k n l) := by
  subst h
  refine eq_spaceChartDivisor_coord ?_ hP
  obtain ⟨j', hj'⟩ := exists_mem_range_spaceChart k n P.1
  by_cases hjj : j' = j
  · exact hjj ▸ hj'
  have hi : j.succAbove l ≠ j' := fun h => hP (h ▸ hj')
  obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨m', hm'⟩ := Fin.exists_succAbove_eq (Ne.symm hjj)
  have hmm : m' ≠ m := by
    rintro rfl
    exact Fin.succAbove_ne j l (hm.symm.trans hm')
  rw [eq_spaceChartDivisor_coord hj' (hm ▸ hP), ← hm']
  change spaceChart k n j' _ ∈ _
  rw [spaceChart_mem_range_iff]
  change X m' ∉ Ideal.span {X m}
  rw [Ideal.mem_span_singleton, X_dvd_X]
  exact Ne.symm hmm

/-- A chart and a coordinate of it for each hyperplane `Xᵢ = 0` of `ℙⁿ⁺¹`. The hyperplane `X₀ = 0` is the hyperplane `T₀ = 0` of the chart `1`, and for `i ≠ 0` the hyperplane `Xᵢ = 0` is the hyperplane `Tᵢ₋₁ = 0` of the chart `0`. -/
def hyperplaneIndex (i : Fin (n + 1 + 1)) : Fin (n + 1 + 1) × Fin (n + 1) :=
  if h : i = 0 then (1, 0) else (0, i.pred h)

/-- The index `(hyperplaneIndex i).1.succAbove (hyperplaneIndex i).2` is `i`. -/
theorem succAbove_hyperplaneIndex (i : Fin (n + 1 + 1)) :
    (hyperplaneIndex i).1.succAbove (hyperplaneIndex i).2 = i := by
  by_cases h : i = 0
  · subst h
    rw [hyperplaneIndex, dite_eq_left rfl]
    exact Fin.succAbove_ne_zero_zero one_ne_zero
  · rw [hyperplaneIndex, dite_eq_right h, Fin.succAbove_zero, Fin.succ_pred]

variable (k n) in
/-- The hyperplane `Xᵢ = 0` of `ℙⁿ⁺¹` as a prime divisor. -/
def hyperplane (i : Fin (n + 1 + 1)) : PrimeDivisor (projectiveSpace k (n + 1)) :=
  spaceChartDivisor (hyperplaneIndex i).1 (AffSpace.coordDivisor k (n + 1) (hyperplaneIndex i).2)

/-- For `i ≠ 0`, the hyperplane `Xᵢ = 0` is the hyperplane `Tᵢ₋₁ = 0` of the chart `0`. -/
theorem hyperplane_of_ne_zero {i : Fin (n + 1 + 1)} (h : i ≠ 0) :
    hyperplane k n i = spaceChartDivisor 0 (AffSpace.coordDivisor k (n + 1) (i.pred h)) := by
  rw [hyperplane, hyperplaneIndex, dite_eq_right h]

/-- The hyperplane `Xᵢ = 0` is not in the chart `i`. -/
theorem hyperplane_notMem (i : Fin (n + 1 + 1)) :
    (hyperplane k n i).1 ∉ Set.range (spaceChart k (n + 1) i) := by
  have h := spaceChartDivisor_coord_notMem (k := k) (hyperplaneIndex i).1 (hyperplaneIndex i).2
  rwa [succAbove_hyperplaneIndex] at h

/-- A prime divisor of `ℙⁿ⁺¹` that is not in the chart `i` is the hyperplane `Xᵢ = 0`. -/
theorem eq_hyperplane_of_notMem {i : Fin (n + 1 + 1)} {P : PrimeDivisor (projectiveSpace k (n + 1))}
    (hP : P.1 ∉ Set.range (spaceChart k (n + 1) i)) : P = hyperplane k n i :=
  eq_spaceChartDivisor_coord_of_notMem (succAbove_hyperplaneIndex i) hP

/-- A prime divisor of `ℙⁿ⁺¹` is the hyperplane `X₀ = 0` or comes from a prime divisor of the chart `0`. -/
theorem eq_hyperplane_zero_or_exists (P : PrimeDivisor (projectiveSpace k (n + 1))) :
    P = hyperplane k n 0 ∨
      ∃ Q : PrimeDivisor (affineSpace k (n + 1)), P = spaceChartDivisor 0 Q := by
  by_cases hP : P.1 ∈ Set.range (spaceChart k (n + 1) 0)
  · exact Or.inr (exists_eq_spaceChartDivisor 0 hP)
  · exact Or.inl (eq_hyperplane_of_notMem hP)

/-- The hyperplane `X₀ = 0` does not come from the chart `0`. -/
theorem hyperplane_zero_ne (Q : PrimeDivisor (affineSpace k (n + 1))) :
    hyperplane k n 0 ≠ spaceChartDivisor 0 Q :=
  fun h => hyperplane_notMem 0 ⟨Q.1, (congrArg Subtype.val h).symm⟩

/-- Let `y` be a point of `ℙⁿ⁺¹` that is not in the chart `i`. Then `y` is a specialization of the generic point of the hyperplane `Xᵢ = 0`. -/
theorem hyperplane_specializes {i : Fin (n + 1 + 1)} {y : (projectiveSpace k (n + 1)).toScheme}
    (hy : y ∉ Set.range (spaceChart k (n + 1) i)) : (hyperplane k n i).1 ⤳ y := by
  obtain ⟨j, z, rfl⟩ := exists_mem_range_spaceChart k (n + 1) y
  have hij : i ≠ j := fun h => hy (h ▸ ⟨z, rfl⟩)
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
  change spaceChart k (n + 1) j z ∉ Set.range (spaceChart k (n + 1) (j.succAbove l)) at hy
  rw [spaceChart_mem_range_iff, not_not] at hy
  have hle : (AffSpace.toPrime (AffSpace.coordDivisor k (n + 1) l).1).asIdeal ≤
      (AffSpace.toPrime z).asIdeal := by
    change Ideal.span {X l} ≤ _
    rw [Ideal.span_singleton_le_iff_mem]
    exact hy
  have hsp := ((PrimeSpectrum.le_iff_specializes (AffSpace.toPrime (AffSpace.coordDivisor k (n + 1) l).1)
    (AffSpace.toPrime z)).mp hle).map (spaceChart k (n + 1) j).continuous
  rw [← eq_hyperplane_of_notMem (spaceChartDivisor_coord_notMem j l)]
  exact hsp

/-- A point of `ℙⁿ⁺¹` is not in the chart `i` exactly when it is a specialization of the generic point of the hyperplane `Xᵢ = 0`. -/
theorem hyperplane_specializes_iff (i : Fin (n + 1 + 1)) (y : (projectiveSpace k (n + 1)).toScheme) :
    (hyperplane k n i).1 ⤳ y ↔ y ∉ Set.range (spaceChart k (n + 1) i) := by
  refine ⟨fun h hy => hyperplane_notMem i (h.mem_open ?_ hy), hyperplane_specializes⟩
  exact (spaceChart k (n + 1) i).opensRange.isOpen

end Hyperplanes

/-! ## The transition from the chart `0` to the chart `1` -/

section Transition

variable (k : Type u) [Field k] (n : ℕ)

/-- The ring `A_(X₀ X₁)` of the open set `X₀ X₁ ≠ 0` of `ℙⁿ⁺¹`. -/
abbrev SpaceAway01 : Type u :=
  Away (grading k (n + 1)) (X 0 * X 1 : MvPolynomial (Fin (n + 1 + 1)) k)

/-- The ring `A_(X₀ X₁)` is a domain, because it is a subring of the localization `A[1 / (X₀ X₁)]`. -/
instance : IsDomain (SpaceAway01 k n) := by
  have hne : (X 0 * X 1 : MvPolynomial (Fin (n + 1 + 1)) k) ≠ 0 :=
    mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)
  have : IsDomain (Localization.Away (X 0 * X 1 : MvPolynomial (Fin (n + 1 + 1)) k)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  exact Function.Injective.isDomain (algebraMap (SpaceAway01 k n) (Localization.Away _))
    fun a b h => val_injective _ h

/-- The open immersion of `Spec A_(X₀ X₁)` onto the open set `X₀ X₁ ≠ 0` of `ℙⁿ⁺¹`. -/
def spaceι01 : Spec (CommRingCat.of (SpaceAway01 k n)) ⟶ PSpace k (n + 1) :=
  Proj.awayι (grading k (n + 1)) (X 0 * X 1)
    (SetLike.mul_mem_graded (X_mem_grading k (n + 1) 0) (X_mem_grading k (n + 1) 1))
    (Nat.lt_add_right 1 one_pos)

/-- The map `spaceι01` is an open immersion. -/
instance : IsOpenImmersion (spaceι01 k n) := by
  unfold spaceι01
  infer_instance

variable {k n}

/-- The rational function on `ℙⁿ⁺¹` given by a polynomial `f` on the chart `0`. -/
def spaceFun (f : SpaceRing k (n + 1)) : FF (projectiveSpace k (n + 1)) :=
  (spaceChartEquiv k (n + 1) 0).symm (algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1))) f)

/-- The map `spaceFun` is multiplicative. -/
theorem spaceFun_mul (f g : SpaceRing k (n + 1)) : spaceFun (f * g) = spaceFun f * spaceFun g := by
  rw [spaceFun, spaceFun, spaceFun, map_mul, map_mul]

/-- The rational function `spaceFun f` of a nonzero polynomial `f` is not zero. -/
theorem spaceFun_ne_zero {f : SpaceRing k (n + 1)} (hf : f ≠ 0) : spaceFun f ≠ 0 := fun h =>
  AffSpace.algebraMap_ne_zero hf
    ((spaceChartEquiv k (n + 1) 0).symm.injective (h.trans (map_zero _).symm))

/-- The rational function `spaceFun (C c)` is the constant `c`. -/
theorem spaceFun_C (c : k) : spaceFun (C c : SpaceRing k (n + 1)) =
    algebraMap k (FF (projectiveSpace k (n + 1))) c := by
  rw [spaceFun, RingEquiv.symm_apply_eq, spaceChartEquiv_algebraMap,
    IsScalarTower.algebraMap_apply k (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1)))]
  rfl

/-- Let `g : A_(Xᵢ) → A_(X₀ X₁)` be the restriction map. Then the function field of `ℙⁿ⁺¹` and the function field of the chart `i` map to the function field of `Spec A_(X₀ X₁)` in the same way, and a polynomial `a` goes to the class of `g a`. -/
theorem exists_spaceChartEquiv_transition (i : Fin (n + 1 + 1))
    (g : Away (grading k (n + 1)) (X i) →+* SpaceAway01 k n)
    (hg : Spec.map (CommRingCat.ofHom g) ≫
      Proj.awayι (grading k (n + 1)) (X i) (X_mem_grading k (n + 1) i) one_pos = spaceι01 k n) :
    ∃ e : FF (affineSpace k (n + 1)) ≃+* (Spec (CommRingCat.of (SpaceAway01 k n))).functionField,
      (∀ φ : FF (projectiveSpace k (n + 1)),
        functionFieldEquivOfIsOpenImmersion (spaceι01 k n) φ = e (spaceChartEquiv k (n + 1) i φ)) ∧
      ∀ a : SpaceRing k (n + 1),
        e (algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1))) a) =
          (Spec (CommRingCat.of (SpaceAway01 k n))).presheaf.germ ⊤ (genericPoint _) trivial
            ((Scheme.ΓSpecIso (CommRingCat.of (SpaceAway01 k n))).inv.hom (g (awayEquiv i a))) := by
  let φJ : CommRingCat.of (SpaceRing k (n + 1)) ⟶ CommRingCat.of (SpaceAway01 k n) :=
    CommRingCat.ofHom (g.comp (awayEquiv i).toRingHom)
  let J : Spec (CommRingCat.of (SpaceAway01 k n)) ⟶ (affineSpace k (n + 1)).toScheme := Spec.map φJ
  have hJ : J ≫ spaceChart k (n + 1) i = spaceι01 k n := by
    rw [← hg]
    change Spec.map φJ ≫ Spec.map (spaceChartRingIso k (n + 1) i).hom ≫ _ = _
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    change g ((awayEquiv i) ((awayEquiv i).symm a)) = g a
    rw [RingEquiv.apply_symm_apply]
  have : IsOpenImmersion (J ≫ spaceChart k (n + 1) i) := by
    rw [hJ]
    infer_instance
  have : IsOpenImmersion J := IsOpenImmersion.of_comp J (spaceChart k (n + 1) i)
  refine ⟨functionFieldEquivOfIsOpenImmersion J, fun φ => ?_, fun a => ?_⟩
  · exact (functionFieldEquivOfIsOpenImmersion_congr _ hJ.symm φ).trans
      (functionFieldEquivOfIsOpenImmersion_comp (spaceChart k (n + 1) i) J φ)
  · refine (functionFieldEquivOfIsOpenImmersion_germ_top J
      ((Scheme.ΓSpecIso (CommRingCat.of (SpaceRing k (n + 1)))).inv.hom a)).trans ?_
    congr 1
    exact (congrArg (fun f => f.hom a) (Scheme.ΓSpecIso_inv_naturality φJ)).symm

/-- The index `(1 : Fin (n + 2)).succAbove l` is `l + 1` for `l ≠ 0`. -/
private theorem one_succAbove_of_ne_zero {l : Fin (n + 1)} (hl : l ≠ 0) :
    (1 : Fin (n + 1 + 1)).succAbove l = l.succ := by
  refine Fin.succAbove_of_le_castSucc _ _ ?_
  rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_one]
  exact Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_iff.mpr hl)

/-- Let `Tⱼ` be the coordinates of the chart `0` and `Sⱼ` the coordinates of the chart `1`. Then `T₀ = 1 / S₀` and `Tₗ = Sₗ / S₀` for `l ≠ 0`. -/
theorem spaceChartEquiv_transition (l : Fin (n + 1)) :
    spaceChartEquiv k (n + 1) 1 (spaceFun (X l)) *
        algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1))) (X 0) =
      algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1))) (AffSpace.oneCoord k n l) := by
  obtain ⟨e0, h0, hc0⟩ := exists_spaceChartEquiv_transition (k := k) (n := n) 0
    (awayMap (grading k (n + 1)) (X_mem_grading k (n + 1) 1) rfl)
    (Proj.SpecMap_awayMap_awayι (grading k (n + 1)) (f_deg := X_mem_grading k (n + 1) 0)
      (hm := one_pos) (g_deg := X_mem_grading k (n + 1) 1) (hx := rfl))
  obtain ⟨e1, h1, hc1⟩ := exists_spaceChartEquiv_transition (k := k) (n := n) 1
    (awayMap (grading k (n + 1)) (X_mem_grading k (n + 1) 0) (mul_comm (X 0) (X 1)))
    (Proj.SpecMap_awayMap_awayι (grading k (n + 1)) (f_deg := X_mem_grading k (n + 1) 1)
      (hm := one_pos) (g_deg := X_mem_grading k (n + 1) 0) (hx := mul_comm (X 0) (X 1)))
  have ht : ∀ f, e1 (spaceChartEquiv k (n + 1) 1 (spaceFun f)) =
      e0 (algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1))) f) := fun f => by
    rw [← h1, h0, spaceFun, RingEquiv.apply_symm_apply]
  have s0 : (0 : Fin (n + 1 + 1)).succAbove l = l.succ := Fin.succAbove_zero_apply l
  have s10 : (1 : Fin (n + 1 + 1)).succAbove 0 = 0 := Fin.succAbove_ne_zero_zero one_ne_zero
  apply e1.injective
  rw [map_mul, ht, hc0, hc1, awayEquiv_X, awayEquiv_X, ← map_mul, ← map_mul]
  by_cases hl : l = 0
  · subst hl
    have hA : awayMap (grading k (n + 1)) (X_mem_grading k (n + 1) 1)
        (rfl : (X 0 * X 1 : MvPolynomial (Fin (n + 1 + 1)) k) = X 0 * X 1) (awayCoord 0 0) *
        awayMap (grading k (n + 1)) (X_mem_grading k (n + 1) 0) (mul_comm (X 0) (X 1))
          (awayCoord 1 0) = 1 := by
      apply val_injective
      simp only [val_mul, val_one, awayCoord, awayMap_mk, Away.val_mk, Localization.mk_mul, s0,
        s10, Fin.succ_zero_eq_one]
      rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp only [Submonoid.coe_mul, OneMemClass.coe_one]; ring⟩
    rw [hA, AffSpace.oneCoord, Function.update_self, map_one, map_one, map_one]
    exact (map_one e1).symm
  · have hB : awayMap (grading k (n + 1)) (X_mem_grading k (n + 1) 1)
        (rfl : (X 0 * X 1 : MvPolynomial (Fin (n + 1 + 1)) k) = X 0 * X 1) (awayCoord 0 l) *
        awayMap (grading k (n + 1)) (X_mem_grading k (n + 1) 0) (mul_comm (X 0) (X 1))
          (awayCoord 1 0) =
        awayMap (grading k (n + 1)) (X_mem_grading k (n + 1) 0) (mul_comm (X 0) (X 1))
          (awayCoord 1 l) := by
      apply val_injective
      simp only [val_mul, awayCoord, awayMap_mk, Away.val_mk, Localization.mk_mul, s0, s10,
        one_succAbove_of_ne_zero hl]
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp only [Submonoid.coe_mul, OneMemClass.coe_one]; ring⟩
    rw [hB, AffSpace.oneCoord, Function.update_of_ne hl, hc1, awayEquiv_X]

/-- In the coordinates `Sⱼ` of the chart `1`, a polynomial `f` on the chart `0` is `f (1 / S₀, S₁ / S₀, ..., Sₙ / S₀)`. -/
theorem spaceChartEquiv_one_spaceFun (f : SpaceRing k (n + 1)) :
    spaceChartEquiv k (n + 1) 1 (spaceFun f) =
      aeval (fun l => algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1)))
        (AffSpace.oneCoord k n l) *
          (algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1))) (X 0))⁻¹) f := by
  have hu : algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1))) (X 0) ≠ 0 :=
    AffSpace.algebraMap_ne_zero (X_ne_zero 0)
  let τ : SpaceRing k (n + 1) →+* FF (affineSpace k (n + 1)) :=
    ((spaceChartEquiv k (n + 1) 0).symm.trans (spaceChartEquiv k (n + 1) 1)).toRingHom.comp
      (algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1))))
  have hτ : ∀ f, τ f = spaceChartEquiv k (n + 1) 1 (spaceFun f) := fun _ => rfl
  have h : τ = (aeval (fun l => algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1)))
      (AffSpace.oneCoord k n l) *
        (algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1))) (X 0))⁻¹)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun l => ?_)
    · rw [hτ, spaceFun_C, spaceChartEquiv_algebraMap]
      simp
    · rw [hτ]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      exact (eq_mul_inv_iff_mul_eq₀ hu).mpr (spaceChartEquiv_transition l)
  rw [← hτ, h]
  rfl

end Transition

/-! ## Divisors on the projective space -/

section Divisors

variable {k : Type u} [Field k] {n : ℕ}

/-- The order of `spaceFun f` along a prime divisor `Q` of the chart `0` is the order of `f` along `Q`. -/
theorem ordAt_spaceFun_spaceChartDivisor (f : SpaceRing k (n + 1))
    (Q : PrimeDivisor (affineSpace k (n + 1))) :
    ordAt (spaceFun f) (spaceChartDivisor 0 Q) =
      ordAt (algebraMap (SpaceRing k (n + 1)) (FF (affineSpace k (n + 1))) f) Q := by
  rw [ordAt_spaceChartDivisor, spaceFun, RingEquiv.apply_symm_apply]

/-- A nonzero polynomial `f` of total degree `d` on the chart `0` has order `-d` along the hyperplane `X₀ = 0`. -/
theorem ordAt_spaceFun_hyperplane_zero {f : SpaceRing k (n + 1)} (hf : f ≠ 0) :
    ordAt (spaceFun f) (hyperplane k n 0) = -(f.totalDegree : ℤ) := by
  change ordAt _ (spaceChartDivisor 1 (AffSpace.coordDivisor k (n + 1) 0)) = _
  rw [ordAt_spaceChartDivisor, spaceChartEquiv_one_spaceFun, AffSpace.ordAt_aeval_inv_coordDivisor hf]

/-- Let `p` generate the prime ideal of a prime divisor `Q` of the chart `0`. Then the divisor of `spaceFun p` is `Q - d H`, where `d` is the total degree of `p` and `H` is the hyperplane `X₀ = 0`. -/
theorem isDivOn_spaceFun {Q : PrimeDivisor (affineSpace k (n + 1))} {p : SpaceRing k (n + 1)}
    (h : Ideal.span {p} = (AffSpace.toPrime Q.1).asIdeal) :
    IsDivOn (Finsupp.single (spaceChartDivisor 0 Q) 1 -
      (p.totalDegree : ℤ) • Finsupp.single (hyperplane k n 0) 1) (spaceFun p) Set.univ := by
  classical
  have hp := AffSpace.ne_zero_of_span_eq h
  refine ⟨spaceFun_ne_zero hp, fun P _ => ?_⟩
  rcases eq_hyperplane_zero_or_exists P with rfl | ⟨Q', rfl⟩
  · rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne' (hyperplane_zero_ne Q).symm, ordAt_spaceFun_hyperplane_zero hp]
    simp
  · rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne' (hyperplane_zero_ne Q'),
      ordAt_spaceFun_spaceChartDivisor, ← (AffSpace.isDivOn_algebraMap h).2 Q' trivial,
      Finsupp.single_apply, Finsupp.single_apply, (spaceChartDivisor_injective 0).eq_iff]
    simp

/-- Each prime divisor of `ℙⁿ` is the divisor of a rational function on the chart `i`. -/
theorem exists_isDivOn_single_spaceChart {m : ℕ} (i : Fin (m + 1))
    (P : PrimeDivisor (projectiveSpace k m)) :
    ∃ φ, IsDivOn (Finsupp.single P 1) φ (Set.range (spaceChart k m i)) := by
  classical
  by_cases hP : P.1 ∈ Set.range (spaceChart k m i)
  · obtain ⟨Q, rfl⟩ := exists_eq_spaceChartDivisor i hP
    have hD := AffSpace.isDivOn_algebraMap (AffSpace.span_gen Q)
    refine ⟨(spaceChartEquiv k m i).symm
        (algebraMap (SpaceRing k m) (FF (affineSpace k m)) (AffSpace.gen Q)),
      fun h => hD.1 ((spaceChartEquiv k m i).symm.injective (h.trans (map_zero _).symm)),
      fun P' hP' => ?_⟩
    obtain ⟨Q', rfl⟩ := exists_eq_spaceChartDivisor i hP'
    rw [ordAt_spaceChartDivisor, RingEquiv.apply_symm_apply, ← hD.2 Q' trivial,
      Finsupp.single_apply, Finsupp.single_apply, (spaceChartDivisor_injective i).eq_iff]
  · refine ⟨1, one_ne_zero, fun P' hP' => ?_⟩
    rw [ordAt_one, Finsupp.single_eq_of_ne']
    rintro rfl
    exact hP hP'

/-- Each divisor of `ℙⁿ` is Cartier. -/
theorem isCartier_projectiveSpace {m : ℕ} (D : Divisor ℤ (projectiveSpace k m)) : IsCartier D :=
  fun x => by
    obtain ⟨i, hi⟩ := exists_mem_range_spaceChart k m x
    obtain ⟨φ, hφ⟩ := exists_isDivOn_of_single (exists_isDivOn_single_spaceChart i) D
    exact ⟨(spaceChart k m i).opensRange, hi, φ, hφ⟩

/-- The zero divisor is the divisor of `1`. -/
private theorem isDivOn_zero_one {X : NormalVariety k} : IsDivOn (0 : Divisor ℤ X) 1 Set.univ :=
  ⟨one_ne_zero, fun P _ => by rw [Finsupp.zero_apply, ordAt_one]⟩

/-! ## The degree of a divisor -/

open Classical in
/-- The degree of a prime divisor of `ℙⁿ⁺¹`. It is the total degree of a generator of the prime ideal on the chart `0`, and `1` for the hyperplane `X₀ = 0`. -/
def primeSpaceDegree (P : PrimeDivisor (projectiveSpace k (n + 1))) : ℕ :=
  if h : ∃ Q, P = spaceChartDivisor 0 Q then (AffSpace.gen h.choose).totalDegree else 1

variable (k n) in
/-- The degree of a divisor of `ℙⁿ⁺¹`. -/
def spaceDegree : Divisor ℤ (projectiveSpace k (n + 1)) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun P => (primeSpaceDegree P : ℤ)

/-- The degree of `m P` is `m` times the degree of the prime divisor `P`. -/
theorem spaceDegree_single (P : PrimeDivisor (projectiveSpace k (n + 1))) (m : ℤ) :
    spaceDegree k n (Finsupp.single P m) = m * primeSpaceDegree P := by
  rw [spaceDegree, Finsupp.linearCombination_single, smul_eq_mul]

/-- Let `p` generate the prime ideal of a prime divisor `Q` of the chart `0`. Then the degree of `Q` is the total degree of `p`. -/
theorem primeSpaceDegree_spaceChartDivisor {Q : PrimeDivisor (affineSpace k (n + 1))}
    {p : SpaceRing k (n + 1)} (h : Ideal.span {p} = (AffSpace.toPrime Q.1).asIdeal) :
    primeSpaceDegree (spaceChartDivisor 0 Q) = p.totalDegree := by
  have h' : ∃ Q', spaceChartDivisor (k := k) (n := n + 1) 0 Q = spaceChartDivisor 0 Q' := ⟨Q, rfl⟩
  rw [primeSpaceDegree, dite_eq_left_of_eq_true (eq_true h'),
    ← spaceChartDivisor_injective 0 h'.choose_spec]
  exact AffSpace.totalDegree_gen h

/-- The degree of the hyperplane `X₀ = 0` is one. -/
theorem primeSpaceDegree_hyperplane_zero : primeSpaceDegree (hyperplane k n 0) = 1 := by
  have h : ¬∃ Q, hyperplane k n 0 = spaceChartDivisor 0 Q := fun ⟨Q, hQ⟩ => hyperplane_zero_ne Q hQ
  rw [primeSpaceDegree, dite_eq_right_of_eq_false (eq_false h)]

/-- The degree of each hyperplane `Xᵢ = 0` is one. -/
theorem spaceDegree_hyperplane (i : Fin (n + 1 + 1)) :
    spaceDegree k n (Finsupp.single (hyperplane k n i) 1) = 1 := by
  rw [spaceDegree_single, one_mul]
  by_cases hi : i = 0
  · subst hi
    exact congrArg Nat.cast primeSpaceDegree_hyperplane_zero
  · rw [hyperplane_of_ne_zero hi, primeSpaceDegree_spaceChartDivisor (p := X (i.pred hi)) rfl,
      totalDegree_X, Nat.cast_one]

/-- The divisor of `spaceFun f` for a nonzero polynomial `f` has degree zero. The proof factors `f` into prime polynomials. -/
theorem exists_isDivOn_spaceFun {f : SpaceRing k (n + 1)} (hf : f ≠ 0) :
    ∃ D, IsDivOn D (spaceFun f) Set.univ ∧ spaceDegree k n D = 0 := by
  revert hf
  refine UniqueFactorizationMonoid.induction_on_prime f (fun h => absurd rfl h) ?_ ?_
  · intro x hx hx0
    obtain ⟨c, -, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hx
    refine ⟨0, ⟨spaceFun_ne_zero hx0, fun P _ => ?_⟩, map_zero _⟩
    rw [spaceFun_C, ordAt_algebraMap, Finsupp.zero_apply]
  · intro a p ha hp ih _
    obtain ⟨D, hD, hD0⟩ := ih ha
    refine ⟨_ + D,
      spaceFun_mul p a ▸ (isDivOn_spaceFun (Q := AffSpace.primeDivisorOf hp) rfl).mul hD, ?_⟩
    rw [map_add, hD0, add_zero, map_sub, map_zsmul, spaceDegree_single, spaceDegree_single,
      primeSpaceDegree_spaceChartDivisor (Q := AffSpace.primeDivisorOf hp) rfl,
      primeSpaceDegree_hyperplane_zero]
    simp

/-- The divisor of a rational function on `ℙⁿ⁺¹` has degree zero. -/
theorem spaceDegree_eq_zero_of_isDivOn {D : Divisor ℤ (projectiveSpace k (n + 1))}
    {φ : FF (projectiveSpace k (n + 1))} (h : IsDivOn D φ Set.univ) : spaceDegree k n D = 0 := by
  obtain ⟨a, b, hb, hab⟩ :=
    IsFractionRing.div_surjective (A := SpaceRing k (n + 1)) (spaceChartEquiv k (n + 1) 0 φ)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hab
    exact h.1 ((spaceChartEquiv k (n + 1) 0).injective (hab.symm.trans (map_zero _).symm))
  obtain ⟨Da, hDa, hDa0⟩ := exists_isDivOn_spaceFun ha0
  obtain ⟨Db, hDb, hDb0⟩ := exists_isDivOn_spaceFun hb0
  have hφ : φ * spaceFun b = spaceFun a := by
    apply (spaceChartEquiv k (n + 1) 0).injective
    rw [map_mul, spaceFun, spaceFun, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, ← hab,
      div_mul_cancel₀ _ (AffSpace.algebraMap_ne_zero hb0)]
  have h1 := h.mul hDb
  rw [hφ] at h1
  have h2 : D + Db = Da := Finsupp.ext fun P => (h1.2 P trivial).trans (hDa.2 P trivial).symm
  have h3 := congrArg (spaceDegree k n) h2
  rwa [map_add, hDa0, hDb0, add_zero] at h3

/-- A principal divisor of `ℙⁿ⁺¹` has degree zero. -/
theorem spaceDegree_eq_zero_of_isPrincipal {D : Divisor ℤ (projectiveSpace k (n + 1))}
    (h : IsPrincipal D) : spaceDegree k n D = 0 :=
  let ⟨_, hφ⟩ := h
  spaceDegree_eq_zero_of_isDivOn hφ

/-- A prime divisor `P` of `ℙⁿ⁺¹` is linearly equivalent to `deg P · H`, where `H` is the hyperplane `X₀ = 0`. -/
theorem isPrincipal_single_sub_hyperplane (P : PrimeDivisor (projectiveSpace k (n + 1))) :
    IsPrincipal (Finsupp.single P 1 -
      (primeSpaceDegree P : ℤ) • Finsupp.single (hyperplane k n 0) 1) := by
  rcases eq_hyperplane_zero_or_exists P with rfl | ⟨Q, rfl⟩
  · rw [primeSpaceDegree_hyperplane_zero, Nat.cast_one, one_smul, sub_self]
    exact ⟨1, isDivOn_zero_one⟩
  · rw [primeSpaceDegree_spaceChartDivisor (AffSpace.span_gen Q)]
    exact ⟨_, isDivOn_spaceFun (AffSpace.span_gen Q)⟩

/-- Each divisor `D` of `ℙⁿ⁺¹` is linearly equivalent to `deg D · H`, where `H` is the hyperplane `X₀ = 0`. -/
theorem isPrincipal_sub_spaceDegree (D : Divisor ℤ (projectiveSpace k (n + 1))) :
    IsPrincipal (D - spaceDegree k n D • Finsupp.single (hyperplane k n 0) 1) := by
  induction D using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, zero_smul, sub_zero]
    exact ⟨1, isDivOn_zero_one⟩
  | add D D' hD hD' =>
    obtain ⟨φ, hφ⟩ := hD
    obtain ⟨ψ, hψ⟩ := hD'
    refine ⟨φ * ψ, ?_⟩
    convert hφ.mul hψ using 1
    rw [map_add, add_smul]
    abel
  | single P m =>
    obtain ⟨φ, hφ⟩ := isPrincipal_single_sub_hyperplane P
    refine ⟨φ ^ m, ?_⟩
    convert hφ.zpow m using 1
    rw [spaceDegree_single, smul_sub, smul_smul, Finsupp.smul_single_one, Finsupp.smul_single_one]

/-- Two divisors of `ℙⁿ⁺¹` are linearly equivalent exactly when they have the same degree. -/
theorem isPrincipal_sub_iff_spaceDegree (D D' : Divisor ℤ (projectiveSpace k (n + 1))) :
    IsPrincipal (D - D') ↔ spaceDegree k n D = spaceDegree k n D' := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := spaceDegree_eq_zero_of_isPrincipal h
    rwa [map_sub, sub_eq_zero] at h1
  · obtain ⟨φ, hφ⟩ := isPrincipal_sub_spaceDegree D
    obtain ⟨ψ, hψ⟩ := isPrincipal_sub_spaceDegree D'
    refine ⟨φ * ψ⁻¹, ?_⟩
    convert hφ.mul (hψ.zpow (-1)) using 1
    · rw [h, neg_smul, one_smul]
      abel
    · rw [zpow_neg_one]

end Divisors

/-! ## Ampleness of a hyperplane -/

section Ample

variable {k : Type u} [Field k] {n : ℕ}

/-- The hyperplane `Xᵢ = 0` minus the hyperplane `X₀ = 0` is a principal divisor. -/
theorem exists_isDivOn_hyperplane_sub (i : Fin (n + 1 + 1)) :
    ∃ φ, IsDivOn (Finsupp.single (hyperplane k n i) 1 - Finsupp.single (hyperplane k n 0) 1) φ
      Set.univ := by
  by_cases hi : i = 0
  · subst hi
    exact ⟨1, (sub_self (Finsupp.single (hyperplane k n 0) (1 : ℤ))).symm ▸ isDivOn_zero_one⟩
  · have h := isDivOn_spaceFun (k := k) (Q := AffSpace.coordDivisor k (n + 1) (i.pred hi))
      (p := X (i.pred hi)) rfl
    rw [totalDegree_X, Nat.cast_one, one_smul, ← hyperplane_of_ne_zero hi] at h
    exact ⟨_, h⟩

/-- The hyperplane `H` given by `X₀ = 0` is ample relative to the structure morphism `ℙⁿ⁺¹ → Spec k`. Near a point of the chart `i` a section of `H` with the divisor `Xᵢ = 0` works, and its nonvanishing locus is the chart `i`. -/
theorem isRelAmple_hyperplane :
    IsRelAmple (Finsupp.single (hyperplane k n 0) 1) (projectiveSpace k (n + 1)).str := by
  classical
  have : IsAffine (affineSpace k (n + 1)).toScheme :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (SpaceRing k (n + 1)))))
  refine ⟨isCartier_projectiveSpace _, fun V _ => ⟨isCartier_projectiveSpace _, fun x hx => ?_⟩⟩
  have hW : ∀ y, y ∈ (projectiveSpace k (n + 1)).str ⁻¹ᵁ V := fun y => by
    change (projectiveSpace k (n + 1)).str y ∈ V
    rw [Subsingleton.elim ((projectiveSpace k (n + 1)).str y) ((projectiveSpace k (n + 1)).str x)]
    exact hx
  obtain ⟨i, hi⟩ := exists_mem_range_spaceChart k (n + 1) x
  obtain ⟨φ, hφ⟩ := exists_isDivOn_hyperplane_sub (k := k) i
  have hN : nonvanishing (Finsupp.single (hyperplane k n i) 1)
      ((projectiveSpace k (n + 1)).str ⁻¹ᵁ V) = Set.range (spaceChart k (n + 1) i) := by
    ext y
    rw [mem_nonvanishing_single_iff_not_specializes, hyperplane_specializes_iff, not_not]
    exact and_iff_right (hW y)
  refine ⟨1, one_pos, φ, Finsupp.single (hyperplane k n i) 1, ?_, fun P _ => ?_, ?_,
    (spaceChart k (n + 1) i).opensRange, isAffineOpen_opensRange _, ?_⟩
  · rw [Nat.cast_one, one_smul]
    exact hφ.mono (Set.subset_univ _)
  · rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  · rw [hN]
    exact hi
  · rw [hN]
    rfl

/-- The projective space `ℙⁿ⁺¹` is projective. -/
theorem isProjective_projectiveSpace : IsProjective (projectiveSpace k (n + 1)) :=
  ⟨isProper_projectiveSpace k (n + 1), Finsupp.single (hyperplane k n 0) 1, isRelAmple_hyperplane⟩

end Ample

end MinimalModel
