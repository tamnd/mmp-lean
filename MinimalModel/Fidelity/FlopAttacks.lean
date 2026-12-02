/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.FlopStep
import MinimalModel.Fidelity.FlopSpaceCurveDot
import MinimalModel.Fidelity.ProjectiveSpaceSections

/-!
# The attacks (2) and (3) on `KltFlips`, the check F4 for S30

Let `X` be the small resolution of the projective quadric cone, with the contraction `f : X ⟶ Z` of the curve `C` and the pair `A = (X, ¾ D₂ + ¾ D₄)` of `MinimalModel/Fidelity/FlopStep.lean`. The attack (2) on `KltFlips` takes `B = A` and `g = f`. The attack (3) takes `B = (Z, Δ_Z)` and `g` the identity of `Z`. This file shows that both fail for the flop: `K + Δ` is not ample over `f`, and `K_Z + Δ_Z` is not ample over the identity.

* The curve `C` is the axis `V₀` of the chart `4` (`V = (x, y / z, 1 / z)`) and the axis `U₁` of the chart `5` (`U = (x y / z, 1 / x, x / z)`). Let `χ` be a rational function with divisor `E - a D₃ - b D₄` near the charts `4` and `5`, with `E ≥ 0` there. Then `χ V₂ᵇ = p₄` and `χ U₁ᵃ U₂ᵇ = p₅` are polynomials of the two charts, with divisor `E`, and `p₅ = p₄ V₀ᵇ⁻ᵃ` (`MinimalModel.exists_flopFn_of_isDivOn`).
* Let `E` vanish along no prime divisor through `C`. On `C`, `p₄` and `p₅` restrict to nonzero polynomials in `t = V₀` and `s = U₁ = 1 / t`, so `b ≤ a` (`MinimalModel.le_of_isDivOn_flop`). Let `E` vanish along no prime divisor through each point of `C`. Then both restrictions are nonzero constants, so `a = b` (`MinimalModel.eq_of_isDivOn_flop`).
* The degree `d(D) = a(D) - b(D)` of the class `a D₃ + b D₄` of `D` (`MinimalModel.flopDegInt`, `MinimalModel.flopDegR`) is zero on principal divisors, nonnegative on `f`-ample divisors (`MinimalModel.flopDegInt_nonneg_of_isRelAmple`), and `-3/2` on `K + ¾ D₂ + ¾ D₄` (`MinimalModel.flopDegR_flopPairA_KΔ`). So `K + Δ` is not ample over `f` (`MinimalModel.not_isRAmpleOver_flopPairA_KΔ`): the attack (2) fails.
* Each prime divisor of `X` maps to a prime divisor of `Z` (`MinimalModel.flopPrimeMap`), and the pullback of divisors along `f` keeps principal divisors (`MinimalModel.IsPrincipal.flopPull`). The pullback of a divisor that is ample over the identity of `Z` has degree zero, since it is trivial near the whole curve `C` (`MinimalModel.flopDegInt_flopPullInt_eq_zero_of_isRelAmple`). The pullback of `K_Z + Δ_Z` has degree `n - 3/2` for an integer `n`. So `K_Z + Δ_Z` is not ample over the identity (`MinimalModel.not_isRAmpleOver_id_of_flopPairA`, `MinimalModel.not_isRAmpleOver_id_of_isStrictTransform`): the attack (3) fails.
-/

universe u

open AlgebraicGeometry CategoryTheory Order MvPolynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## Two facts on polynomials -/

section Poly

/-- Let `t s = 1` with `t` transcendental. If `Q(s) = P(t) tᵐ` with `m ≥ 1`, then `P = 0`: the reflection of `Q` would have degree more than the degree of `Q`. -/
theorem eq_zero_of_eval₂_eq_mul_pow {K : Type*} [Field K] (ι : k →+* K) {t s : K}
    (hts : t * s = 1) (ht : ∀ q : Polynomial k, Polynomial.eval₂ ι t q = 0 → q = 0)
    {P Q : Polynomial k} {m : ℕ} (hm : 1 ≤ m)
    (h : Polynomial.eval₂ ι s Q = Polynomial.eval₂ ι t P * t ^ m) : P = 0 := by
  let : Invertible s := ⟨t, hts, by rw [mul_comm]; exact hts⟩
  have hr : Polynomial.eval₂ ι t (Q.reflect Q.natDegree) * s ^ Q.natDegree =
      Polynomial.eval₂ ι s Q :=
    Polynomial.eval₂_reflect_mul_pow ι s _ Q le_rfl
  have hp : (t * s) ^ Q.natDegree = 1 := by rw [hts, one_pow]
  have he : Polynomial.eval₂ ι t
      (Q.reflect Q.natDegree - P * Polynomial.X ^ (m + Q.natDegree)) = 0 := by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
    linear_combination (-(Polynomial.eval₂ ι t (Q.reflect Q.natDegree))) * hp +
      t ^ Q.natDegree * (hr.trans h)
  have hR := sub_eq_zero.mp (ht _ he)
  by_contra hP
  have h1 := Polynomial.natDegree_reflect_le (N := Q.natDegree) (p := Q)
  rw [hR, Polynomial.natDegree_mul_X_pow (n := m + Q.natDegree) hP, max_self] at h1
  omega

/-- Let `t` be transcendental. If `c' = c tᵐ` with `m ≥ 1` for two constants `c` and `c'`, then `c = 0`. -/
theorem eq_zero_of_algebraMap_eq_mul_pow {K : Type*} [Field K] (ι : k →+* K) {t : K}
    (ht : ∀ q : Polynomial k, Polynomial.eval₂ ι t q = 0 → q = 0) {c c' : k} {m : ℕ}
    (hm : 1 ≤ m) (h : ι c' = ι c * t ^ m) : c = 0 := by
  have he : Polynomial.eval₂ ι t (Polynomial.C c' - Polynomial.C c * Polynomial.X ^ m) = 0 := by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, h, sub_self]
  have h0 : (Polynomial.C c' - Polynomial.C c * Polynomial.X ^ m).coeff m =
      (0 : Polynomial k).coeff m := by
    rw [ht _ he]
  rw [Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow,
    ite_eq_right (show m ≠ 0 by omega), ite_eq_left rfl, Polynomial.coeff_zero, zero_sub,
    neg_eq_zero] at h0
  exact h0

end Poly

/-! ## Polynomials of a chart near an axis -/

namespace SpaceChart

section Axis

variable {n : ℕ} {V : NormalVariety k} (φ : SpaceChart n V)

/-- Let `x` be the axis `l` of the chart. The residue at `x` of a polynomial `f` of the chart is the restriction of `f` to the axis, evaluated at the residue `u` of the coordinate `Tₗ`. -/
theorem residue_germ_axisPoint {x : V.toScheme} {l : Fin n} (hx : x = φ.hom (axisPoint k n l))
    (f : SpaceRing k n) :
    V.toScheme.residue x (φ.germ _ (specializes_of_eq hx) f) =
      Polynomial.eval₂ (V.toResidueField x)
        (V.toScheme.residue x (φ.germ _ (specializes_of_eq hx) (MvPolynomial.X l)))
        (axisMap k n l f) := by
  have key : (V.toScheme.residue x).hom.comp (φ.germ _ (specializes_of_eq hx)) =
      (Polynomial.eval₂RingHom (V.toResidueField x)
        (V.toScheme.residue x (φ.germ _ (specializes_of_eq hx) (MvPolynomial.X l)))).comp
        (axisMap k n l).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · change V.toScheme.residue x (φ.germ _ _ (MvPolynomial.C c)) =
        Polynomial.eval₂ _ _ (axisMap k n l (MvPolynomial.C c))
      have hC : axisMap k n l (MvPolynomial.C c) = algebraMap k (Polynomial k) c :=
        MvPolynomial.aeval_C _ _
      rw [residue_germ_C, hC, Polynomial.algebraMap_eq, Polynomial.eval₂_C]
    · change V.toScheme.residue x (φ.germ _ _ (MvPolynomial.X i)) =
        Polynomial.eval₂ _ _ (axisMap k n l (MvPolynomial.X i))
      rw [axisMap_X]
      split_ifs with hi
      · rw [Polynomial.eval₂_X, hi]
      · rw [Polynomial.eval₂_zero]
        subst hx
        exact (φ.residue_germ_eq_zero_iff _ rfl _).mpr
          (show MvPolynomial.X i ∈ RingHom.ker (axisMap k n l) from
            RingHom.mem_ker.mpr (by rw [axisMap_X, ite_eq_right hi]))
  exact DFunLike.congr_fun key f

/-- Let `x` be the axis `l` of the chart. The residue at `x` of the coordinate `Tₗ` is transcendental. -/
theorem eq_zero_of_eval₂_residue_axis {x : V.toScheme} {l : Fin n}
    (hx : x = φ.hom (axisPoint k n l)) (q : Polynomial k)
    (hq : Polynomial.eval₂ (V.toResidueField x)
      (V.toScheme.residue x (φ.germ _ (specializes_of_eq hx) (MvPolynomial.X l))) q = 0) :
    q = 0 := by
  have hπq : axisMap k n l (Polynomial.aeval (MvPolynomial.X l : SpaceRing k n) q) = q := by
    rw [← Polynomial.aeval_algHom_apply, axisMap_X, ite_eq_left rfl, Polynomial.aeval_X_left_apply]
  rw [← hπq, ← φ.residue_germ_axisPoint hx] at hq
  rw [← hπq]
  subst hx
  have hm : Polynomial.aeval (MvPolynomial.X l : SpaceRing k n) q ∈ RingHom.ker (axisMap k n l) :=
    (φ.residue_germ_eq_zero_iff _ rfl _).mp hq
  exact RingHom.mem_ker.mp hm

/-- Let `p` be a nonzero polynomial of the chart with order zero along each prime divisor through the point `y` of the chart. Then `p` is a unit at `y`. -/
theorem notMem_of_ordAt_eq_zero (y : (affineSpace k n).toScheme) {p : SpaceRing k n}
    (hp : p ≠ 0) (h : ∀ P : PrimeDivisor V, P.1 ⤳ φ.hom y → ordAt (φ.fn p) P = 0) :
    p ∉ (AffSpace.toPrime y).asIdeal := by
  intro hm
  have hne : φ.fn p ≠ 0 := φ.fn_ne_zero hp
  have hinv : (φ.fn p)⁻¹ ∈ stalkSubring (φ.hom y) :=
    φ.isHartogsAt_hom y _ (inv_ne_zero hne) fun P hP => by
      have : ordAt (φ.fn p)⁻¹ P = 0 := by
        rw [← zpow_neg_one, ordAt_zpow hne, h P hP, mul_zero]
      exact this.ge
  obtain ⟨s, hs⟩ := hinv
  have hu : φ.germ y (specializes_refl _) p * s = 1 :=
    PlaneChart.algebraMap_stalk_injective (φ.hom y) (by
      rw [map_mul, algebraMap_germ, hs, mul_inv_cancel₀ hne, map_one])
  exact ((IsUnit.of_mul_eq_one _ hu).map (V.toScheme.residue _).hom).ne_zero
    ((φ.residue_germ_eq_zero_iff y rfl p).mpr hm)

/-- Let `p` be a nonzero polynomial of the chart with order zero along each prime divisor through the axis `l`. Then the restriction of `p` to the axis is nonzero. -/
theorem axisMap_ne_zero {x : V.toScheme} {l : Fin n} (hx : x = φ.hom (axisPoint k n l))
    {p : SpaceRing k n} (hp : p ≠ 0) (h : ∀ P : PrimeDivisor V, P.1 ⤳ x → ordAt (φ.fn p) P = 0) :
    axisMap k n l p ≠ 0 := by
  intro h0
  subst hx
  exact φ.notMem_of_ordAt_eq_zero _ hp h
    (show p ∈ RingHom.ker (axisMap k n l) from RingHom.mem_ker.mpr h0)

/-- Let `p` be a nonzero polynomial of the chart with order zero along each prime divisor through each point of the axis `l`. Then the restriction of `p` to the axis is a unit: a nonzero constant. -/
theorem isUnit_axisMap {l : Fin n} {p : SpaceRing k n} (hp : p ≠ 0)
    (h : ∀ y, φ.hom (axisPoint k n l) ⤳ φ.hom y →
      ∀ P : PrimeDivisor V, P.1 ⤳ φ.hom y → ordAt (φ.fn p) P = 0) :
    IsUnit (axisMap k n l p) := by
  by_contra hu
  obtain ⟨M, hM, hpM⟩ :=
    exists_max_ideal_of_mem_nonunits (show axisMap k n l p ∈ nonunits _ from hu)
  have := hM.isPrime
  let y : (affineSpace k n).toScheme :=
    (⟨M.comap (axisMap k n l), inferInstance⟩ : PrimeSpectrum (SpaceRing k n))
  have hle : AffSpace.toPrime (axisPoint k n l) ≤ AffSpace.toPrime y :=
    (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp fun f hf => by
      have hf' : f ∈ RingHom.ker (axisMap k n l) := hf
      show f ∈ M.comap (axisMap k n l)
      rw [Ideal.mem_comap, RingHom.mem_ker.mp hf']
      exact M.zero_mem
  have hsp := ((PrimeSpectrum.le_iff_specializes _ _).mp hle).map φ.hom.continuous
  exact φ.notMem_of_ordAt_eq_zero y hp (h y hsp)
    (show p ∈ M.comap (axisMap k n l) from Ideal.mem_comap.mpr hpM)

/-- Let `x` specialize to points of three charts, and let `f₁ = f₂ f₃ᵐ` as rational functions. Then the same holds for the residues of the germs at `x`. -/
theorem residue_germ_mul_pow {n₁ n₂ n₃ : ℕ} (φ₁ : SpaceChart n₁ V) (φ₂ : SpaceChart n₂ V)
    (φ₃ : SpaceChart n₃ V) {x : V.toScheme} {y₁ : (affineSpace k n₁).toScheme}
    {y₂ : (affineSpace k n₂).toScheme} {y₃ : (affineSpace k n₃).toScheme}
    (h₁ : x ⤳ φ₁.hom y₁) (h₂ : x ⤳ φ₂.hom y₂) (h₃ : x ⤳ φ₃.hom y₃) {f₁ : SpaceRing k n₁}
    {f₂ : SpaceRing k n₂} {f₃ : SpaceRing k n₃} {m : ℕ}
    (h : φ₁.fn f₁ = φ₂.fn f₂ * φ₃.fn f₃ ^ m) :
    V.toScheme.residue x (φ₁.germ y₁ h₁ f₁) =
      V.toScheme.residue x (φ₂.germ y₂ h₂ f₂) * V.toScheme.residue x (φ₃.germ y₃ h₃ f₃) ^ m := by
  have : φ₁.germ y₁ h₁ f₁ = φ₂.germ y₂ h₂ f₂ * φ₃.germ y₃ h₃ f₃ ^ m :=
    PlaneChart.algebraMap_stalk_injective x (by
      rw [map_mul, map_pow, algebraMap_germ, algebraMap_germ, algebraMap_germ]
      exact h)
  rw [this, map_mul, map_pow]

/-- A nonzero rational function with no pole on the chart is a polynomial of the chart. -/
theorem exists_fn_eq {F : FF V} (hF : F ≠ 0) (h : ∀ Q, 0 ≤ ordAt F (φ.divisor Q)) :
    ∃ p, φ.fn p = F := by
  obtain ⟨p, hp⟩ := AffSpace.exists_algebraMap_eq_of_ordAt_nonneg
    ((map_ne_zero φ.equiv).mpr hF) fun Q => by
      rw [← φ.ordAt_divisor]
      exact h Q
  exact ⟨p, by rw [SpaceChart.fn, hp, RingEquiv.symm_apply_apply]⟩

end Axis

end SpaceChart

/-! ## The charts `4` and `5` near the curve `C` -/

section Charts

/-- The coordinate `Tₗ` of the chart `c` has divisor `Dₓ` on the chart, with `x = flopIdx c l`. -/
theorem ordAt_flopFn_X (c : Fin 6) (l : Fin 3) (x : Fin 5) (hx : flopIdx c l = x)
    {P : PrimeDivisor (flopSpace k)} (hP : P.1 ∈ Set.range (flopChart k c)) :
    ordAt ((flopSpaceChart k c).fn (X l)) P = Finsupp.single (flopTorusPrime k x) (1 : ℤ) P := by
  obtain ⟨Q, rfl⟩ := (flopSpaceChart k c).exists_eq_divisor hP
  rw [single_flopTorusPrime_divisor c l x hx Q]
  exact ordAt_flopCoord_divisor c l Q

/-- A torus divisor `Dₓ` that is no coordinate plane of the chart `c` has coefficient zero on the chart. -/
theorem single_flopTorusPrime_eq_zero_of_mem (c : Fin 6) (x : Fin 5) (hx : ∀ l, flopIdx c l ≠ x)
    {P : PrimeDivisor (flopSpace k)} (hP : P.1 ∈ Set.range (flopChart k c)) :
    Finsupp.single (flopTorusPrime k x) (1 : ℤ) P = 0 := by
  obtain ⟨Q, rfl⟩ := (flopSpaceChart k c).exists_eq_divisor hP
  exact single_flopTorusPrime_divisor_eq_zero c x hx Q

/-- The range of a chart is open, so it contains each point that specializes into it. -/
theorem mem_range_flopChart_of_specializes {c : Fin 6} {x y : FlopX k} (h : x ⤳ y)
    (hy : y ∈ Set.range (flopChart k c)) : x ∈ Set.range (flopChart k c) :=
  h.mem_open (flopChart k c).isOpenEmbedding.isOpen_range hy

/-- The curve `C` is the axis `V₀` of the chart `4`. -/
theorem flopCurve_eq_four :
    (flopCurve k).1 = flopChart k 4 (SpaceChart.axisPoint k 3 0) :=
  rfl

/-- The curve `C` is the axis `U₁` of the chart `5`. -/
theorem flopCurve_eq_five :
    (flopCurve k).1 = flopChart k 5 (SpaceChart.axisPoint k 3 1) :=
  eq_flopChart_axisPoint (flopCurve k).2 flopCurve_notMem_flopOpen flopCurve_mem_range_five

/-- Let `χ` have divisor `E - a D₃ - b D₄` on the charts `4` and `5`, with `E ≥ 0` there. Then `χ V₂ᵇ` and `χ U₁ᵃ U₂ᵇ` are polynomials `p₄` and `p₅` of the two charts with divisor `E`, and `p₅ = p₄ V₀ᵇ⁻ᵃ`. -/
theorem exists_flopFn_of_isDivOn {E : Divisor ℤ (flopSpace k)} {a b : ℤ} {χ : FF (flopSpace k)}
    {W : Set (flopSpace k).toScheme}
    (hχ : IsDivOn (E - a • Finsupp.single (flopTorusPrime k 3) 1 -
      b • Finsupp.single (flopTorusPrime k 4) 1) χ W)
    (h4 : Set.range (flopChart k 4) ⊆ W) (h5 : Set.range (flopChart k 5) ⊆ W)
    (hE : ∀ P : PrimeDivisor (flopSpace k), P.1 ∈ W → 0 ≤ E P) :
    ∃ p₄ p₅ : SpaceRing k 3, p₄ ≠ 0 ∧ p₅ ≠ 0 ∧
      (∀ P : PrimeDivisor (flopSpace k), P.1 ∈ Set.range (flopChart k 4) →
        ordAt ((flopSpaceChart k 4).fn p₄) P = E P) ∧
      (∀ P : PrimeDivisor (flopSpace k), P.1 ∈ Set.range (flopChart k 5) →
        ordAt ((flopSpaceChart k 5).fn p₅) P = E P) ∧
      (flopSpaceChart k 5).fn p₅ =
        (flopSpaceChart k 4).fn p₄ * (flopSpaceChart k 4).fn (X 0) ^ (b - a) := by
  have hV₀ : (flopSpaceChart k 4).fn (X 0) ≠ 0 := flopCoord_ne_zero 4 0
  have hV₂ : (flopSpaceChart k 4).fn (X 2) ≠ 0 := flopCoord_ne_zero 4 2
  have hU₁ : (flopSpaceChart k 5).fn (X 1) ≠ 0 := flopCoord_ne_zero 5 1
  have hU₂ : (flopSpaceChart k 5).fn (X 2) ≠ 0 := flopCoord_ne_zero 5 2
  have hF₄ne : χ * (flopSpaceChart k 4).fn (X 2) ^ b ≠ 0 := mul_ne_zero hχ.1 (zpow_ne_zero _ hV₂)
  have hF₅ne : χ * (flopSpaceChart k 5).fn (X 1) ^ a * (flopSpaceChart k 5).fn (X 2) ^ b ≠ 0 :=
    mul_ne_zero (mul_ne_zero hχ.1 (zpow_ne_zero _ hU₁)) (zpow_ne_zero _ hU₂)
  have hF₄ : ∀ P : PrimeDivisor (flopSpace k), P.1 ∈ Set.range (flopChart k 4) →
      ordAt (χ * (flopSpaceChart k 4).fn (X 2) ^ b) P = E P := fun P hP => by
    rw [ordAt_mul hχ.1 (zpow_ne_zero _ hV₂), ordAt_zpow hV₂, ← hχ.2 P (h4 hP),
      ordAt_flopFn_X 4 2 4 rfl hP]
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
      single_flopTorusPrime_eq_zero_of_mem 4 3 (by decide) hP]
    ring
  have hF₅ : ∀ P : PrimeDivisor (flopSpace k), P.1 ∈ Set.range (flopChart k 5) →
      ordAt (χ * (flopSpaceChart k 5).fn (X 1) ^ a * (flopSpaceChart k 5).fn (X 2) ^ b) P =
        E P := fun P hP => by
    rw [ordAt_mul (mul_ne_zero hχ.1 (zpow_ne_zero _ hU₁)) (zpow_ne_zero _ hU₂),
      ordAt_mul hχ.1 (zpow_ne_zero _ hU₁), ordAt_zpow hU₁, ordAt_zpow hU₂, ← hχ.2 P (h5 hP),
      ordAt_flopFn_X 5 1 3 rfl hP, ordAt_flopFn_X 5 2 4 rfl hP]
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    ring
  obtain ⟨p₄, hp₄⟩ := (flopSpaceChart k 4).exists_fn_eq hF₄ne fun Q => by
    rw [hF₄ ((flopSpaceChart k 4).divisor Q) ⟨Q.1, rfl⟩]
    exact hE _ (h4 ⟨Q.1, rfl⟩)
  obtain ⟨p₅, hp₅⟩ := (flopSpaceChart k 5).exists_fn_eq hF₅ne fun Q => by
    rw [hF₅ ((flopSpaceChart k 5).divisor Q) ⟨Q.1, rfl⟩]
    exact hE _ (h5 ⟨Q.1, rfl⟩)
  have hp₄0 : p₄ ≠ 0 := by
    rintro rfl
    rw [← SpaceChart.fnHom_apply, map_zero] at hp₄
    exact hF₄ne hp₄.symm
  have hp₅0 : p₅ ≠ 0 := by
    rintro rfl
    rw [← SpaceChart.fnHom_apply, map_zero] at hp₅
    exact hF₅ne hp₅.symm
  have hU₁e : (flopSpaceChart k 5).fn (X 1) = ((flopSpaceChart k 4).fn (X 0))⁻¹ :=
    eq_inv_of_mul_eq_one_right flopFn_four_zero_mul_five_one
  have key : ∀ T₀ T₁ V₀ V₂ U₁ U₂ : FF (flopSpace k), T₀ * V₂ = 1 → T₁ = V₀ →
      T₀ * U₁ * U₂ = 1 → T₁ * U₁ = 1 → U₂ = V₀ * V₂ := by
    intro T₀ T₁ V₀ V₂ U₁ U₂ h1 h2 h3 h4
    linear_combination (-U₂) * h4 - U₂ * T₁ * U₁ * h1 + T₁ * V₂ * h3 + V₂ * h2
  have hU₂e : (flopSpaceChart k 5).fn (X 2) =
      (flopSpaceChart k 4).fn (X 0) * (flopSpaceChart k 4).fn (X 2) :=
    key _ _ _ _ _ _ flopCoord_zero_mul_four_two flopCoord_one_eq_four_zero flopCoord_zero_mul_five
      flopCoord_one_mul_five_one
  refine ⟨p₄, p₅, hp₄0, hp₅0, fun P hP => by rw [hp₄]; exact hF₄ P hP,
    fun P hP => by rw [hp₅]; exact hF₅ P hP, ?_⟩
  rw [hp₅, hp₄, hU₁e, hU₂e, inv_zpow, mul_zpow, zpow_sub₀ hV₀]
  field_simp

/-- The residues `t` of `V₀` and `s` of `U₁` at the curve `C`: `t s = 1`, `t` is transcendental, and a relation `p₅ = p₄ V₀ᵐ` or `p₄ = p₅ V₀ᵐ` gives the same relation of the restrictions of `p₄` and `p₅` to `C`. -/
theorem exists_flop_residue (p₄ p₅ : SpaceRing k 3) :
    ∃ t s : (flopSpace k).toScheme.residueField (flopCurve k).1, t * s = 1 ∧
      (∀ q : Polynomial k,
        Polynomial.eval₂ ((flopSpace k).toResidueField (flopCurve k).1) t q = 0 → q = 0) ∧
      (∀ m : ℕ, (flopSpaceChart k 5).fn p₅ =
          (flopSpaceChart k 4).fn p₄ * (flopSpaceChart k 4).fn (X 0) ^ m →
        Polynomial.eval₂ ((flopSpace k).toResidueField (flopCurve k).1) s
            (SpaceChart.axisMap k 3 1 p₅) =
          Polynomial.eval₂ ((flopSpace k).toResidueField (flopCurve k).1) t
            (SpaceChart.axisMap k 3 0 p₄) * t ^ m) ∧
      (∀ m : ℕ, (flopSpaceChart k 4).fn p₄ =
          (flopSpaceChart k 5).fn p₅ * (flopSpaceChart k 4).fn (X 0) ^ m →
        Polynomial.eval₂ ((flopSpace k).toResidueField (flopCurve k).1) t
            (SpaceChart.axisMap k 3 0 p₄) =
          Polynomial.eval₂ ((flopSpace k).toResidueField (flopCurve k).1) s
            (SpaceChart.axisMap k 3 1 p₅) * t ^ m) := by
  have hη4 : (flopCurve k).1 = (flopSpaceChart k 4).hom (SpaceChart.axisPoint k 3 0) := rfl
  have hη5 : (flopCurve k).1 = (flopSpaceChart k 5).hom (SpaceChart.axisPoint k 3 1) :=
    flopCurve_eq_five
  refine ⟨(flopSpace k).toScheme.residue _
      ((flopSpaceChart k 4).germ _ (specializes_of_eq hη4) (X 0)),
    (flopSpace k).toScheme.residue _ ((flopSpaceChart k 5).germ _ (specializes_of_eq hη5) (X 1)),
    ?_, (flopSpaceChart k 4).eq_zero_of_eval₂_residue_axis hη4, fun m h => ?_, fun m h => ?_⟩
  · have hg : (flopSpaceChart k 4).germ _ (specializes_of_eq hη4) (X 0) *
        (flopSpaceChart k 5).germ _ (specializes_of_eq hη5) (X 1) = 1 :=
      PlaneChart.algebraMap_stalk_injective _ (by
        rw [map_mul, SpaceChart.algebraMap_germ, SpaceChart.algebraMap_germ, map_one]
        exact flopFn_four_zero_mul_five_one)
    have := congrArg ((flopSpace k).toScheme.residue (flopCurve k).1).hom hg
    rw [map_mul, map_one] at this
    exact this
  · have := SpaceChart.residue_germ_mul_pow (flopSpaceChart k 5) (flopSpaceChart k 4)
      (flopSpaceChart k 4) (specializes_of_eq hη5) (specializes_of_eq hη4)
      (specializes_of_eq hη4) h
    rwa [(flopSpaceChart k 5).residue_germ_axisPoint hη5 p₅,
      (flopSpaceChart k 4).residue_germ_axisPoint hη4 p₄] at this
  · have := SpaceChart.residue_germ_mul_pow (flopSpaceChart k 4) (flopSpaceChart k 5)
      (flopSpaceChart k 4) (specializes_of_eq hη4) (specializes_of_eq hη5)
      (specializes_of_eq hη4) h
    rwa [(flopSpaceChart k 5).residue_germ_axisPoint hη5 p₅,
      (flopSpaceChart k 4).residue_germ_axisPoint hη4 p₄] at this

/-- Let `χ` have divisor `E - a D₃ - b D₄` on the charts `4` and `5`, with `E ≥ 0` there and `E` zero along each prime divisor through `C`. Then `b ≤ a`. -/
theorem le_of_isDivOn_flop {E : Divisor ℤ (flopSpace k)} {a b : ℤ} {χ : FF (flopSpace k)}
    {W : Set (flopSpace k).toScheme}
    (hχ : IsDivOn (E - a • Finsupp.single (flopTorusPrime k 3) 1 -
      b • Finsupp.single (flopTorusPrime k 4) 1) χ W)
    (h4 : Set.range (flopChart k 4) ⊆ W) (h5 : Set.range (flopChart k 5) ⊆ W)
    (hE : ∀ P : PrimeDivisor (flopSpace k), P.1 ∈ W → 0 ≤ E P)
    (hη : ∀ P : PrimeDivisor (flopSpace k), P.1 ⤳ (flopCurve k).1 → E P = 0) : b ≤ a := by
  obtain ⟨p₄, p₅, hp₄, -, hE₄, -, hrel⟩ := exists_flopFn_of_isDivOn hχ h4 h5 hE
  by_contra hab
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b - a = m := ⟨(b - a).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  rw [hm, zpow_natCast] at hrel
  obtain ⟨t, s, hts, ht, h45, -⟩ := exists_flop_residue (k := k) p₄ p₅
  have hne := (flopSpaceChart k 4).axisMap_ne_zero flopCurve_eq_four hp₄ fun P hP => by
    rw [hE₄ P (mem_range_flopChart_of_specializes hP ⟨_, flopCurve_eq_four.symm⟩)]
    exact hη P hP
  exact hne (eq_zero_of_eval₂_eq_mul_pow _ hts ht (by omega) (h45 m hrel))

/-- Let `χ` have divisor `E - a D₃ - b D₄` on the charts `4` and `5`, with `E ≥ 0` there and `E` zero along each prime divisor through each point of `C`. Then `a = b`. -/
theorem eq_of_isDivOn_flop {E : Divisor ℤ (flopSpace k)} {a b : ℤ} {χ : FF (flopSpace k)}
    {W : Set (flopSpace k).toScheme}
    (hχ : IsDivOn (E - a • Finsupp.single (flopTorusPrime k 3) 1 -
      b • Finsupp.single (flopTorusPrime k 4) 1) χ W)
    (h4 : Set.range (flopChart k 4) ⊆ W) (h5 : Set.range (flopChart k 5) ⊆ W)
    (hE : ∀ P : PrimeDivisor (flopSpace k), P.1 ∈ W → 0 ≤ E P)
    (hy : ∀ y, (flopCurve k).1 ⤳ y → ∀ P : PrimeDivisor (flopSpace k), P.1 ⤳ y → E P = 0) :
    a = b := by
  obtain ⟨p₄, p₅, hp₄, hp₅, hE₄, hE₅, hrel⟩ := exists_flopFn_of_isDivOn hχ h4 h5 hE
  obtain ⟨t, s, hts, ht, h45, h54⟩ := exists_flop_residue (k := k) p₄ p₅
  have hV₀ : (flopSpaceChart k 4).fn (X 0) ≠ 0 := flopCoord_ne_zero 4 0
  have hu₄ := (flopSpaceChart k 4).isUnit_axisMap (l := 0) hp₄ fun y hy' P hP => by
    rw [hE₄ P (mem_range_flopChart_of_specializes (c := 4) hP ⟨y, rfl⟩)]
    exact hy _ hy' P hP
  have hu₅ := (flopSpaceChart k 5).isUnit_axisMap (l := 1) hp₅ fun y hy' P hP => by
    rw [hE₅ P (mem_range_flopChart_of_specializes (c := 5) hP ⟨y, rfl⟩)]
    exact hy _ (by rw [flopCurve_eq_five]; exact hy') P hP
  obtain ⟨c₄, hc₄u, hc₄⟩ := Polynomial.isUnit_iff.mp hu₄
  obtain ⟨c₅, hc₅u, hc₅⟩ := Polynomial.isUnit_iff.mp hu₅
  rcases lt_trichotomy a b with hab | hab | hab
  · exfalso
    obtain ⟨m, hm⟩ : ∃ m : ℕ, b - a = m :=
      ⟨(b - a).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [hm, zpow_natCast] at hrel
    have h := h45 m hrel
    rw [← hc₄, ← hc₅, Polynomial.eval₂_C, Polynomial.eval₂_C] at h
    exact hc₄u.ne_zero (eq_zero_of_algebraMap_eq_mul_pow _ ht (by omega) h)
  · exact hab
  · exfalso
    obtain ⟨m, hm⟩ : ∃ m : ℕ, a - b = m :=
      ⟨(a - b).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hrel' : (flopSpaceChart k 4).fn p₄ =
        (flopSpaceChart k 5).fn p₅ * (flopSpaceChart k 4).fn (X 0) ^ m := by
      rw [← zpow_natCast, ← hm, hrel, mul_assoc, ← zpow_add₀ hV₀,
        show b - a + (a - b) = 0 by ring, zpow_zero, mul_one]
    have h := h54 m hrel'
    rw [← hc₄, ← hc₅, Polynomial.eval₂_C, Polynomial.eval₂_C] at h
    exact hc₅u.ne_zero (eq_zero_of_algebraMap_eq_mul_pow _ ht (by omega) h)

end Charts

/-! ## The degree of the class of a divisor -/

section Degree

/-- Let `E - m D` be the divisor of `φ` on `W`. With the class `a D₃ + b D₄` of `D`, `E - m a D₃ - m b D₄` is the divisor of a rational function on `W`. -/
theorem exists_isDivOn_flop {E D : Divisor ℤ (flopSpace k)} {φ : FF (flopSpace k)}
    {W : Set (flopSpace k).toScheme} (m : ℤ) (h : IsDivOn (E - m • D) φ W) :
    ∃ χ, IsDivOn (E - (m * flopClassThreeInt k D) • Finsupp.single (flopTorusPrime k 3) 1 -
      (m * flopClassFourInt k D) • Finsupp.single (flopTorusPrime k 4) 1) χ W := by
  obtain ⟨ψ, hψ⟩ := isPrincipal_sub_flopClass D
  refine ⟨φ * ψ ^ m, ?_⟩
  convert h.mul ((hψ.zpow m).mono (Set.subset_univ W)) using 1
  ext P
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

variable (k) in
/-- The degree `a - b` of the class `a D₃ + b D₄` of a divisor: its intersection number with the curve `C`. -/
def flopDegInt : Divisor ℤ (flopSpace k) →ₗ[ℤ] ℤ :=
  flopClassThreeInt k - flopClassFourInt k

variable (k) in
/-- The degree of the class of an `ℝ`-divisor. -/
def flopDegR : Divisor ℝ (flopSpace k) →ₗ[ℝ] ℝ :=
  flopClassThree k - flopClassFour k

theorem flopDegInt_apply (D : Divisor ℤ (flopSpace k)) :
    flopDegInt k D = flopClassThreeInt k D - flopClassFourInt k D :=
  rfl

theorem flopDegR_apply (D : Divisor ℝ (flopSpace k)) :
    flopDegR k D = flopClassThree k D - flopClassFour k D :=
  rfl

theorem flopDegR_toReal (D : Divisor ℤ (flopSpace k)) :
    flopDegR k D.toReal = (flopDegInt k D : ℝ) := by
  rw [flopDegR_apply, flopDegInt_apply, flopClassThree_toReal, flopClassFour_toReal, Int.cast_sub]

/-- A principal divisor has degree zero. -/
theorem flopDegInt_eq_zero_of_isPrincipal {D : Divisor ℤ (flopSpace k)} (hD : IsPrincipal D) :
    flopDegInt k D = 0 := by
  obtain ⟨φ, hφ⟩ := hD
  have h1 : IsDivOn (0 - (-1 : ℤ) • D) φ Set.univ := by
    rwa [neg_one_smul, sub_neg_eq_add, zero_add]
  have h2 : IsDivOn (0 - (1 : ℤ) • D) (φ ^ (-1 : ℤ)) Set.univ := by
    rw [one_smul, zero_sub, ← neg_one_smul ℤ D]
    exact hφ.zpow (-1)
  obtain ⟨χ₁, hχ₁⟩ := exists_isDivOn_flop (-1) h1
  obtain ⟨χ₂, hχ₂⟩ := exists_isDivOn_flop 1 h2
  have e1 := le_of_isDivOn_flop hχ₁ (Set.subset_univ _) (Set.subset_univ _) (fun P _ => by simp)
    (fun P _ => by simp)
  have e2 := le_of_isDivOn_flop hχ₂ (Set.subset_univ _) (Set.subset_univ _) (fun P _ => by simp)
    (fun P _ => by simp)
  rw [flopDegInt_apply]
  linarith

theorem flopDegInt_single_three : flopDegInt k (Finsupp.single (flopTorusPrime k 3) 1) = 1 := by
  rw [flopDegInt_apply, (flopClassInt_single _ _).1, (flopClassInt_single _ _).2, flopClass_three]
  norm_num

theorem flopDegInt_single_four : flopDegInt k (Finsupp.single (flopTorusPrime k 4) 1) = -1 := by
  rw [flopDegInt_apply, (flopClassInt_single _ _).1, (flopClassInt_single _ _).2, flopClass_four]
  norm_num

/-- `D₂ - D₄` is principal: it is the divisor of a ratio of two monomials. -/
theorem isPrincipal_flop_two_sub_four :
    IsPrincipal (Finsupp.single (flopTorusPrime k 2) (1 : ℤ) -
      Finsupp.single (flopTorusPrime k 4) 1) :=
  ⟨flopRatio k 2 0, by
    convert isDivOn_flopRatio (k := k) 2 0 using 1
    classical
    ext P
    simp only [Finsupp.sub_apply, flopTorus_apply, Fin.sum_univ_five, Finsupp.single_apply,
      Fin.isValue]
    split_ifs <;> norm_num [flopGenVec]⟩

theorem flopDegInt_single_two : flopDegInt k (Finsupp.single (flopTorusPrime k 2) 1) = -1 := by
  have h := flopDegInt_eq_zero_of_isPrincipal (isPrincipal_flop_two_sub_four (k := k))
  rw [map_sub, flopDegInt_single_four] at h
  linarith

/-- The boundary `¾ D₂ + ¾ D₄` has degree `-3/2`. -/
theorem flopDegR_flopPairA_Δ : flopDegR k (flopPairA k).Δ = -3 / 2 := by
  have e : (flopPairA k).Δ =
      (3 / 4 : ℝ) • Divisor.toReal (Finsupp.single (flopTorusPrime k 2) (1 : ℤ)) +
        (3 / 4 : ℝ) • Divisor.toReal (Finsupp.single (flopTorusPrime k 4) (1 : ℤ)) := by
    simp [flopPairA, Divisor.toReal, Finsupp.mapRange_single, Finsupp.smul_single]
  rw [e, map_add, map_smul, map_smul, flopDegR_toReal, flopDegR_toReal, flopDegInt_single_two,
    flopDegInt_single_four]
  norm_num

/-- The canonical divisor `-3 D₃ - 3 D₄` has degree zero. -/
theorem flopDegInt_flopSpaceCanonical : flopDegInt k (flopSpaceCanonical k).K = 0 := by
  rw [flopSpaceCanonical_K, map_add, ← Finsupp.smul_single_one (flopTorusPrime k 3) (-3 : ℤ),
    ← Finsupp.smul_single_one (flopTorusPrime k 4) (-3 : ℤ), map_smul, map_smul,
    flopDegInt_single_three, flopDegInt_single_four]
  norm_num

/-- `K + ¾ D₂ + ¾ D₄` has degree `-3/2`. -/
theorem flopDegR_flopPairA_KΔ : flopDegR k (flopPairA k).KΔ = -3 / 2 := by
  rw [Pair.KΔ, map_add, flopDegR_toReal, flopDegR_flopPairA_Δ,
    show (flopPairA k).K = flopSpaceCanonical k from rfl, flopDegInt_flopSpaceCanonical]
  norm_num

/-- An `ℝ`-combination of principal divisors has degree zero. -/
theorem flopDegR_eq_zero_of_mem_span {D : Divisor ℝ (flopSpace k)}
    (hD : D ∈ Submodule.span ℝ (Divisor.toReal '' {E : Divisor ℤ (flopSpace k) | IsPrincipal E})) :
    flopDegR k D = 0 := by
  have hle : Submodule.span ℝ (Divisor.toReal '' {E : Divisor ℤ (flopSpace k) | IsPrincipal E}) ≤
      LinearMap.ker (flopDegR k) := by
    rw [Submodule.span_le]
    rintro _ ⟨E, hE, rfl⟩
    exact LinearMap.mem_ker.mpr (by
      rw [flopDegR_toReal, flopDegInt_eq_zero_of_isPrincipal hE, Int.cast_zero])
  exact LinearMap.mem_ker.mp (hle hD)

end Degree

/-! ## The attack (2): `K + Δ` is not ample over `f` -/

section AttackTwo

/-- A divisor that is ample over `f` has nonnegative degree. Near the curve `C`, a multiple `m A` is `E` up to a principal divisor, with `E ≥ 0` and `E` zero along each prime divisor through `C`. -/
theorem flopDegInt_nonneg_of_isRelAmple {A : Divisor ℤ (flopSpace k)}
    (hA : IsRelAmple (X := flopSpace k) A (flopContraction k)) : 0 ≤ flopDegInt k A := by
  have h4 : Set.range (flopChart k 4) ⊆
      (flopContraction k ⁻¹ᵁ flopBaseOpen k 4 : Set (FlopX k)) := fun x hx =>
    (mem_flopContraction_preimage_apex x).mpr (Or.inl ((mem_range_flopChart_iff 4 x).mp hx))
  have h5 : Set.range (flopChart k 5) ⊆
      (flopContraction k ⁻¹ᵁ flopBaseOpen k 4 : Set (FlopX k)) := fun x hx =>
    (mem_flopContraction_preimage_apex x).mpr (Or.inr ((mem_range_flopChart_iff 5 x).mp hx))
  obtain ⟨m, hm, φ, E, hφ, hE, hx, -⟩ := (hA.2 _ (isAffineOpen_flopBaseOpen 4)).2
    (flopCurve k).1 (h4 ⟨_, flopCurve_eq_four.symm⟩)
  obtain ⟨χ, hχ⟩ := exists_isDivOn_flop (m : ℤ) hφ
  have h := le_of_isDivOn_flop hχ h4 h5 hE hx.2
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  rw [flopDegInt_apply]
  linarith [le_of_mul_le_mul_left h hm']

/-- The attack (2) on `KltFlips` fails for the flop: `K + ¾ D₂ + ¾ D₄` is not ample over `f`, since it has degree `-3/2 < 0`. -/
theorem not_isRAmpleOver_flopPairA_KΔ :
    ¬ IsRAmpleOver (X := flopSpace k) (flopPairA k).KΔ (flopContraction k) := by
  rintro ⟨N, r, A, -, hr, hA, hL⟩
  have h0 := flopDegR_eq_zero_of_mem_span hL
  rw [map_sub, flopDegR_flopPairA_KΔ, map_sum] at h0
  have hs : 0 ≤ ∑ i, flopDegR k (r i • (A i).toReal) := Finset.sum_nonneg fun i _ => by
    rw [map_smul, flopDegR_toReal, smul_eq_mul]
    exact mul_nonneg (hr i).le (by exact_mod_cast flopDegInt_nonneg_of_isRelAmple (hA i))
  linarith

/-- Let `k` have characteristic zero. With `B = A` and `g = f`, the conclusion `IsRAmpleOver B.P.KΔ g` of `KltFlips` fails. -/
theorem not_isRAmpleOver_flopPairModelA_KΔ [CharZero k] :
    ¬ IsRAmpleOver (flopPairModelA k).P.KΔ (flopContraction k) :=
  not_isRAmpleOver_flopPairA_KΔ

end AttackTwo

/-! ## The attack (3): `K_Z + Δ_Z` is not ample over the identity of `Z` -/

section AttackThree

theorem isOpenImmersion_awayι_comp_flopContraction (c : Fin 4) {s : FlopRing k}
    (hs : s ∈ flopGrading k 1) (e : s = flopContrS k (flopLift c)) :
    IsOpenImmersion (Proj.awayι (flopGrading k) s hs one_pos ≫ flopContraction k) := by
  subst e
  rw [awayι_comp_flopContraction]
  infer_instance

/-- On the charts `0, 1, 2, 3` of `X`, the contraction `f` is an open immersion. -/
instance isOpenImmersion_flopChart_comp_flopContraction (c : Fin 4) :
    IsOpenImmersion (flopChart k (flopLift c) ≫ flopContraction k) := by
  have := isOpenImmersion_awayι_comp_flopContraction (k := k) c
    (flopAwayChart (flopLift c)).single_s_mem (flopContrS_eq k _).symm
  change IsOpenImmersion ((Spec.map _ ≫ Proj.awayι _ _ _ _) ≫ flopContraction k)
  rw [Category.assoc]
  infer_instance

/-- The image under `f` of a prime divisor of `X` is a point of coheight one of `Z`. -/
theorem coheight_flopContraction (P : PrimeDivisor (flopSpace k)) :
    coheight (flopContraction k P.1) = 1 := by
  obtain ⟨c, hc⟩ := exists_mem_flopOpen_flopLift P
  obtain ⟨y, hy⟩ := (mem_range_flopChart_iff (flopLift c) P.1).mpr hc
  rw [← hy, ← Scheme.Hom.comp_apply, coheight_isOpenImmersion,
    ← coheight_isOpenImmersion (flopChart k (flopLift c)), hy]
  exact P.2

variable (k) in
/-- The image under `f` of a prime divisor of `X`, a prime divisor of `Z`. -/
def flopPrimeMap (P : PrimeDivisor (flopSpace k)) : PrimeDivisor (flopBase k) :=
  ⟨flopContraction k P.1, coheight_flopContraction P⟩

theorem flopPrimeMap_injective : Function.Injective (flopPrimeMap k) := by
  intro P P' h
  have h' : flopContraction k P.1 = flopContraction k P'.1 := congrArg Subtype.val h
  obtain ⟨c, hc⟩ := exists_mem_flopOpen_flopLift P
  have hc' : P'.1 ∈ flopOpen k (flopVertex (flopLift c)) := by
    rw [← flopContraction_preimage_flopBaseOpen (k := k) c] at hc ⊢
    change flopContraction k P'.1 ∈ flopBaseOpen k c.castSucc
    rw [← h']
    exact hc
  exact Subtype.ext (injOn_flopContraction c hc hc' h')

/-- The order of the pullback `f* g` along a prime divisor `P` of `X` is the order of `g` along `f P`. -/
theorem ordAt_flopΦ (g : FF (flopBase k)) (P : PrimeDivisor (flopSpace k)) :
    ordAt (X := flopSpace k) (flopΦ k g) P = ordAt (X := flopBase k) g (flopPrimeMap k P) := by
  obtain ⟨c, hc⟩ := exists_mem_flopOpen_flopLift P
  obtain ⟨Q, rfl⟩ := (flopSpaceChart k (flopLift c)).exists_eq_divisor
    ((mem_range_flopChart_iff (flopLift c) P.1).mpr hc)
  have hP : (flopPrimeMap k ((flopSpaceChart k (flopLift c)).divisor Q)).1 =
      (flopChart k (flopLift c) ≫ flopContraction k) Q.1 :=
    rfl
  have : IsOpenImmersion (flopChart k (flopLift c) ≫ flopContraction k :
      (affineSpace k 3).toScheme ⟶ (flopBase k).toScheme) :=
    isOpenImmersion_flopChart_comp_flopContraction c
  refine ((flopSpaceChart k (flopLift c)).ordAt_divisor Q _).trans (Eq.trans ?_
    (ordAt_isOpenImmersion (X := flopBase k) (Y := affineSpace k 3)
      (flopChart k (flopLift c) ≫ flopContraction k) hP g).symm)
  congr 1
  exact (functionFieldMap_comp (flopChart k (flopLift c)) (flopContraction k)
    (genericPoint_eq_of_isOpenImmersion _) (flopContraction_genericPoint k) g).symm

variable (k) in
/-- The pullback of divisors along `f`: the coefficient of `P` is the coefficient of `f P`. -/
def flopPullInt : Divisor ℤ (flopBase k) →ₗ[ℤ] Divisor ℤ (flopSpace k) :=
  Finsupp.lcomapDomain (flopPrimeMap k) flopPrimeMap_injective

variable (k) in
/-- The pullback of `ℝ`-divisors along `f`. -/
def flopPullR : Divisor ℝ (flopBase k) →ₗ[ℝ] Divisor ℝ (flopSpace k) :=
  Finsupp.lcomapDomain (flopPrimeMap k) flopPrimeMap_injective

theorem flopPullInt_apply (D : Divisor ℤ (flopBase k)) (P : PrimeDivisor (flopSpace k)) :
    flopPullInt k D P = D (flopPrimeMap k P) :=
  rfl

theorem flopPullR_apply (D : Divisor ℝ (flopBase k)) (P : PrimeDivisor (flopSpace k)) :
    flopPullR k D P = D (flopPrimeMap k P) :=
  rfl

theorem flopPullR_toReal (D : Divisor ℤ (flopBase k)) :
    flopPullR k D.toReal = (flopPullInt k D).toReal := by
  ext P
  rfl

/-- If `D` is the divisor of `g` on `U`, then the pullback of `D` is the divisor of `f* g` on `f⁻¹ U`. -/
theorem IsDivOn.flopPull {D : Divisor ℤ (flopBase k)} {g : FF (flopBase k)}
    {U : Set (flopBase k).toScheme} (h : IsDivOn D g U) :
    IsDivOn (flopPullInt k D) (flopΦ k g) {x : (flopSpace k).toScheme | flopContraction k x ∈ U} :=
  ⟨(map_ne_zero (flopΦ k)).mpr h.1, fun P hP => by
    rw [flopPullInt_apply, h.2 (flopPrimeMap k P) hP, ordAt_flopΦ]⟩

/-- The pullback of a principal divisor is principal. -/
theorem IsPrincipal.flopPull {D : Divisor ℤ (flopBase k)} (h : IsPrincipal D) :
    IsPrincipal (flopPullInt k D) :=
  let ⟨_, hg⟩ := h
  ⟨_, hg.flopPull.mono fun _ _ => trivial⟩

/-- The pullback of a divisor that is ample over the identity of `Z` has degree zero. Near the point `f C`, a multiple `m A` is `E` up to a principal divisor, with `E ≥ 0` and `E` zero along each prime divisor through `f C`. Its pullback is zero along each prime divisor through each point of `C`, since `f` contracts `C` to `f C`. -/
theorem flopDegInt_flopPullInt_eq_zero_of_isRelAmple {A : Divisor ℤ (flopBase k)}
    (hA : IsRelAmple (X := flopBase k) A (𝟙 (flopBase k).toScheme)) :
    flopDegInt k (flopPullInt k A) = 0 := by
  have h4 : Set.range (flopChart k 4) ⊆ {x : (flopSpace k).toScheme |
      flopContraction k x ∈
        (𝟙 (flopBase k).toScheme ⁻¹ᵁ flopBaseOpen k 4 : Set (flopBase k).toScheme)} :=
    fun x hx =>
      (mem_flopContraction_preimage_apex x).mpr (Or.inl ((mem_range_flopChart_iff 4 x).mp hx))
  have h5 : Set.range (flopChart k 5) ⊆ {x : (flopSpace k).toScheme |
      flopContraction k x ∈
        (𝟙 (flopBase k).toScheme ⁻¹ᵁ flopBaseOpen k 4 : Set (flopBase k).toScheme)} :=
    fun x hx =>
      (mem_flopContraction_preimage_apex x).mpr (Or.inr ((mem_range_flopChart_iff 5 x).mp hx))
  obtain ⟨m, hm, φ, E, hφ, hE, hx, -⟩ := (hA.2 _ (isAffineOpen_flopBaseOpen 4)).2
    (flopContraction k (flopCurve k).1) (h4 ⟨_, flopCurve_eq_four.symm⟩)
  have hpull := hφ.flopPull
  rw [map_sub, map_smul] at hpull
  obtain ⟨χ, hχ⟩ := exists_isDivOn_flop (m : ℤ) hpull
  have hE' : ∀ P : PrimeDivisor (flopSpace k), P.1 ∈ {x : (flopSpace k).toScheme |
      flopContraction k x ∈
        (𝟙 (flopBase k).toScheme ⁻¹ᵁ flopBaseOpen k 4 : Set (flopBase k).toScheme)} →
      0 ≤ flopPullInt k E P := fun P hP => by
    rw [flopPullInt_apply]
    exact hE _ hP
  have hy : ∀ y, (flopCurve k).1 ⤳ y →
      ∀ P : PrimeDivisor (flopSpace k), P.1 ⤳ y → flopPullInt k E P = 0 := fun y hy P hP => by
    rw [flopPullInt_apply]
    have hfy : flopContraction k y = flopContraction k (flopCurve k).1 := by
      have := specializes_iff_mem_closure.mp (hy.map (flopContraction k).continuous)
      have hcl : closure ({flopContraction k (flopCurve k).1} : Set (FlopZ k)) =
          {flopContraction k (flopCurve k).1} :=
        (isContracted_flopContraction_flopCurve (k := k)).closure_eq
      rwa [hcl, Set.mem_singleton_iff] at this
    refine hx.2 (flopPrimeMap k P) ?_
    change flopContraction k P.1 ⤳ flopContraction k (flopCurve k).1
    rw [← hfy]
    exact hP.map (flopContraction k).continuous
  have h := eq_of_isDivOn_flop hχ h4 h5 hE' hy
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [flopDegInt_apply, sub_eq_zero]
  exact mul_left_cancel₀ hm' h

/-- An `ℝ`-combination of principal divisors of `Z` pulls back to a divisor of degree zero. -/
theorem flopDegR_flopPullR_eq_zero_of_mem_span {D : Divisor ℝ (flopBase k)}
    (hD : D ∈ Submodule.span ℝ (Divisor.toReal '' {E : Divisor ℤ (flopBase k) | IsPrincipal E})) :
    flopDegR k (flopPullR k D) = 0 := by
  have hle : Submodule.span ℝ (Divisor.toReal '' {E : Divisor ℤ (flopBase k) | IsPrincipal E}) ≤
      LinearMap.ker ((flopDegR k).comp (flopPullR k)) := by
    rw [Submodule.span_le]
    rintro _ ⟨E, hE, rfl⟩
    exact LinearMap.mem_ker.mpr (by
      rw [LinearMap.comp_apply, flopPullR_toReal, flopDegR_toReal,
        flopDegInt_eq_zero_of_isPrincipal hE.flopPull, Int.cast_zero])
  exact LinearMap.mem_ker.mp (hle hD)

/-- Let `(Z, Δ_Z)` be a pair whose boundary pulls back to `¾ D₂ + ¾ D₄`. Then `K_Z + Δ_Z` is not ample over the identity of `Z`: its pullback has degree `n - 3/2` for an integer `n`, while the pullback of each divisor ample over the identity has degree zero. -/
theorem not_isRAmpleOver_id_of_flopPairA (Pz : Pair (flopBase k))
    (hΔ : ∀ P : PrimeDivisor (flopSpace k), Pz.Δ (flopPrimeMap k P) = (flopPairA k).Δ P) :
    ¬ IsRAmpleOver Pz.KΔ (𝟙 (flopBase k).toScheme) := by
  rintro ⟨N, r, A, -, -, hA, hL⟩
  have h0 := flopDegR_flopPullR_eq_zero_of_mem_span hL
  rw [map_sub, map_sub, map_sum, map_sum] at h0
  have hs : ∑ i, flopDegR k (flopPullR k (r i • (A i).toReal)) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [map_smul, map_smul, flopPullR_toReal, flopDegR_toReal,
        flopDegInt_flopPullInt_eq_zero_of_isRelAmple (hA i), Int.cast_zero, smul_zero]
  have hK : flopPullR k Pz.KΔ = (flopPullInt k Pz.K.K).toReal + (flopPairA k).Δ := by
    rw [Pair.KΔ, map_add, flopPullR_toReal]
    congr 1
    ext P
    rw [flopPullR_apply, hΔ]
  rw [hs, sub_zero, hK, map_add, flopDegR_toReal, flopDegR_flopPairA_Δ] at h0
  have h2 : ((2 * flopDegInt k (flopPullInt k Pz.K.K) : ℤ) : ℝ) = 3 := by
    push_cast
    linarith
  have h3 : 2 * flopDegInt k (flopPullInt k Pz.K.K) = 3 := by exact_mod_cast h2
  omega

/-- Let `k` have characteristic zero. The attack (3) on `KltFlips` fails for the flop: let `B = (Z, Δ_Z)` with `g` the identity of `Z`, and let `Δ_Z` be the strict transform of `¾ D₂ + ¾ D₄`. Then `K_Z + Δ_Z` is not ample over `g`. -/
theorem not_isRAmpleOver_id_of_isStrictTransform [CharZero k] (Pz : Pair (flopBase k))
    (I : IntersectionData (flopBase k)) (hZ : IsProjective (flopBase k))
    (h : IsStrictTransform (flopPairModelA k) ⟨flopBase k, Pz, I, hZ⟩ (Z := flopBase k)
      (flopContraction k) (𝟙 _)) :
    ¬ IsRAmpleOver Pz.KΔ (𝟙 (flopBase k).toScheme) := by
  refine not_isRAmpleOver_id_of_flopPairA Pz fun P => ?_
  obtain ⟨P', hP', hΔ⟩ := h (flopPrimeMap k P)
  have he : P' = P := flopPrimeMap_injective (Subtype.ext hP')
  subst he
  exact hΔ

end AttackThree

end MinimalModel
