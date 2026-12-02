/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.AbundanceLct
import MinimalModel.Fidelity.CanonicalRing
import MinimalModel.Fidelity.PointStatements
import MinimalModel.Fidelity.ProjectiveLineCanonical
import MinimalModel.Fidelity.ProjectiveSpaceNonVanishing
import MinimalModel.Fidelity.TrivialityAttacks
import MinimalModel.Fidelity.TrivialityAttacksMld
import MinimalModel.Statements.Boundedness
import MinimalModel.Statements.Effective

/-!
# Fidelity: the checks F2, F3 and F4 of S51, S52, S56 and S57

Checks F2, F3 and F4 of spec 06.3 for four statements of milestone S1: the mld bound S51 (`MldBound`), the ACC for the global mlds of enc pairs in dimension 4 S52 (`HanLiuEncACC`), Fujita's freeness conjecture S56 (`FujitaFreeness`) and the negation of effective non-vanishing in dimension 4 S57 (`NotEffectiveNonVanishing4`). The base field is algebraically closed of characteristic zero where the statements ask for it.

* `𝔸¹` and `ℙ¹` are smooth over `k` (`isSmooth_affineLine`, `isSmooth_projectiveLine`). For `ℙ¹` the two charts are open immersions from `𝔸¹` and cover `ℙ¹`.
* F2 for S51: on `(𝔸¹, c [0])` with `c ≥ 0`, the mld at the closed point `1` is `1`, the dimension. The equality case of S51 holds there: `𝔸¹` is smooth at `1`, and `1` is not in the support of `c [0]` (`affineLinePair_mldBound_one`). At the closed point `0`, with `0 < c ≤ 1`, the mld is `1 - c < 1`, and the point is in the support of `c [0]` (`affineLinePair_mldBound_zero`, `zeroPoint_mem_supp`).
* F3 for S51: the variant with a strict bound `mld < dim X` is false at the point `1` of `(𝔸¹, 0)` (`not_mldBoundStrict`). The variant in which the equality forces `Δ = 0`, in place of `x ∉ Supp Δ`, is false at the point `1` of `(𝔸¹, ½ [0])` (`not_mldBoundGlobalBoundary`).
* F3 and F4 for S52: no pair of dimension one is enc, so the statement of S52 in dimension one is vacuous (`encMldACC_one`). The content of S52 is in the enc pairs of dimension 4.
* The divisors `n [∞]` of `ℙ¹` with `n ≥ 0` are free (`isFree_nsmul_infinity`), and the divisors of negative degree are not free (`not_isFree_single_infinity_neg`).
* F2 for S56: `ℙ¹` is smooth and projective, `[∞]` is ample, and for each `m ≥ 2 = dim ℙ¹ + 1` the divisor `K + m [∞] = (m - 2) [∞]` is free, with `K = -2 [∞]` (`projectiveLine_fujitaFreeness_instance`).
* F3 for S56: the variant with `m ≥ dim X` is false on `ℙ¹` with `m = 1`, since `K + [∞] = -[∞]` is not free (`not_fujitaFreenessWeak`). The variant without the hypothesis that `L` is ample is false on `ℙ¹` with `L = 0` (`not_fujitaFreenessNoAmple`).
* F4 for S57: the divisor `K = -5 H` of `ℙ⁴` has no nonzero section (`projectiveSpace4_sections_canonical_eq_bot`), and an effective divisor has one (`sections_ne_bot_of_nonneg`). So `sections` is neither `⊥` for each divisor nor `≠ ⊥` for each divisor.
-/

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The affine line and the projective line are smooth -/

section Smooth

variable (k) in
/-- The affine line is smooth over `k`, because `k[X]` is a smooth `k`-algebra. -/
instance smooth_affineLine_str : Smooth (affineLine k).str := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  rw [CommRingCat.hom_ofHom, RingHom.smooth_algebraMap]
  exact ⟨inferInstance, inferInstance⟩

variable (k) in
/-- The affine line is smooth over `k`. -/
theorem isSmooth_affineLine : (affineLine k).IsSmooth :=
  smooth_affineLine_str k

/-- The affine line is smooth over `k` at each point: the open set is the whole line. -/
theorem isSmoothAt_affineLine (x : (affineLine k).toScheme) : (affineLine k).IsSmoothAt x :=
  ⟨⊤, TopologicalSpace.Opens.mem_top x, by
    have := smooth_affineLine_str k
    infer_instance⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
variable (k) in
/-- The ranges of the two charts cover `ℙ¹`. -/
theorem iSup_opensRange_chart : ⨆ i, (chart k i).opensRange = ⊤ := by
  simp_rw [opensRange_chart]
  exact Proj.iSup_basicOpen_eq_top' (MvPolynomial.grading2 k)
    (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) k)
    (fun i => ⟨1, MvPolynomial.X_mem_grading2 k i⟩) (MvPolynomial.adjoin_range_X_grading2 k)

variable (k) in
/-- The projective line is smooth over `k`, because the charts are open immersions from the smooth variety `𝔸¹` and they cover `ℙ¹`. -/
theorem isSmooth_projectiveLine : (projectiveLine k).IsSmooth := by
  change Smooth (P1Str k)
  have : IsZariskiLocalAtSource @Smooth :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (fun i => (chart k i).opensRange)
    (iSup_opensRange_chart k) fun i => ?_
  have e := IsOpenImmersion.isoOfRangeEq_inv_fac (chart k i)
    ((chart k i).opensRange.ι) (by simp)
  rw [← e, Category.assoc, chart_comp_P1Str]
  have := smooth_affineLine_str k
  infer_instance

end Smooth

/-! ## S51 -/

section MldBound

variable (k) in
/-- The closed point `1` of `𝔸¹` is not in the support of `c [0]`. A prime divisor with a nonzero coefficient in `c [0]` is `[0]`, and a point to which `0` specializes is `0`, since `0` is closed. -/
theorem pointAt_one_notMem_supp {c : ℝ} (hc : 0 ≤ c) :
    pointAt (1 : k) ∉ (affineLinePair k c hc).Δ.supp := by
  rintro ⟨Q, hQ, hsp⟩
  have hQ' : (Finsupp.single (zeroDivisor k) c) Q ≠ 0 := hQ
  have hQ0 : Q = zeroDivisor k :=
    Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr hQ'))
  subst hQ0
  have h1 : pointAt (1 : k) ∈ ({zeroPoint k} : Set (affineLine k).toScheme) :=
    hsp.mem_closed (isClosed_zeroPoint (k := k)) (Set.mem_singleton_iff.mpr rfl)
  exact pointDivisor_one_ne_zeroDivisor (k := k) (Subtype.ext (Set.mem_singleton_iff.mp h1))

variable (k) in
/-- The closed point `0` of `𝔸¹` is in the support of `c [0]` when `c > 0`. -/
theorem zeroPoint_mem_supp {c : ℝ} (hc : 0 < c) :
    zeroPoint k ∈ (affineLinePair k c hc.le).Δ.supp := by
  refine ⟨zeroDivisor k, ?_, specializes_refl _⟩
  change Finsupp.single (zeroDivisor k) c (zeroDivisor k) ≠ 0
  rw [Finsupp.single_eq_same]
  exact hc.ne'

variable (k) in
/-- F2 for S51: on `(𝔸¹, c [0])` with `c ≥ 0`, the point `1` is closed, the mld at `1` is the dimension `1`, `𝔸¹` is smooth at `1`, and `1` is not in the support of `c [0]`. So the equality case of S51 is attained, and its conclusion holds. -/
theorem affineLinePair_mldBound_one {c : ℝ} (hc : 0 ≤ c) :
    IsClosed ({pointAt (1 : k)} : Set (affineLine k).toScheme) ∧
      mld (affineLinePair k c hc) (pointAt (1 : k)) = (((affineLine k).dim : ℝ) : WithBot ℝ) ∧
      (affineLine k).IsSmoothAt (pointAt (1 : k)) ∧
      pointAt (1 : k) ∉ (affineLinePair k c hc).Δ.supp := by
  refine ⟨isClosed_pointAt (1 : k), ?_, isSmoothAt_affineLine _, pointAt_one_notMem_supp k hc⟩
  rw [affineLinePair_mld_one k hc, affineLine_dim k, Nat.cast_one]

variable (k) in
/-- F2 for S51: on `(𝔸¹, c [0])` with `0 < c ≤ 1`, the mld at the closed point `0` is `1 - c`, which is less than the dimension `1`. So the conclusion of S51 holds at `0`, and the equality case does not occur there. -/
theorem affineLinePair_mldBound_zero {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    mld (affineLinePair k c hc.le) (zeroPoint k) ≤ (((affineLine k).dim : ℝ) : WithBot ℝ) ∧
      (mld (affineLinePair k c hc.le) (zeroPoint k) = (((affineLine k).dim : ℝ) : WithBot ℝ) →
        (affineLine k).IsSmoothAt (zeroPoint k) ∧
          zeroPoint k ∉ (affineLinePair k c hc.le).Δ.supp) := by
  rw [affineLinePair_mld_zero k hc.le hc1, affineLine_dim k, Nat.cast_one]
  refine ⟨WithBot.coe_le_coe.mpr (by linarith), fun h => ?_⟩
  have h1 : 1 - c = 1 := WithBot.coe_injective h
  exfalso
  linarith

variable (k) in
/-- A variant of S51 with a strict bound: the mld at a closed point is less than the dimension. -/
def MldBoundStrict [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ (X : NormalVariety k) (P : Pair X) (x : X.toScheme), IsClosed ({x} : Set X.toScheme) →
    mld P x < ((X.dim : ℝ) : WithBot ℝ)

variable (k) in
/-- F3 for S51: the variant with a strict bound is false. At the point `1` of `(𝔸¹, 0)` the mld is the dimension `1`. -/
theorem not_mldBoundStrict [IsAlgClosed k] [CharZero k] : ¬ MldBoundStrict k := fun h => by
  have h1 := h (affineLine k) (affineLinePair k 0 le_rfl) (pointAt (1 : k)) (isClosed_pointAt 1)
  rw [affineLinePair_mld_one k le_rfl, affineLine_dim k, Nat.cast_one] at h1
  exact lt_irrefl _ h1

variable (k) in
/-- A variant of S51 in which the equality case forces the boundary to be `0`, in place of `x ∉ Supp Δ`. -/
def MldBoundGlobalBoundary [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ (X : NormalVariety k) (P : Pair X) (x : X.toScheme), IsClosed ({x} : Set X.toScheme) →
    mld P x ≤ ((X.dim : ℝ) : WithBot ℝ) ∧
      (mld P x = ((X.dim : ℝ) : WithBot ℝ) → X.IsSmoothAt x ∧ P.Δ = 0)

variable (k) in
/-- F3 for S51: the variant in which the equality case forces `Δ = 0` is false. At the point `1` of `(𝔸¹, ½ [0])` the mld is the dimension `1`, but `Δ = ½ [0]` is not `0`. So the condition of S51 is local at `x`. -/
theorem not_mldBoundGlobalBoundary [IsAlgClosed k] [CharZero k] : ¬ MldBoundGlobalBoundary k :=
  fun h => by
    have h1 := (h (affineLine k) (affineLinePair k (1 / 2) (by norm_num)) (pointAt (1 : k))
      (isClosed_pointAt 1)).2
      (by rw [affineLinePair_mld_one k (by norm_num), affineLine_dim k, Nat.cast_one])
    have h2 : Finsupp.single (zeroDivisor k) (1 / 2 : ℝ) = 0 := h1.2
    have h3 := Finsupp.single_eq_zero.mp h2
    norm_num at h3

end MldBound

/-! ## S52 -/

section HanLiu

variable (k) in
/-- F3 and F4 for S52: the statement of S52 in dimension one holds for a vacuous reason, since no pair of dimension one is enc. The content of S52 is in the enc pairs of dimension 4. -/
theorem encMldACC_one [IsAlgClosed k] [CharZero k] : EncMldACC k 1 := by
  intro Γ _ _ a ha
  obtain ⟨X, P, hX, hP, -⟩ := ha 0
  exact absurd hP (not_isEnc_of_dim_eq_one hX P)

end HanLiu

/-! ## S56 -/

section Fujita

/-- The divisor `0` of `ℙ¹` is free: the section `1` gives the effective divisor `0`. -/
theorem isFree_zero_projectiveLine : IsFree (0 : Divisor ℤ (projectiveLine k)) := by
  refine ⟨isCartier_projectiveLine _, fun x => ⟨1, 0, ⟨one_ne_zero, fun P _ => ?_⟩, le_rfl, ?_⟩⟩
  · rw [sub_self, Finsupp.zero_apply, ordAt_one]
  · exact ⟨Set.mem_univ x, fun P _ => Finsupp.zero_apply⟩

/-- The sum of two free divisors of `ℙ¹` is free: the product of the sections gives the sum of the effective divisors, which does not pass through the point. -/
theorem IsFree.add_projectiveLine {D D' : Divisor ℤ (projectiveLine k)} (h : IsFree D)
    (h' : IsFree D') : IsFree (D + D') := by
  refine ⟨isCartier_projectiveLine _, fun x => ?_⟩
  obtain ⟨φ, E, hφ, hE, hx⟩ := h.2 x
  obtain ⟨ψ, E', hψ, hE', hx'⟩ := h'.2 x
  obtain ⟨-, hx⟩ := hx
  obtain ⟨-, hx'⟩ := hx'
  refine ⟨φ * ψ, E + E', ?_, add_nonneg hE hE', ?_⟩
  · have := hφ.mul hψ
    rwa [show E - D + (E' - D') = E + E' - (D + D') by abel] at this
  · exact ⟨Set.mem_univ x, fun P hP => by rw [Finsupp.add_apply, hx P hP, hx' P hP, add_zero]⟩

/-- The divisor `n [∞]` of `ℙ¹` is free for each `n ≥ 0`. -/
theorem isFree_nsmul_infinity (n : ℕ) :
    IsFree ((n : ℤ) • Finsupp.single (infinity k) (1 : ℤ)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_smul]
    exact isFree_zero_projectiveLine
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul]
    exact ih.add_projectiveLine isFree_infinity

/-- Over an algebraically closed field, a divisor `a [∞]` of `ℙ¹` with `a < 0` is not free, because a free divisor of `ℙ¹` has a degree at least zero. -/
theorem not_isFree_single_infinity_neg [IsAlgClosed k] {a : ℤ} (ha : a < 0) :
    ¬ IsFree (Finsupp.single (infinity k) a) := fun h => by
  have h1 := curveDegree_nonneg_of_isFree h
  rw [curveDegree_single_projectiveLine] at h1
  omega

variable (k) in
/-- F2 for S56: `ℙ¹` is smooth and projective, `[∞]` is ample over `k`, and for each `m ≥ dim ℙ¹ + 1 = 2` the divisor `K + m [∞]` is free, where `K = -2 [∞]`. Indeed `K + m [∞] = (m - 2) [∞]`. -/
theorem projectiveLine_fujitaFreeness_instance :
    (projectiveLine k).IsSmooth ∧ IsProjective (projectiveLine k) ∧
      IsRelAmple (Finsupp.single (infinity k) (1 : ℤ)) (projectiveLine k).str ∧
      ∀ m : ℕ, (projectiveLine k).dim + 1 ≤ m →
        IsFree ((projectiveLineCanonical k).K + (m : ℤ) • Finsupp.single (infinity k) (1 : ℤ)) := by
  refine ⟨isSmooth_projectiveLine k, isProjective_projectiveLine, isRelAmple_infinity,
    fun m hm => ?_⟩
  rw [projectiveLine_dim k] at hm
  have e : (projectiveLineCanonical k).K + (m : ℤ) • Finsupp.single (infinity k) (1 : ℤ) =
      ((m - 2 : ℕ) : ℤ) • Finsupp.single (infinity k) (1 : ℤ) := by
    simp only [projectiveLineCanonical_K, Finsupp.smul_single, smul_eq_mul, mul_one,
      ← Finsupp.single_add]
    congr 1
    omega
  rw [e]
  exact isFree_nsmul_infinity _

variable (k) in
/-- A variant of S56 with the bound `m ≥ dim X` in place of `m ≥ dim X + 1`. -/
def FujitaFreenessWeak [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ X : NormalVariety k, X.IsSmooth → IsProjective X → ∀ (K : CanonicalDivisor X) (L : Divisor ℤ X),
    IsRelAmple L X.str → ∀ m : ℕ, X.dim ≤ m → IsFree (K.K + (m : ℤ) • L)

variable (k) in
/-- F3 for S56: the variant with `m ≥ dim X` is false. On `ℙ¹` with `L = [∞]` and `m = 1`, the divisor `K + L = -[∞]` is not free. -/
theorem not_fujitaFreenessWeak [IsAlgClosed k] [CharZero k] : ¬ FujitaFreenessWeak k := fun h => by
  have h1 := h (projectiveLine k) (isSmooth_projectiveLine k) isProjective_projectiveLine
    (projectiveLineCanonical k) (Finsupp.single (infinity k) 1) isRelAmple_infinity 1
    (projectiveLine_dim k).le
  rw [projectiveLineCanonical_K, Nat.cast_one, one_smul, ← Finsupp.single_add] at h1
  exact not_isFree_single_infinity_neg (by norm_num) h1

variable (k) in
/-- A variant of S56 without the hypothesis that `L` is ample. -/
def FujitaFreenessNoAmple [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ X : NormalVariety k, X.IsSmooth → IsProjective X → ∀ (K : CanonicalDivisor X) (L : Divisor ℤ X),
    ∀ m : ℕ, X.dim + 1 ≤ m → IsFree (K.K + (m : ℤ) • L)

variable (k) in
/-- F3 for S56: the variant without the hypothesis that `L` is ample is false. On `ℙ¹` with `L = 0`, the divisor `K + m L = -2 [∞]` is not free. -/
theorem not_fujitaFreenessNoAmple [IsAlgClosed k] [CharZero k] : ¬ FujitaFreenessNoAmple k :=
  fun h => by
    have h1 := h (projectiveLine k) (isSmooth_projectiveLine k) isProjective_projectiveLine
      (projectiveLineCanonical k) 0 2 (by have := projectiveLine_dim k; omega)
    rw [smul_zero, add_zero, projectiveLineCanonical_K] at h1
    exact not_isFree_single_infinity_neg (by norm_num) h1

end Fujita

/-! ## S57 -/

section EffectiveNonVanishing

variable (k) in
/-- F4 for S57: the canonical divisor `K = -5 H` of `ℙ⁴` has no nonzero section. Together with `sections_ne_bot_of_nonneg`, this shows that `sections` is neither `⊥` for each divisor nor `≠ ⊥` for each divisor. -/
theorem projectiveSpace4_sections_canonical_eq_bot :
    sections (projectiveSpaceCanonical k 3).K = ⊥ := by
  simpa using sections_projectiveSpaceCanonical_eq_bot (k := k) (n := 3) (m := 1) one_ne_zero

end EffectiveNonVanishing

end MinimalModel

end
