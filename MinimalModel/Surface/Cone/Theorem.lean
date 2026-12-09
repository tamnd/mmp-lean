/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.Cone.Separation

/-!
# The cone theorem for smooth projective surfaces

This file is step R9 of the plan `docs/reductions/S11-surface-cone.md`. It proves the statement
S11 `MinimalModel.SurfaceConeTheorem` from the named hypotheses H1, H2, H3, H5 and H6
(`MinimalModel.Surface.surfaceConeTheorem`).

* Each `K`-negative extremal ray of `NE(X)` is spanned by the class of a curve
  (`ConeSurface.exists_curve_of_isExtremal`). With `ε` small, the separation step writes a
  generator of the ray as a class `a` with `(K + ε H') · a ≥ 0` plus a nonnegative combination of
  classes of curves, and the extremality puts one of these curves on the ray.
* The index set of the decomposition is the set of classes of `K`-negative curves that span
  extremal rays. It is countable, since the classes of the curves are.
* Each class of `NE(X)` is a finite sum of generators of extremal rays, by Minkowski's theorem.
  The `K`-nonnegative ones form the class `y`, and the `K`-negative ones are multiples of
  classes of curves.
* A curve `C` that spans an extremal ray has `C² ≤ 0`, so `-K · C ≤ 2`, unless each class of a
  curve is a multiple of its class. So the curves with `(K + ε H) · C < 0` have bounded
  `H`-degree, and there are finitely many of their classes.
-/

universe u

open AlgebraicGeometry Order

namespace MinimalModel

namespace Surface

variable {k : Type u} [Field k]

namespace ConeSurface

variable {A : PairModel k} {H : Divisor ℤ A.X} (S : ConeSurface A H)
include S

/-- Each `K`-negative extremal ray of `NE(X)` is spanned by the class of a curve. -/
theorem exists_curve_of_isExtremal [IsAlgClosed k] (h6 : IntersectionNumberBasics k)
    (hA : A.IsSmoothSurface) {v : CurveSpace A.X} (hv : v ∈ A.I.coneOfCurves) (hv0 : v ≠ 0)
    (hext : ∀ a b, a ∈ A.I.coneOfCurves → b ∈ A.I.coneOfCurves → a + b ∈ ray v →
      a ∈ ray v ∧ b ∈ ray v)
    (hvK : v (S.rc A.P.K.K.toReal) < 0) :
    ∃ C : Curve A.X, ∃ μ : ℝ, 0 < μ ∧ A.I.curveClass C = μ • v := by
  classical
  set K := A.P.K.K with hKdef
  have hvN1 := A.I.mem_N₁_of_mem_coneOfCurves hv
  have hvH := S.apply_H_pos hv hv0
  -- The main case: a divisor `H'` positive on `NE(X) \ 0` and not proportional to `K`.
  have main : ∀ H' : Divisor ℤ A.X, (∀ z ∈ A.I.coneOfCurves, z ≠ 0 → 0 < z (S.rc H'.toReal)) →
      (∀ a : ℝ, divClass A.I H'.toReal ≠ a • divClass A.I K.toReal) →
      ∃ C : Curve A.X, ∃ μ : ℝ, 0 < μ ∧ A.I.curveClass C = μ • v := by
    intro H' hH' hH'K
    have hvH' := hH' v hv hv0
    set ε := -v (S.rc K.toReal) / (2 * v (S.rc H'.toReal)) with hεdef
    have hε : 0 < ε := div_pos (neg_pos.mpr hvK) (mul_pos two_pos hvH')
    have hεv : ε * v (S.rc H'.toReal) = -v (S.rc K.toReal) / 2 := by
      rw [hεdef]
      field_simp
    have hvε : v (S.rc (K.toReal + ε • H'.toReal)) < 0 := by
      rw [S.apply_rc_add hvN1, S.apply_rc_smul hvN1, hεv]
      linarith
    obtain ⟨T, hT, hmem⟩ := S.exists_finset_mem h6 hA hH' hH'K hε
    obtain ⟨a, ha, c, hc, hva⟩ := hmem v hv
    have hTNE : ∀ t ∈ T, c t • t ∈ A.I.coneOfCurves := fun t ht => by
      have hct := hc t ht
      obtain ⟨C, rfl⟩ := hT t ht
      exact A.I.coneOfCurves.smul_mem hct (S.curveClass_mem C)
    have hsumNE : ∑ t ∈ T, c t • t ∈ A.I.coneOfCurves := A.I.coneOfCurves.sum_mem hTNE
    obtain ⟨⟨s, hs, has⟩, hsum⟩ := hext a _ ha.1 hsumNE ⟨1, zero_le_one, by rw [one_smul, ← hva]⟩
    -- The part `a` is zero, since `(K + ε H') · v < 0 ≤ (K + ε H') · a`.
    have hs0 : s = 0 := by
      have h := ha.2
      rw [has, Pi.smul_apply, smul_eq_mul] at h
      nlinarith
    rw [has, hs0, zero_smul, zero_add] at hva
    have hall := S.forall_mem_ray_of_sum hext T (fun t => c t • t) hTNE hsum
    obtain ⟨t, htT, ht0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [← hva]; exact hv0)
    obtain ⟨C, rfl⟩ := hT t htT
    obtain ⟨l, hl, hleq⟩ := hall _ htT
    have hc0 : c (A.I.curveClass C) ≠ 0 := fun h => ht0 (by rw [h, zero_smul])
    have hl0 : l ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hleq
      exact ht0 hleq
    have hcpos : 0 < c (A.I.curveClass C) := lt_of_le_of_ne (hc _ htT) (Ne.symm hc0)
    refine ⟨C, l / c (A.I.curveClass C), div_pos (lt_of_le_of_ne hl (Ne.symm hl0)) hcpos, ?_⟩
    have hleq' : c (A.I.curveClass C) • A.I.curveClass C = l • v := hleq
    rw [div_eq_inv_mul, mul_smul, ← hleq', smul_smul, inv_mul_cancel₀ hc0, one_smul]
  by_cases hHK : ∀ a : ℝ, divClass A.I H.toReal ≠ a • divClass A.I K.toReal
  · exact main H (fun z hz hz0 => S.apply_H_pos hz hz0) hHK
  push Not at hHK
  obtain ⟨a, ha⟩ := hHK
  by_cases hC : ∃ C : Curve A.X, ∀ b : ℝ, A.I.curveClass C ≠ b • divClass A.I K.toReal
  · obtain ⟨C, hCb⟩ := hC
    obtain ⟨κ, hκ, hκC⟩ := S.exists_abs_le (S.toDiv C)
    obtain ⟨m, hm⟩ := exists_nat_gt κ
    set H' : Divisor ℤ A.X := (m : ℤ) • H + Finsupp.single (S.prime C) 1 with hH'def
    have hH'R : H'.toReal = (m : ℝ) • H.toReal + S.toDiv C := by
      rw [hH'def, Divisor.toReal_add, Divisor.toReal_zsmul, Int.cast_natCast, ← S.toDiv_eq]
    refine main H' (fun z hz hz0 => ?_) fun b hb => ?_
    · have hzN1 := A.I.mem_N₁_of_mem_coneOfCurves hz
      rw [hH'R, S.apply_rc_add hzN1, S.apply_rc_smul hzN1]
      have h1 := (abs_le.mp (hκC z hz)).1
      have h2 := S.apply_H_pos hz hz0
      nlinarith
    · rw [hH'R, map_add, map_smul, ha, S.divClass_toDiv, smul_smul] at hb
      refine hCb (b - m * a) ?_
      rw [sub_smul, ← hb]
      abel
  -- Each class of a curve is a multiple of the class of `K`, so `N₁(X)` is a line.
  push Not at hC
  have hspan : A.I.N₁ ≤ ℝ ∙ divClass A.I K.toReal := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨C, rfl⟩
    obtain ⟨b, hb⟩ := hC C
    exact Submodule.mem_span_singleton.mpr ⟨b, hb.symm⟩
  obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp (hspan hvN1)
  obtain ⟨C₀⟩ : Nonempty (Curve A.X) := by
    by_contra hne
    have : A.I.N₁ = ⊥ := by
      refine le_bot_iff.mp (Submodule.span_le.mpr ?_)
      rintro _ ⟨C, rfl⟩
      exact absurd ⟨C⟩ hne
    rw [this] at hvN1
    exact hv0 ((Submodule.mem_bot ℝ).mp hvN1)
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hβ
    exact hv0 hβ.symm
  obtain ⟨b, hb⟩ := hC C₀
  have hC₀v : A.I.curveClass C₀ = (b / β) • v := by
    rw [hb, ← hβ, smul_smul, div_mul_cancel₀ _ hβ0]
  have hpos : 0 < b / β := by
    have h := congrFun hC₀v (S.rc H.toReal)
    rw [S.curveClass_rc, Pi.smul_apply, smul_eq_mul] at h
    have := S.dot_pos C₀
    rw [h] at this
    exact pos_of_mul_pos_left this hvH.le
  exact ⟨C₀, b / β, hpos, hC₀v⟩

/-- The decomposition of `NE(X)`, the second clause of `ConeDecomposition`, for a set `P` of
classes closed under addition: if `P` contains `0`, the classes of `NE(X)` with `K · y ≥ 0`,
and a positive multiple of each `K`-negative extremal generator, it contains `NE(X)`. -/
theorem mem_of_forall_extremal {P : Set (CurveSpace A.X)} (h0 : (0 : CurveSpace A.X) ∈ P)
    (hadd : ∀ a ∈ P, ∀ b ∈ P, a + b ∈ P)
    (hnn : ∀ y ∈ A.I.coneOfCurves, 0 ≤ y (S.rc A.P.K.K.toReal) → y ∈ P)
    (hneg : ∀ v ∈ A.I.coneOfCurves, v ≠ 0 → (∀ a b, a ∈ A.I.coneOfCurves →
      b ∈ A.I.coneOfCurves → a + b ∈ ray v → a ∈ ray v ∧ b ∈ ray v) →
      v (S.rc A.P.K.K.toReal) < 0 → v ∈ P)
    {z : CurveSpace A.X} (hz : z ∈ A.I.coneOfCurves) : z ∈ P := by
  classical
  have hsmul : ∀ t : ℝ, 0 ≤ t → ∀ a ∈ A.I.coneOfCurves, t • a ∈ A.I.coneOfCurves :=
    fun t ht a ha => by
      exact A.I.coneOfCurves.smul_mem ht ha
  obtain ⟨n, v, hv, rfl⟩ := S.exists_sum_extremal S.isClosed_coneOfCurves subset_rfl
    (fun a ha b hb => A.I.coneOfCurves.add_mem ha hb) hsmul hz
  have hP : ∀ i, v i ∈ P := fun i => by
    obtain ⟨hvi, hvi0, hext⟩ := hv i
    rcases le_or_gt 0 (v i (S.rc A.P.K.K.toReal)) with h | h
    · exact hnn _ hvi h
    · exact hneg _ hvi hvi0 (fun a b ha hb hab => hext a ha b hb hab) h
  have : ∀ s : Finset (Fin n), ∑ i ∈ s, v i ∈ P := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact h0
    | @insert j s hj ih => rw [Finset.sum_insert hj]; exact hadd _ (hP j) _ ih
  exact this Finset.univ

end ConeSurface

/-- The cone theorem for smooth projective surfaces (Mori; KM98 Theorem 1.24 in dimension 2), the
statement S11 `MinimalModel.SurfaceConeTheorem`, from the named hypotheses H1, H2, H3, H5 and
H6. -/
theorem surfaceConeTheorem [IsAlgClosed k] [CharZero k] (h1 : RegularSurfacePoints k)
    (h2 : SurfaceRiemannRoch k) (h3 : SurfaceIntersectionForm k) (h5 : KleimanCriterion k)
    (h6 : IntersectionNumberBasics k) : SurfaceConeTheorem k := by
  classical
  intro A hA
  obtain ⟨-, H, hH⟩ := A.projective
  have S := ConeSurface.of_hyp h1 h2 h3 h5 h6 hA hH
  set K := A.P.K.K with hKdef
  have hKR : A.P.KΔR = S.rc K.toReal := Subtype.ext S.canonical
  -- The index set: classes of `K`-negative curves that span extremal rays.
  set Iset : Set (CurveSpace A.X) := {z | (∃ C : Curve A.X, A.I.curveClass C = z ∧
    A.I.dot K.toReal C < 0) ∧ z ∈ A.I.coneOfCurves ∧ z ≠ 0 ∧
    ∀ a b, a ∈ A.I.coneOfCurves → b ∈ A.I.coneOfCurves → a + b ∈ ray z →
      a ∈ ray z ∧ b ∈ ray z} with hIset
  have hcount : Iset.Countable := S.countable_range_curveClass.mono fun z hz => by
    obtain ⟨⟨C, hC, -⟩, -⟩ := hz
    exact ⟨C, hC⟩
  let Cf : Iset → Curve A.X := fun i => i.2.1.choose
  have hCf : ∀ i : Iset, A.I.curveClass (Cf i) = i.1 := fun i => i.2.1.choose_spec.1
  have hCfK : ∀ i : Iset, A.I.dot K.toReal (Cf i) < 0 := fun i => i.2.1.choose_spec.2
  have hext : ∀ i : Iset, ∀ a b, a ∈ A.I.coneOfCurves → b ∈ A.I.coneOfCurves →
      a + b ∈ ray (A.I.curveClass (Cf i)) →
      a ∈ ray (A.I.curveClass (Cf i)) ∧ b ∈ ray (A.I.curveClass (Cf i)) := fun i => by
    rw [hCf i]
    exact i.2.2.2.2
  refine ⟨Iset, hcount.to_subtype, Cf, fun i => by rw [S.canonical]; exact hCfK i, ?_,
    fun i => ⟨⟨A.I.curveClass (Cf i), S.curveClass_mem _, S.curveClass_ne_zero _, hext i⟩, rfl⟩,
    ?_⟩
  · -- The decomposition.
    intro z
    rw [hKR]
    constructor
    · intro hz
      refine S.mem_of_forall_extremal (P := {w | ∃ y ∈ A.I.coneOfCurves,
          0 ≤ y (S.rc K.toReal) ∧ ∃ (s : Finset Iset) (t : Iset → ℝ), (∀ i, 0 ≤ t i) ∧
            w = y + ∑ i ∈ s, t i • A.I.curveClass (Cf i)}) ?_ ?_ ?_ ?_ hz
      · exact ⟨0, A.I.coneOfCurves.zero_mem, by simp, ∅, 0,
          fun _ => le_rfl, by simp⟩
      · rintro _ ⟨y, hy, hyK, s, t, ht, rfl⟩ _ ⟨y', hy', hyK', s', t', ht', rfl⟩
        refine ⟨y + y', A.I.coneOfCurves.add_mem hy hy', ?_,
          s ∪ s', fun i => (if i ∈ s then t i else 0) + (if i ∈ s' then t' i else 0),
          fun i => add_nonneg (by split_ifs <;> simp [ht]) (by split_ifs <;> simp [ht']), ?_⟩
        · rw [Pi.add_apply]
          exact add_nonneg hyK hyK'
        · have e1 : ∑ i ∈ s ∪ s', (if i ∈ s then t i else 0) • A.I.curveClass (Cf i) =
              ∑ i ∈ s, t i • A.I.curveClass (Cf i) := by
            simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.union_inter_cancel_left]
          have e2 : ∑ i ∈ s ∪ s', (if i ∈ s' then t' i else 0) • A.I.curveClass (Cf i) =
              ∑ i ∈ s', t' i • A.I.curveClass (Cf i) := by
            simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.union_inter_cancel_right]
          simp only [add_smul, Finset.sum_add_distrib, e1, e2]
          abel
      · intro y hy hyK
        exact ⟨y, hy, hyK, ∅, 0, fun _ => le_rfl, by simp⟩
      · intro v hv hv0 hextv hvK
        obtain ⟨C, μ, hμ, hCv⟩ := S.exists_curve_of_isExtremal h6 hA hv hv0 hextv hvK
        have hCK : A.I.dot K.toReal C < 0 := by
          have h := congrFun hCv (S.rc K.toReal)
          rw [S.curveClass_rc, Pi.smul_apply, smul_eq_mul] at h
          rw [h]
          exact mul_neg_of_pos_of_neg hμ hvK
        have hmem : A.I.curveClass C ∈ Iset := by
          refine ⟨⟨C, rfl, hCK⟩, S.curveClass_mem C, S.curveClass_ne_zero C, ?_⟩
          rw [hCv, ray_smul_of_pos hμ]
          exact hextv
        let i : Iset := ⟨_, hmem⟩
        refine ⟨0, A.I.coneOfCurves.zero_mem, by simp, {i},
          fun _ => μ⁻¹, fun _ => inv_nonneg.mpr hμ.le, ?_⟩
        rw [Finset.sum_singleton, zero_add, hCf i]
        change v = μ⁻¹ • A.I.curveClass C
        rw [hCv, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
    · rintro ⟨y, hy, -, s, t, ht, rfl⟩
      refine A.I.coneOfCurves.add_mem hy (A.I.coneOfCurves.sum_mem fun i _ => ?_)
      exact A.I.coneOfCurves.smul_mem (ht i) (S.curveClass_mem (Cf i))
  · -- Finitely many rays meet `K + ε H''` negatively.
    intro H'' hH'' ε hε
    rw [S.canonical]
    by_cases hbig : ∃ i : Iset, 0 < A.I.dot (S.toDiv (Cf i)) (Cf i)
    · obtain ⟨i₀, hi₀⟩ := hbig
      refine (Set.finite_singleton (ray (A.I.curveClass (Cf i₀)))).subset ?_
      rintro _ ⟨i, -, rfl⟩
      obtain ⟨c, hc, hce⟩ := S.curveClass_eq_smul_of_isExtremal hi₀
        (fun a b ha hb hab => (hext i₀ a b ha hb hab).1) (Cf i)
      rw [Set.mem_singleton_iff]
      dsimp only
      rw [hce, ray_smul_of_pos hc]
    push Not at hbig
    obtain ⟨δ, hδ, hδH⟩ := S.exists_pos_mul_le (D := H'')
      (S.pos_of_isAmple H'' (S.rCartier H'') hH'')
    refine ((S.finite_curveClass (2 / (ε * δ))).image ray).subset ?_
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨A.I.curveClass (Cf i), ⟨Cf i, rfl, S.neg_one_le_dot_self (hCfK i), ?_⟩, rfl⟩
    have hi' : A.I.dot (K.toReal + ε • H'') (Cf i) < 0 := hi
    rw [S.dot_add, S.dot_smul] at hi'
    have hK2 := S.neg_two_le_dot_K (hbig i)
    have hδC := hδH _ (S.curveClass_mem (Cf i))
    rw [S.curveClass_rc, S.curveClass_rc] at hδC
    rw [le_div_iff₀ (mul_pos hε hδ)]
    nlinarith [mul_le_mul_of_nonneg_left hδC hε.le]

end Surface

end MinimalModel
