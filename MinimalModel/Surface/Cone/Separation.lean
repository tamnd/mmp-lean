/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.Cone.Face
import MinimalModel.Surface.Cone.Rationality

/-!
# The separation step

This file is step R7 of the plan `docs/reductions/S11-surface-cone.md`. Let `H'` be an integral
divisor, positive on each nonzero class of `NE(X)` and not numerically proportional to `K`, and
let `ε > 0`. Then each class of `NE(X)` is a class `a` of `NE(X)` with `(K + ε H') · a ≥ 0` plus a
nonnegative combination of finitely many classes of curves (`ConeSurface.exists_finset_mem`).

The finitely many classes are those of the curves `C` with `C² ≥ -1` and `H · C ≤ 2 / (ε δ)`,
where `H' ≥ δ H` on `NE(X)`. They form a closed convex cone `V` (`isClosed_addCone`). If a class
`z` of `NE(X)` is not in `V`, the Hahn-Banach theorem and a rational approximation give an integral
divisor `M`, positive on `V` and negative on `z` (`ConeSurface.exists_integral_of_not_mem`). Let
`t₀` be the largest value of `-M / H'` on `NE(X)`. For rational `c` slightly larger than `t₀`,
the divisor `M + c H'` is positive on `NE(X)`, so its nef threshold `r` along `K` is rational, and
`M + c H' + r K` is a nef divisor whose face meets the `K`-negative part of `NE(X)`. The face
lemma gives a curve `C` with `C² ≤ 0` on that face, so `-K · C ≤ 2` and `C` lies in `V`. Then
`M · C > 0`, and the bound on `r` given by the point where `-M / H'` is largest forces
`-K · C > 2 H' · C ≥ 2`, a contradiction (`ConeSurface.false_of_separating`). The face lemma needs
a divisor that is not numerically trivial; two values of `c` and the assumption on `H'` give one.
-/

universe u

open AlgebraicGeometry Order

namespace MinimalModel

/-! ## Adding finitely many rays to a closed cone -/

section AddCone

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The set of the sums `a + ∑ c t • t` with `a ∈ W` and `c t ≥ 0` for `t ∈ T`. -/
def addCone (W : Set E) (T : Finset E) : Set E :=
  {y | ∃ a ∈ W, ∃ c : E → ℝ, (∀ t ∈ T, 0 ≤ c t) ∧ y = a + ∑ t ∈ T, c t • t}

/-- Adding no ray does not change the set. -/
theorem addCone_empty (W : Set E) : addCone W ∅ = W := by
  ext y
  constructor
  · rintro ⟨a, ha, c, -, rfl⟩
    simpa using ha
  · intro hy
    exact ⟨y, hy, 0, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩

/-- Adding one more ray. -/
theorem addCone_insert [DecidableEq E] (W : Set E) {T : Finset E} {t : E} (ht : t ∉ T) :
    addCone W (insert t T) = {y | ∃ s : ℝ, 0 ≤ s ∧ y - s • t ∈ addCone W T} := by
  ext y
  constructor
  · rintro ⟨a, ha, c, hc, rfl⟩
    refine ⟨c t, hc t (Finset.mem_insert_self t T), a, ha, c,
      fun u hu => hc u (Finset.mem_insert_of_mem hu), ?_⟩
    rw [Finset.sum_insert ht]
    abel
  · rintro ⟨s, hs, a, ha, c, hc, hy⟩
    have hsum : ∑ u ∈ T, Function.update c t s u • u = ∑ u ∈ T, c u • u :=
      Finset.sum_congr rfl fun u hu => by
        rw [Function.update_of_ne (fun h : u = t => ht (h ▸ hu))]
    refine ⟨a, ha, Function.update c t s, fun u hu => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hu with rfl | hu
      · rw [Function.update_self]
        exact hs
      · rw [Function.update_of_ne (fun h : u = t => ht (h ▸ hu))]
        exact hc u hu
    · rw [Finset.sum_insert ht, Function.update_self, hsum]
      rw [sub_eq_iff_eq_add] at hy
      rw [hy]
      abel

/-- A sum of two points of `addCone W T` lies in it, when `W` is closed under addition. -/
theorem add_mem_addCone {W : Set E} (hW : ∀ a ∈ W, ∀ b ∈ W, a + b ∈ W) {T : Finset E}
    {y y' : E} (hy : y ∈ addCone W T) (hy' : y' ∈ addCone W T) : y + y' ∈ addCone W T := by
  obtain ⟨a, ha, c, hc, rfl⟩ := hy
  obtain ⟨a', ha', c', hc', rfl⟩ := hy'
  refine ⟨a + a', hW a ha a' ha', c + c', fun t ht => add_nonneg (hc t ht) (hc' t ht), ?_⟩
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

/-- A nonnegative multiple of a point of `addCone W T` lies in it, when `W` is a cone. -/
theorem smul_mem_addCone {W : Set E} (hW : ∀ s : ℝ, 0 ≤ s → ∀ a ∈ W, s • a ∈ W)
    {T : Finset E} {s : ℝ} (hs : 0 ≤ s) {y : E} (hy : y ∈ addCone W T) :
    s • y ∈ addCone W T := by
  obtain ⟨a, ha, c, hc, rfl⟩ := hy
  refine ⟨s • a, hW s hs a ha, s • c, fun t ht => mul_nonneg hs (hc t ht), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, Finset.smul_sum]

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- Let `W` be a closed set on which the continuous linear form `h` is nonnegative, and `t` a point
with `h t > 0`. Then the set of the `y` with `y - s t ∈ W` for some `s ≥ 0` is closed. Such an `s`
is at most `h y / h t`, so the set is the projection of a closed subset of `E × [0, 1]`. -/
theorem isClosed_setOf_sub_smul_mem {W : Set E} (hW : IsClosed W) (h : E →L[ℝ] ℝ)
    (hWh : ∀ w ∈ W, 0 ≤ h w) {t : E} (ht : 0 < h t) :
    IsClosed {y | ∃ s : ℝ, 0 ≤ s ∧ y - s • t ∈ W} := by
  have heq : {y | ∃ s : ℝ, 0 ≤ s ∧ y - s • t ∈ W} =
      Prod.fst '' {p : E × unitInterval | 0 ≤ h p.1 ∧
        p.1 - ((p.2 : ℝ) * h p.1 / h t) • t ∈ W} := by
    ext y
    constructor
    · rintro ⟨s, hs, hy⟩
      have hle : s * h t ≤ h y := by
        have := hWh _ hy
        rw [map_sub, map_smul, smul_eq_mul] at this
        linarith
      have hy0 : 0 ≤ h y := le_trans (mul_nonneg hs ht.le) hle
      rcases hy0.lt_or_eq with hpos | hzero
      · refine ⟨(y, ⟨s * h t / h y, div_nonneg (mul_nonneg hs ht.le) hpos.le,
          (div_le_one hpos).mpr hle⟩), ⟨hpos.le, ?_⟩, rfl⟩
        have hs' : s * h t / h y * h y / h t = s := by
          rw [div_mul_cancel₀ _ hpos.ne', mul_div_assoc, div_self ht.ne', mul_one]
        show y - (s * h t / h y * h y / h t) • t ∈ W
        rw [hs']
        exact hy
      · have hs0 : s = 0 := by
          refine le_antisymm ?_ hs
          by_contra hc
          push Not at hc
          have := mul_pos hc ht
          linarith
        refine ⟨(y, ⟨0, le_rfl, zero_le_one⟩), ⟨hy0, ?_⟩, rfl⟩
        show y - ((0 : ℝ) * h y / h t) • t ∈ W
        rw [zero_mul, zero_div]
        rw [hs0] at hy
        exact hy
    · rintro ⟨⟨y', u⟩, ⟨hy0, hy⟩, rfl⟩
      exact ⟨_, div_nonneg (mul_nonneg u.2.1 hy0) ht.le, hy⟩
  rw [heq]
  refine isClosedMap_fst_of_compactSpace _ ?_
  refine IsClosed.inter (isClosed_le continuous_const (h.continuous.comp continuous_fst)) ?_
  refine hW.preimage ?_
  exact continuous_fst.sub ((((continuous_subtype_val.comp continuous_snd).mul
    (h.continuous.comp continuous_fst)).div_const _).smul continuous_const)

/-- Adding finitely many rays to a closed set on which `h` is nonnegative gives a closed set,
when `h` is positive on each added ray. -/
theorem isClosed_addCone {W : Set E} (hW : IsClosed W) (h : E →L[ℝ] ℝ)
    (hWh : ∀ w ∈ W, 0 ≤ h w) (T : Finset E) (hT : ∀ t ∈ T, 0 < h t) :
    IsClosed (addCone W T) ∧ ∀ y ∈ addCone W T, 0 ≤ h y := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [addCone_empty]
    exact ⟨hW, hWh⟩
  | @insert t T ht ih =>
    obtain ⟨h1, h2⟩ := ih fun u hu => hT u (Finset.mem_insert_of_mem hu)
    have htp := hT t (Finset.mem_insert_self t T)
    rw [addCone_insert W ht]
    refine ⟨isClosed_setOf_sub_smul_mem h1 h h2 htp, ?_⟩
    rintro y ⟨s, hs, hy⟩
    have := h2 _ hy
    rw [map_sub, map_smul, smul_eq_mul] at this
    nlinarith [mul_nonneg hs htp.le]

end AddCone

namespace Surface

variable {k : Type u} [Field k]

namespace ConeSurface

variable {A : PairModel k} {H : Divisor ℤ A.X} (S : ConeSurface A H)
include S

/-! ## Linearity in the divisor -/

omit S in
/-- `Divisor.toReal` commutes with finite sums. -/
theorem toReal_sum {ι : Type*} (s : Finset ι) (D : ι → Divisor ℤ A.X) :
    (∑ i ∈ s, D i).toReal = ∑ i ∈ s, (D i).toReal :=
  map_sum (AddMonoidHom.mk' Divisor.toReal Divisor.toReal_add) D s

/-- A class of `N₁(X)` is additive in the divisor. -/
theorem apply_rc_add {y : CurveSpace A.X} (hy : y ∈ A.I.N₁) (D D' : Divisor ℝ A.X) :
    y (S.rc (D + D')) = y (S.rc D) + y (S.rc D') := by
  obtain ⟨Y, rfl⟩ := exists_divClass_eq A.I S.dim_eq hy
  simp only [divClass_apply, S.rc_coe]
  exact S.inter_add_left' D D' Y

/-- A class of `N₁(X)` is homogeneous in the divisor. -/
theorem apply_rc_smul {y : CurveSpace A.X} (hy : y ∈ A.I.N₁) (r : ℝ) (D : Divisor ℝ A.X) :
    y (S.rc (r • D)) = r * y (S.rc D) := by
  obtain ⟨Y, rfl⟩ := exists_divClass_eq A.I S.dim_eq hy
  simp only [divClass_apply, S.rc_coe]
  exact S.inter_smul_left' r D Y

/-- A class of `N₁(X)` commutes with finite sums of divisors. -/
theorem apply_rc_sum {y : CurveSpace A.X} (hy : y ∈ A.I.N₁) {ι : Type*} (s : Finset ι)
    (D : ι → Divisor ℝ A.X) : y (S.rc (∑ i ∈ s, D i)) = ∑ i ∈ s, y (S.rc (D i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have := S.apply_rc_smul hy 0 0
    rwa [zero_smul, zero_mul] at this
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, S.apply_rc_add hy, ih]

/-! ## Separating a class from a closed cone by an integral divisor -/

/-- A continuous linear form on the space of curve classes is, on `N₁(X)`, a combination of the
values on the divisors of finitely many curves. The values on finitely many curves determine a
class of `N₁(X)`, so the evaluation map has a left inverse. -/
theorem exists_repr (f : CurveSpace A.X →L[ℝ] ℝ) :
    ∃ (n : ℕ) (c : Fin n → Curve A.X) (a : Fin n → ℝ),
      ∀ y ∈ A.I.N₁, f y = ∑ j, y (S.rc (S.toDiv (c j))) * a j := by
  obtain ⟨n, c, hc⟩ := exists_fin_curves A.I
  let ev : A.I.N₁ →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun y j => y.1 (S.rc (S.toDiv (c j)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : LinearMap.ker ev = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨Y, hY⟩ := exists_divClass_eq A.I S.dim_eq y.2
    have h0 : ∀ j, A.I.dot Y (c j) = 0 := fun j => by
      have := congrFun hy j
      change y.1 (S.rc (S.toDiv (c j))) = 0 at this
      rwa [← hY, S.divClass_toDiv_apply] at this
    apply Subtype.ext
    rw [← hY]
    exact (S.divClass_eq_zero_iff Y).mpr (hc (S.rc Y) h0)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective ev hinj
  let F : (Fin n → ℝ) →ₗ[ℝ] ℝ := (f.toLinearMap.comp A.I.N₁.subtype).comp g
  refine ⟨n, c, fun j => F fun i => if j = i then 1 else 0, fun y hy => ?_⟩
  have h1 : g (ev ⟨y, hy⟩) = ⟨y, hy⟩ := by
    rw [← LinearMap.comp_apply, hg, LinearMap.id_apply]
  have h2 : f y = F (ev ⟨y, hy⟩) := by
    simp only [F, LinearMap.comp_apply, h1]
    rfl
  rw [h2, LinearMap.pi_apply_eq_sum_univ F]
  rfl

/-- Let `V` be a closed convex cone in `NE(X)` and `z` a class of `NE(X)` outside `V`. Then some
integral divisor `M` is positive on each nonzero class of `V` and negative on `z`. The
Hahn-Banach theorem gives a real form `φ ≥ 0` on `V` with `φ (z) < 0`; on `N₁(X)` it is a real
combination of divisors of curves, and `M` is an integral approximation of `N φ + m H`. -/
theorem exists_integral_of_not_mem {V : Set (CurveSpace A.X)} (hVc : IsClosed V)
    (hVNE : V ⊆ A.I.coneOfCurves) (h0V : (0 : CurveSpace A.X) ∈ V)
    (hadd : ∀ a ∈ V, ∀ b ∈ V, a + b ∈ V) (hsmul : ∀ t : ℝ, 0 ≤ t → ∀ a ∈ V, t • a ∈ V)
    {z : CurveSpace A.X} (hz : z ∈ A.I.coneOfCurves) (hzV : z ∉ V) :
    ∃ M : Divisor ℤ A.X, (∀ y ∈ V, y ≠ 0 → 0 < y (S.rc M.toReal)) ∧
      z (S.rc M.toReal) < 0 := by
  have hconv : Convex ℝ V := fun x hx y hy a b ha hb _ =>
    hadd _ (hsmul a ha x hx) _ (hsmul b hb y hy)
  obtain ⟨f, u, hfu, huz⟩ := geometric_hahn_banach_closed_point hconv hVc hzV
  have hu : 0 < u := by
    have := hfu 0 h0V
    rwa [map_zero] at this
  have hfV : ∀ y ∈ V, f y ≤ 0 := by
    intro y hy
    by_contra hpos
    push Not at hpos
    have := hfu _ (hsmul (2 * u / f y) (by positivity) y hy)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at this
    linarith
  obtain ⟨n, c, a, ha⟩ := S.exists_repr f
  choose κ hκ0 hκ using fun j => S.exists_abs_le (S.toDiv (c j))
  obtain ⟨m, hm⟩ := exists_nat_gt (∑ j, κ j)
  have hz0 : z ≠ 0 := fun h => hzV (h ▸ h0V)
  have hzH := S.apply_H_pos hz hz0
  have hfz : 0 < f z := hu.trans huz
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑ j, κ j + m) * z (S.rc H.toReal) / f z)
  set M : Divisor ℤ A.X :=
    ∑ j, ⌊-((N : ℝ) * a j)⌋ • Finsupp.single (S.prime (c j)) 1 + (m : ℤ) • H with hMdef
  have hMy : ∀ y ∈ A.I.N₁, y (S.rc M.toReal) =
      ∑ j, (⌊-((N : ℝ) * a j)⌋ : ℝ) * y (S.rc (S.toDiv (c j))) + m * y (S.rc H.toReal) := by
    intro y hy
    rw [hMdef, Divisor.toReal_add, toReal_sum, S.apply_rc_add hy, S.apply_rc_sum hy,
      Divisor.toReal_zsmul, S.apply_rc_smul hy, Int.cast_natCast]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Divisor.toReal_zsmul, ← S.toDiv_eq, S.apply_rc_smul hy]
  have hid : ∀ y ∈ A.I.N₁, y (S.rc M.toReal) = -((N : ℝ) * f y) +
      ∑ j, ((⌊-((N : ℝ) * a j)⌋ : ℝ) + N * a j) * y (S.rc (S.toDiv (c j))) +
      m * y (S.rc H.toReal) := by
    intro y hy
    rw [hMy y hy, ha y hy, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have herr : ∀ y ∈ A.I.coneOfCurves,
      |∑ j, ((⌊-((N : ℝ) * a j)⌋ : ℝ) + N * a j) * y (S.rc (S.toDiv (c j)))| ≤
        (∑ j, κ j) * y (S.rc H.toReal) := by
    intro y hy
    calc _ ≤ ∑ j, |((⌊-((N : ℝ) * a j)⌋ : ℝ) + N * a j) * y (S.rc (S.toDiv (c j)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, κ j * y (S.rc H.toReal) := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          have h1 : |(⌊-((N : ℝ) * a j)⌋ : ℝ) + N * a j| ≤ 1 := by
            rw [abs_le]
            constructor <;>
              linarith [Int.floor_le (-((N : ℝ) * a j)), Int.lt_floor_add_one (-((N : ℝ) * a j))]
          calc _ ≤ 1 * |y (S.rc (S.toDiv (c j)))| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ ≤ κ j * y (S.rc H.toReal) := by
              rw [one_mul]
              exact hκ j y hy
      _ = (∑ j, κ j) * y (S.rc H.toReal) := by rw [Finset.sum_mul]
  refine ⟨M, fun y hy hy0 => ?_, ?_⟩
  · have hyNE := hVNE hy
    have hyH := S.apply_H_pos hyNE hy0
    rw [hid y (A.I.mem_N₁_of_mem_coneOfCurves hyNE)]
    have h1 := (abs_le.mp (herr y hyNE)).1
    have h2 : 0 ≤ -((N : ℝ) * f y) := by
      have := hfV y hy
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    nlinarith
  · rw [hid z (A.I.mem_N₁_of_mem_coneOfCurves hz)]
    have h1 := (abs_le.mp (herr z hz)).2
    rw [div_lt_iff₀ hfz] at hN
    nlinarith

/-! ## The contradiction -/

/-- For a rational `c` slightly larger than the largest value `t₀` of `-M / H'` on `NE(X)`, the
divisor `M + c H'` is numerically a multiple of `K`. This is the core of
`MinimalModel.Surface.ConeSurface.false_of_separating`: the nef threshold of `K` on the
`H'`-positive divisor `den(c) (M + c H')` is rational, and its face contains a `K`-negative curve,
which is either in `V` or forces `H'` to be numerically proportional to `K`. -/
theorem exists_eq_smul_of_lt [IsAlgClosed k] (h6 : IntersectionNumberBasics k)
    (hA : A.IsSmoothSurface) {H' M : Divisor ℤ A.X}
    (hH' : ∀ z ∈ A.I.coneOfCurves, z ≠ 0 → 0 < z (S.rc H'.toReal))
    (hH'K : ∀ a : ℝ, divClass A.I H'.toReal ≠ a • divClass A.I A.P.K.K.toReal)
    {ε : ℝ} (hε : 0 < ε) {V : Set (CurveSpace A.X)}
    (hV2 : ∀ C : Curve A.X, A.I.dot A.P.K.K.toReal C < 0 → A.I.dot (S.toDiv C) C ≤ 0 →
      A.I.curveClass C ∈ V)
    (hMV : ∀ y ∈ V, y ≠ 0 → 0 < y (S.rc M.toReal)) {t₀ : ℝ} (ht₀pos : 0 < t₀)
    (hMH' : ∀ y ∈ A.I.coneOfCurves, -y (S.rc M.toReal) ≤ t₀ * y (S.rc H'.toReal))
    {w₀ : CurveSpace A.X} (hw : w₀ ∈ A.I.coneOfCurves) (hwH' : 0 < w₀ (S.rc H'.toReal))
    (hwM : w₀ (S.rc M.toReal) = -t₀ * w₀ (S.rc H'.toReal))
    (hwK : w₀ (S.rc A.P.K.K.toReal) < -ε * w₀ (S.rc H'.toReal))
    (hKn : ¬ IsNef A.I A.P.K.K.toReal) (hK0 : divClass A.I A.P.K.K.toReal ≠ 0)
    (c : ℚ) (hc1 : t₀ < c) (hc2 : (c : ℝ) < t₀ * (1 + ε / 2)) :
    ∃ ρ : ℝ, divClass A.I (M.toReal + (c : ℝ) • H'.toReal) = ρ • divClass A.I A.P.K.K.toReal := by
  set K := A.P.K.K with hKdef
  have hwN1 := A.I.mem_N₁_of_mem_coneOfCurves hw
  have hcpos : (0 : ℝ) < c := ht₀pos.trans hc1
  have hq : (0 : ℝ) < c.den := Nat.cast_pos.mpr c.pos
  have hcq : (c.den : ℝ) * c = c.num := by
    rw [Rat.cast_def, mul_div_cancel₀ _ hq.ne']
  set Aint : Divisor ℤ A.X := (c.den : ℤ) • M + c.num • H' with hAint
  have hAR : Aint.toReal = (c.den : ℝ) • (M.toReal + (c : ℝ) • H'.toReal) := by
    rw [hAint, Divisor.toReal_add, Divisor.toReal_zsmul, Divisor.toReal_zsmul, smul_add,
      smul_smul, hcq, Int.cast_natCast]
  have hAy : ∀ y ∈ A.I.N₁, y (S.rc Aint.toReal) =
      c.den * (y (S.rc M.toReal) + c * y (S.rc H'.toReal)) := by
    intro y hy
    rw [hAR, S.apply_rc_smul hy, S.apply_rc_add hy, S.apply_rc_smul hy]
  have hApos : ∀ y ∈ A.I.coneOfCurves, y ≠ 0 → 0 < y (S.rc Aint.toReal) := by
    intro y hy hy0
    rw [hAy y (A.I.mem_N₁_of_mem_coneOfCurves hy)]
    have h1 := hMH' y hy
    have h2 := hH' y hy hy0
    have : 0 < (c - t₀) * y (S.rc H'.toReal) := mul_pos (by linarith) h2
    have : 0 < y (S.rc M.toReal) + c * y (S.rc H'.toReal) := by linarith
    positivity
  have hAnef : IsNef A.I Aint.toReal := fun C => by
    have := hApos _ (S.curveClass_mem C) (S.curveClass_ne_zero C)
    rw [S.curveClass_rc] at this
    exact this.le
  obtain ⟨u, v, hv, hr⟩ := S.nefThreshold_eq_div h6 hA hApos hKn
  set r := nefThreshold A.I Aint.toReal K.toReal with hrdef
  have hr0 : 0 ≤ r := nefThreshold_nonneg A.I (S.rCartier _) (S.rCartier _) hAnef hKn
  have hLnef : IsNef A.I (Aint.toReal + r • K.toReal) :=
    isNef_nefThreshold A.I (S.rCartier _) (S.rCartier _) hAnef hKn
  -- The face of `A + r K` is not zero.
  obtain ⟨y, hy, hy0, hyL⟩ : ∃ y ∈ A.I.coneOfCurves, y ≠ 0 ∧
      y (S.rc (Aint.toReal + r • K.toReal)) = 0 := by
    by_contra hno
    push Not at hno
    have hLpos : ∀ y ∈ A.I.coneOfCurves, y ≠ 0 →
        0 < y (S.rc (Aint.toReal + r • K.toReal)) := fun y hy hy0 =>
      lt_of_le_of_ne (S.apply_nonneg_of_isNef hLnef hy) (hno y hy hy0).symm
    obtain ⟨s, hs, hsn⟩ := S.exists_isNef_add_smul hLpos K.toReal
    rw [add_assoc, ← add_smul] at hsn
    have := le_nefThreshold A.I (S.rCartier _) (S.rCartier _) hKn (by linarith) hsn
    linarith
  have hyN1 := A.I.mem_N₁_of_mem_coneOfCurves hy
  have hyK : y (S.rc K.toReal) < 0 := by
    rw [S.apply_rc_add hyN1, S.apply_rc_smul hyN1] at hyL
    have := hApos y hy hy0
    by_contra hle
    push Not at hle
    linarith [mul_nonneg hr0 hle]
  -- The integral divisor `v (A + r K) = v A + u K`.
  set Lint : Divisor ℤ A.X := (v : ℤ) • Aint + (u : ℤ) • K with hLint
  have hLR : Lint.toReal = (v : ℝ) • (Aint.toReal + r • K.toReal) := by
    rw [hLint, Divisor.toReal_add, Divisor.toReal_zsmul, Divisor.toReal_zsmul, smul_add,
      smul_smul, hr, Int.cast_natCast, Int.cast_natCast,
      mul_div_cancel₀ _ (Nat.cast_pos.mpr hv).ne']
  have hLnef' : IsNef A.I Lint.toReal := fun C => by
    rw [hLR, S.dot_smul]
    exact mul_nonneg (Nat.cast_nonneg v) (hLnef C)
  have hLdot : ∀ C, A.I.dot Lint.toReal C =
      v * (c.den * (A.I.dot M.toReal C + c * A.I.dot H'.toReal C) +
        r * A.I.dot K.toReal C) := fun C => by
    rw [hLR, S.dot_smul, S.dot_add, hAR, S.dot_smul, S.dot_add, S.dot_smul, S.dot_smul]
  by_cases htriv : ∃ C, A.I.dot Lint.toReal C ≠ 0
  swap
  · -- `v A + u K` is numerically trivial.
    push Not at htriv
    have h0 := (S.divClass_eq_zero_iff _).mpr htriv
    rw [hLR, map_smul, map_add, hAR, map_smul, map_smul] at h0
    have hv' : (v : ℝ) ≠ 0 := (Nat.cast_pos.mpr hv).ne'
    have h1 := (smul_eq_zero.mp h0).resolve_left hv'
    have h2 := eq_neg_of_add_eq_zero_left h1
    refine ⟨-r / c.den, ?_⟩
    calc divClass A.I (M.toReal + (c : ℝ) • H'.toReal)
        = (c.den : ℝ)⁻¹ • ((c.den : ℝ) • divClass A.I (M.toReal + (c : ℝ) • H'.toReal)) := by
          rw [smul_smul, inv_mul_cancel₀ hq.ne', one_smul]
      _ = (-r / c.den) • divClass A.I K.toReal := by
          rw [h2, smul_neg, smul_smul, ← neg_smul]
          congr 1
          ring
  exfalso
  have hyL' : y (S.rc Lint.toReal) = 0 := by
    rw [hLR, S.apply_rc_smul hyN1, hyL, mul_zero]
  obtain ⟨C, hLC, hKC, hC⟩ := S.exists_curve_of_face hLnef' htriv hy hyL' hyK
  rcases hC with hC | hC
  · have hCV := hV2 C hKC hC
    have hMC : 0 < A.I.dot M.toReal C := by
      have := hMV _ hCV (S.curveClass_ne_zero C)
      rwa [S.curveClass_rc] at this
    have hKC2 := S.neg_two_le_dot_K hC
    have hH'C : 1 ≤ A.I.dot H'.toReal C := by
      obtain ⟨d, hd⟩ := S.exists_dot_eq_intCast H' C
      have hpos := hH' _ (S.curveClass_mem C) (S.curveClass_ne_zero C)
      rw [S.curveClass_rc, hd] at hpos
      rw [hd]
      have : (0 : ℤ) < d := by exact_mod_cast hpos
      exact_mod_cast this
    have hE1 : c.den * (A.I.dot M.toReal C + c * A.I.dot H'.toReal C) +
        r * A.I.dot K.toReal C = 0 := by
      rw [hLdot] at hLC
      exact (mul_eq_zero.mp hLC).resolve_left (Nat.cast_pos.mpr hv).ne'
    have hE2 : 0 ≤ c.den * (w₀ (S.rc M.toReal) + c * w₀ (S.rc H'.toReal)) +
        r * w₀ (S.rc K.toReal) := by
      have := S.apply_nonneg_of_isNef hLnef hw
      rwa [S.apply_rc_add hwN1, S.apply_rc_smul hwN1, hAy w₀ hwN1] at this
    rw [hwM] at hE2
    have i1 : r * ε ≤ c.den * (c - t₀) := by
      have h3 : r * w₀ (S.rc K.toReal) ≤ r * (-ε * w₀ (S.rc H'.toReal)) :=
        mul_le_mul_of_nonneg_left hwK.le hr0
      have h4 : r * ε * w₀ (S.rc H'.toReal) ≤ c.den * (c - t₀) * w₀ (S.rc H'.toReal) := by
        linarith
      exact le_of_mul_le_mul_right h4 hwH'
    have i2 : c.den * c < 2 * r := by
      have h3 : 0 < c.den * A.I.dot M.toReal C := mul_pos hq hMC
      have h4 : c.den * c * 1 ≤ c.den * c * A.I.dot H'.toReal C :=
        mul_le_mul_of_nonneg_left hH'C (mul_pos hq hcpos).le
      have h5 : r * -A.I.dot K.toReal C ≤ r * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) hr0
      linarith
    have i3 : c * ε < 2 * (c - t₀) := by
      have h3 : c.den * c * ε < 2 * r * ε := mul_lt_mul_of_pos_right i2 hε
      have h4 : (c.den : ℝ) * (c * ε) < c.den * (2 * (c - t₀)) := by linarith
      exact lt_of_mul_lt_mul_left h4 hq.le
    rcases le_or_gt 2 ε with h | h
    · linarith [mul_le_mul_of_nonneg_left h hcpos.le]
    · have h3 : (c : ℝ) * (2 - ε) < t₀ * (1 + ε / 2) * (2 - ε) :=
        mul_lt_mul_of_pos_right hc2 (by linarith)
      linarith [mul_nonneg ht₀pos.le (sq_nonneg ε)]
  · obtain ⟨α, hα⟩ := hC _ (divClass_mem_N₁ A.I S.dim_eq H'.toReal)
    obtain ⟨β, hβ⟩ := hC _ (divClass_mem_N₁ A.I S.dim_eq K.toReal)
    have hβ0 : β ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hβ
      exact hK0 hβ
    refine hH'K (α / β) ?_
    rw [hα, hβ, smul_smul, div_mul_cancel₀ _ hβ0]

/-- The separation argument. Let `H'` be an integral divisor, positive on the nonzero classes of
`NE(X)` and not numerically proportional to `K`, and `V` a set containing the classes `y` of
`NE(X)` with `(K + ε H') · y ≥ 0` and the classes of the `K`-negative curves `C` with `C² ≤ 0`.
Then no integral divisor `M` is positive on the nonzero classes of `V` and negative on a class of
`NE(X)`. -/
theorem false_of_separating [IsAlgClosed k] (h6 : IntersectionNumberBasics k)
    (hA : A.IsSmoothSurface) {H' : Divisor ℤ A.X}
    (hH' : ∀ z ∈ A.I.coneOfCurves, z ≠ 0 → 0 < z (S.rc H'.toReal))
    (hH'K : ∀ a : ℝ, divClass A.I H'.toReal ≠ a • divClass A.I A.P.K.K.toReal)
    {ε : ℝ} (hε : 0 < ε) {V : Set (CurveSpace A.X)}
    (hV1 : ∀ y ∈ A.I.coneOfCurves, 0 ≤ y (S.rc (A.P.K.K.toReal + ε • H'.toReal)) → y ∈ V)
    (hV2 : ∀ C : Curve A.X, A.I.dot A.P.K.K.toReal C < 0 → A.I.dot (S.toDiv C) C ≤ 0 →
      A.I.curveClass C ∈ V)
    {M : Divisor ℤ A.X} (hMV : ∀ y ∈ V, y ≠ 0 → 0 < y (S.rc M.toReal))
    {z : CurveSpace A.X} (hz : z ∈ A.I.coneOfCurves) (hzM : z (S.rc M.toReal) < 0) : False := by
  set K := A.P.K.K with hKdef
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact lt_irrefl _ hzM
  have hbase0 : ∀ x ∈ S.coneN₁ ∩ {x | S.evalN₁ H.toReal x = 1}, x.1 ≠ 0 := by
    intro x hx h
    have h1 : x.1 (S.rc H.toReal) = 1 := hx.2
    rw [h] at h1
    exact zero_ne_one h1
  -- The largest value `t₀` of `-M / H'` on `NE(X)`, attained at `w₀`.
  have hcont : ContinuousOn (fun x => -S.evalN₁ M.toReal x / S.evalN₁ H'.toReal x)
      (S.coneN₁ ∩ {x | S.evalN₁ H.toReal x = 1}) :=
    ((S.evalN₁ M.toReal).continuous.neg.continuousOn).div
      (S.evalN₁ H'.toReal).continuous.continuousOn fun x hx => (hH' x.1 hx.1 (hbase0 x hx)).ne'
  obtain ⟨hzb, hzb1⟩ := S.smul_mem_base hz hz0
  obtain ⟨w, hwB, hmax⟩ := S.isCompact_base'.exists_isMaxOn ⟨_, S.mem_base_of hzb hzb1⟩ hcont
  set t₀ := -S.evalN₁ M.toReal w / S.evalN₁ H'.toReal w with ht₀
  have hratio : ∀ y ∈ A.I.coneOfCurves, y ≠ 0 →
      -y (S.rc M.toReal) / y (S.rc H'.toReal) ≤ t₀ := by
    intro y hy hy0
    obtain ⟨hyb, hyb1⟩ := S.smul_mem_base hy hy0
    have hle := hmax (S.mem_base_of hyb hyb1)
    have hyH := S.apply_H_pos hy hy0
    change -(((y (S.rc H.toReal))⁻¹ • y) (S.rc M.toReal)) /
      (((y (S.rc H.toReal))⁻¹ • y) (S.rc H'.toReal)) ≤ t₀ at hle
    rwa [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_neg,
      mul_div_mul_left _ _ (inv_ne_zero hyH.ne')] at hle
  have hMH' : ∀ y ∈ A.I.coneOfCurves, -y (S.rc M.toReal) ≤ t₀ * y (S.rc H'.toReal) := by
    intro y hy
    by_cases hy0 : y = 0
    · rw [hy0]
      simp
    rw [← div_le_iff₀ (hH' y hy hy0)]
    exact hratio y hy hy0
  have ht₀pos : 0 < t₀ := by
    have h := hratio z hz hz0
    have h' : 0 < -z (S.rc M.toReal) / z (S.rc H'.toReal) :=
      div_pos (neg_pos.mpr hzM) (hH' z hz hz0)
    linarith
  set w₀ := w.1 with hw₀
  have hw : w₀ ∈ A.I.coneOfCurves := hwB.1
  have hw0 : w₀ ≠ 0 := hbase0 w hwB
  have hwH' : 0 < w₀ (S.rc H'.toReal) := hH' w₀ hw hw0
  have hwM : w₀ (S.rc M.toReal) = -t₀ * w₀ (S.rc H'.toReal) := by
    change w₀ (S.rc M.toReal) = -(-w₀ (S.rc M.toReal) / w₀ (S.rc H'.toReal)) *
      w₀ (S.rc H'.toReal)
    rw [neg_div, neg_neg, div_mul_cancel₀ _ hwH'.ne']
  have hwN1 := A.I.mem_N₁_of_mem_coneOfCurves hw
  have hwK : w₀ (S.rc K.toReal) < -ε * w₀ (S.rc H'.toReal) := by
    by_contra hle
    push Not at hle
    have hwV : w₀ ∈ V := hV1 w₀ hw (by
      rw [S.apply_rc_add hwN1, S.apply_rc_smul hwN1]
      linarith)
    have := hMV w₀ hwV hw0
    nlinarith
  have hKn : ¬ IsNef A.I K.toReal := by
    intro hn
    have := S.apply_nonneg_of_isNef hn hw
    nlinarith
  have hK0 : divClass A.I K.toReal ≠ 0 := by
    intro h
    have := S.apply_nonneg_of_isNef (fun C => ((S.divClass_eq_zero_iff _).mp h C).ge) hw
    nlinarith
  have key : ∀ c : ℚ, t₀ < c → (c : ℝ) < t₀ * (1 + ε / 2) → ∃ ρ : ℝ,
      divClass A.I (M.toReal + (c : ℝ) • H'.toReal) = ρ • divClass A.I K.toReal :=
    S.exists_eq_smul_of_lt h6 hA hH' hH'K hε hV2 hMV ht₀pos hMH' hw hwH' hwM hwK hKn hK0
  obtain ⟨c₁, h1, h2⟩ := exists_rat_btwn (show t₀ < t₀ * (1 + ε / 2) by nlinarith)
  obtain ⟨c₂, h3, h4⟩ := exists_rat_btwn h1
  obtain ⟨ρ₁, e1⟩ := key c₁ h1 h2
  obtain ⟨ρ₂, e2⟩ := key c₂ h3 (h4.trans h2)
  rw [map_add, map_smul] at e1 e2
  have hc : (c₁ : ℝ) - c₂ ≠ 0 := sub_ne_zero.mpr h4.ne'
  have e3 : ((c₁ : ℝ) - c₂) • divClass A.I H'.toReal = (ρ₁ - ρ₂) • divClass A.I K.toReal := by
    rw [sub_smul, sub_smul, ← e1, ← e2]
    abel
  refine hH'K ((ρ₁ - ρ₂) / (c₁ - c₂)) ?_
  calc divClass A.I H'.toReal
      = ((c₁ : ℝ) - c₂)⁻¹ • (((c₁ : ℝ) - c₂) • divClass A.I H'.toReal) := by
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = ((ρ₁ - ρ₂) / (c₁ - c₂)) • divClass A.I K.toReal := by
        rw [e3, smul_smul, div_eq_inv_mul]

/-! ## The decomposition -/

/-- The separation step. Let `H'` be an integral divisor, positive on the nonzero classes of
`NE(X)` and not numerically proportional to `K`, and `ε > 0`. Then there is a finite set `T` of
classes of curves such that each class of `NE(X)` is a class `a` of `NE(X)` with
`(K + ε H') · a ≥ 0` plus a nonnegative combination of the classes of `T`. -/
theorem exists_finset_mem [IsAlgClosed k] (h6 : IntersectionNumberBasics k)
    (hA : A.IsSmoothSurface) {H' : Divisor ℤ A.X}
    (hH' : ∀ z ∈ A.I.coneOfCurves, z ≠ 0 → 0 < z (S.rc H'.toReal))
    (hH'K : ∀ a : ℝ, divClass A.I H'.toReal ≠ a • divClass A.I A.P.K.K.toReal)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (CurveSpace A.X), (∀ t ∈ T, ∃ C : Curve A.X, A.I.curveClass C = t) ∧
      ∀ z ∈ A.I.coneOfCurves, z ∈ addCone {y | y ∈ A.I.coneOfCurves ∧
        0 ≤ y (S.rc (A.P.K.K.toReal + ε • H'.toReal))} T := by
  classical
  obtain ⟨δ, hδ, hδH'⟩ := S.exists_pos_mul_le hH'
  set B := 2 / (ε * δ)
  set T := (S.finite_curveClass B).toFinset with hTdef
  set W := {y : CurveSpace A.X | y ∈ A.I.coneOfCurves ∧
    0 ≤ y (S.rc (A.P.K.K.toReal + ε • H'.toReal))} with hWdef
  have hT : ∀ t ∈ T, ∃ C : Curve A.X, A.I.curveClass C = t := by
    intro t ht
    obtain ⟨C, hC, -⟩ := (S.finite_curveClass B).mem_toFinset.mp ht
    exact ⟨C, hC⟩
  refine ⟨T, hT, ?_⟩
  have hTNE : ∀ t ∈ T, t ∈ A.I.coneOfCurves := fun t ht => by
    obtain ⟨C, rfl⟩ := hT t ht
    exact S.curveClass_mem C
  have hWc : IsClosed W :=
    S.isClosed_coneOfCurves.inter (isClosed_le continuous_const (continuous_apply _))
  have hWadd : ∀ a ∈ W, ∀ b ∈ W, a + b ∈ W := fun a ha b hb =>
    ⟨A.I.coneOfCurves.add_mem ha.1 hb.1, by rw [Pi.add_apply]; exact add_nonneg ha.2 hb.2⟩
  have hWsmul : ∀ s : ℝ, 0 ≤ s → ∀ a ∈ W, s • a ∈ W := fun s hs a ha => by
    refine ⟨?_, by rw [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hs ha.2⟩
    exact A.I.coneOfCurves.smul_mem hs ha.1
  have hVNE : addCone W T ⊆ A.I.coneOfCurves := by
    rintro y ⟨a, ha, c, hc, rfl⟩
    refine A.I.coneOfCurves.add_mem ha.1 (A.I.coneOfCurves.sum_mem fun t ht => ?_)
    exact A.I.coneOfCurves.smul_mem (hc t ht) (hTNE t ht)
  let h : CurveSpace A.X →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : RCartier A.X => ℝ) (S.rc H.toReal)
  have hVc := (isClosed_addCone hWc h (fun w hw => S.apply_nonneg_of_isNef S.isNef_H hw.1) T
    fun t ht => S.apply_H_pos (hTNE t ht) fun h0 => by
      obtain ⟨C, rfl⟩ := hT t ht
      exact S.curveClass_ne_zero C h0).1
  have h0V : (0 : CurveSpace A.X) ∈ addCone W T :=
    ⟨0, ⟨A.I.coneOfCurves.zero_mem, by simp⟩, 0, fun _ _ => le_rfl,
      by simp⟩
  have hV1 : ∀ y ∈ A.I.coneOfCurves, 0 ≤ y (S.rc (A.P.K.K.toReal + ε • H'.toReal)) →
      y ∈ addCone W T := fun y hy hyK =>
    ⟨y, ⟨hy, hyK⟩, 0, fun _ _ => le_rfl, by simp⟩
  have hV2 : ∀ C : Curve A.X, A.I.dot A.P.K.K.toReal C < 0 → A.I.dot (S.toDiv C) C ≤ 0 →
      A.I.curveClass C ∈ addCone W T := by
    intro C hKC hCC
    by_cases hW : 0 ≤ A.I.curveClass C (S.rc (A.P.K.K.toReal + ε • H'.toReal))
    · exact hV1 _ (S.curveClass_mem C) hW
    push Not at hW
    rw [S.curveClass_rc, S.dot_add, S.dot_smul] at hW
    have hKC2 := S.neg_two_le_dot_K hCC
    have hδC := hδH' _ (S.curveClass_mem C)
    rw [S.curveClass_rc, S.curveClass_rc] at hδC
    have hHC : A.I.dot H.toReal C ≤ B := by
      rw [le_div_iff₀ (mul_pos hε hδ)]
      nlinarith [mul_le_mul_of_nonneg_left hδC hε.le]
    have hCT : A.I.curveClass C ∈ T :=
      (S.finite_curveClass B).mem_toFinset.mpr ⟨C, rfl, S.neg_one_le_dot_self hKC, hHC⟩
    refine ⟨0, ⟨A.I.coneOfCurves.zero_mem, by simp⟩,
      fun t => if t = A.I.curveClass C then 1 else 0, fun t _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp [hCT]
  intro z hz
  by_contra hzV
  obtain ⟨M, hMV, hzM⟩ := S.exists_integral_of_not_mem hVc hVNE h0V
    (fun a ha b hb => add_mem_addCone hWadd ha hb)
    (fun s hs a ha => smul_mem_addCone hWsmul hs ha) hz hzV
  exact S.false_of_separating h6 hA hH' hH'K hε hV1 hV2 hMV hz hzM

end ConeSurface

end Surface

end MinimalModel
