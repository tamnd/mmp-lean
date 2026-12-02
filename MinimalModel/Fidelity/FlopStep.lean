/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.FlopAmple
import MinimalModel.Fidelity.FlopSpaceCanonical
import MinimalModel.Fidelity.FlopSpaceIntersection
import MinimalModel.ForMathlib.FunctionFieldOpenImmersion

/-!
# The flop as a step of a program: a flip, the check F4 for S20

Let `X` be the small resolution of the projective quadric cone, with the torus divisors `D₀, …, D₄`, the contraction `f : X ⟶ Z` of the curve `C` and the swap `τ` of `Z`. The flop of `C` is `X⁺ = X` with the contraction `g = f ≫ τ`. This file shows that `f` and `g` are the two sides of a flip, the check F4 for S20.

* The source is the pair `(X, ¾ D₂ + ¾ D₄)` and the target is the pair `(X, ¾ D₁ + ¾ D₃)`, both with the canonical divisor `K = -3 D₃ - 3 D₄` (`MinimalModel.flopPairA`, `MinimalModel.flopPairB`).
* `-(K + ¾ D₂ + ¾ D₄)` is `ℝ`-linearly equivalent to `3/2 T s₀`, which is ample over `f` (`MinimalModel.isRAmpleOver_neg_flopPairA_KΔ`). `K + ¾ D₁ + ¾ D₃` is `ℝ`-linearly equivalent to `3/2 G`, which is ample over `g` (`MinimalModel.isRAmpleOver_flopPairB_KΔ`).
* The swap `τ` exchanges the base charts `1` and `2` of `Z`, so a prime divisor of `X` is the image under `f⁻¹ τ f` of a prime divisor in the same position after the swap of the charts. This sends `D₁` to `D₂` and `D₃` to `D₄`, so the boundary of the target is the strict transform of the boundary of the source (`MinimalModel.isStrictTransform_flop`).
* The contraction `g = f ≫ τ` is a small contraction (`MinimalModel.isSmallHom_flopContraction'`).
* `MinimalModel.flopStepData` is the step, and `MinimalModel.isFlip_flopPairModelA` says that it is a flip: the predicate `IsFlip` has an instance.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits Order AddMonoidAlgebra

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The swap of the base charts -/

section Swap

/-- The swap `τ` of `Z` exchanges the base charts `1` and `2` and keeps the charts `0` and `3`. -/
def flopBaseSwapC : Fin 4 → Fin 4 :=
  ![0, 2, 1, 3]

theorem flopBaseSwapC_swapC (c : Fin 4) : flopBaseSwapC (flopBaseSwapC c) = c := by
  fin_cases c <;> rfl

theorem flopBaseSwapMon_flopBaseGen (c : Fin 4) :
    flopBaseSwapMon (flopBaseGen c.castSucc) = flopBaseGen (flopBaseSwapC c).castSucc :=
  Subtype.ext (funext fun j => by fin_cases c <;> fin_cases j <;> rfl)

/-- The preimage under `τ` of the base chart `c` is the base chart `τ c`. -/
theorem flopBaseSwap_preimage_flopBaseOpen (c : Fin 4) :
    flopBaseSwap k ⁻¹ᵁ flopBaseOpen k c.castSucc = flopBaseOpen k (flopBaseSwapC c).castSucc := by
  change Proj.map (flopBaseSwapHom k) (flopBaseSwap_irrelevant k) ⁻¹ᵁ
      Proj.basicOpen (flopBaseGrading k) (single (flopBaseGen c.castSucc) (1 : k)) =
    Proj.basicOpen (flopBaseGrading k) (single (flopBaseGen (flopBaseSwapC c).castSucc) (1 : k))
  rw [Proj.map_preimage_basicOpen, gradedMapDomain_single, flopBaseSwapMon_flopBaseGen]

theorem flopBaseSwap_mem_flopBaseOpen_iff (c : Fin 4) (z : FlopZ k) :
    flopBaseSwap k z ∈ flopBaseOpen k c.castSucc ↔ z ∈ flopBaseOpen k (flopBaseSwapC c).castSucc :=
  SetLike.ext_iff.mp (flopBaseSwap_preimage_flopBaseOpen (k := k) c) z

/-- The swap is an involution on points. -/
theorem flopBaseSwap_flopBaseSwap_apply (z : FlopZ k) : flopBaseSwap k (flopBaseSwap k z) = z :=
  (Scheme.Hom.comp_apply (flopBaseSwap k) (flopBaseSwap k) z).symm.trans
    (congrArg (fun e : FlopZ k ⟶ FlopZ k => e z) (flopBaseSwap_comp_flopBaseSwap k))

/-- A point of `X` is in the chart `flopLift c` exactly when its image under `f` is in the base chart `c`. -/
theorem mem_flopOpen_iff_flopContraction_mem (c : Fin 4) (x : FlopX k) :
    x ∈ flopOpen k (flopVertex (flopLift c)) ↔ flopContraction k x ∈ flopBaseOpen k c.castSucc :=
  (SetLike.ext_iff.mp (flopContraction_preimage_flopBaseOpen (k := k) c) x).symm

/-- Let `f x = τ (f x')`. Then `x` is in the chart `flopLift c` exactly when `x'` is in the chart `flopLift (τ c)`. -/
theorem mem_flopOpen_iff_of_eq_swap {x x' : FlopX k}
    (h : flopContraction k x = flopBaseSwap k (flopContraction k x')) (c : Fin 4) :
    x ∈ flopOpen k (flopVertex (flopLift c)) ↔
      x' ∈ flopOpen k (flopVertex (flopLift (flopBaseSwapC c))) := by
  rw [mem_flopOpen_iff_flopContraction_mem, mem_flopOpen_iff_flopContraction_mem, h]
  exact flopBaseSwap_mem_flopBaseOpen_iff c _

end Swap

/-! ## The torus divisors in the four charts -/

section Torus

/-- A prime divisor of `X` that is in the four charts `flopLift c` exactly when `D_x` is, and that misses one of them, is `D_x`. -/
theorem eq_flopTorusPrime_of_mem_iff {P : PrimeDivisor (flopSpace k)} {x : Fin 5} {c₀ : Fin 4}
    (hx : flopGenVec (flopVertex (flopLift c₀)) x ≠ 0)
    (h : ∀ c : Fin 4, P.1 ∈ flopOpen k (flopVertex (flopLift c)) ↔
      flopGenVec (flopVertex (flopLift c)) x = 0) :
    P = flopTorusPrime k x := by
  obtain ⟨y, -, rfl⟩ := exists_eq_flopTorusPrime_of_notMem (i := flopVertex (flopLift c₀))
    fun h' => hx ((h c₀).mp h')
  have key : ∀ c : Fin 4, flopGenVec (flopVertex (flopLift c)) y = 0 ↔
      flopGenVec (flopVertex (flopLift c)) x = 0 :=
    fun c => (flopTorusPrime_mem_iff (k := k) _ y).symm.trans (h c)
  have hxy : y = x := by
    clear h
    revert hx key
    fin_cases c₀ <;> fin_cases x <;> fin_cases y <;> decide
  rw [hxy]

/-- Let the prime divisors `P` and `Q` be in the charts in the positions exchanged by `τ`, and let `D_x` and `D_y` be in the same positions. Then `D_y = Q` exactly when `D_x = P`. -/
theorem flopTorusPrime_eq_iff_of_mem_iff {P Q : PrimeDivisor (flopSpace k)}
    (h : ∀ c : Fin 4, P.1 ∈ flopOpen k (flopVertex (flopLift c)) ↔
      Q.1 ∈ flopOpen k (flopVertex (flopLift (flopBaseSwapC c))))
    {x y : Fin 5} {a b : Fin 4} (hx : flopGenVec (flopVertex (flopLift a)) x ≠ 0)
    (hy : flopGenVec (flopVertex (flopLift b)) y ≠ 0)
    (hxy : ∀ c : Fin 4, flopGenVec (flopVertex (flopLift c)) x = 0 ↔
      flopGenVec (flopVertex (flopLift (flopBaseSwapC c))) y = 0) :
    flopTorusPrime k y = Q ↔ flopTorusPrime k x = P := by
  constructor
  · rintro rfl
    exact (eq_flopTorusPrime_of_mem_iff hx fun c =>
      (h c).trans ((flopTorusPrime_mem_iff (k := k) _ y).trans (hxy c).symm)).symm
  · rintro rfl
    refine (eq_flopTorusPrime_of_mem_iff hy fun c => ?_).symm
    rw [← flopBaseSwapC_swapC c, ← h, flopTorusPrime_mem_iff]
    exact hxy _

/-- For each prime divisor `Q` of `X`, there is a prime divisor `P` of `X` with `f P = τ (f Q)`. The point `Q` is in a chart `flopLift c`, where `f` is an open immersion onto the base chart `c`. The swap sends it into the base chart `τ c`, which is the image of the chart `flopLift (τ c)`, and open immersions keep the coheight. -/
theorem exists_flopContraction_eq_swap (Q : PrimeDivisor (flopSpace k)) :
    ∃ P : PrimeDivisor (flopSpace k),
      flopContraction k P.1 = flopBaseSwap k (flopContraction k Q.1) := by
  obtain ⟨c, hc⟩ := exists_mem_flopOpen_flopLift Q
  obtain ⟨y, hy⟩ := (mem_range_awayι_flopContrS (flopLift c) Q.1).mpr hc
  have hy1 : coheight y = 1 := by
    rw [← coheight_isOpenImmersion
      (Proj.awayι (flopGrading k) (flopContrS k (flopLift c)) (flopContrS_mem k _) one_pos) y]
    exact (congrArg coheight hy).trans Q.2
  have hz1 : coheight (flopBaseSwap k (flopContraction k Q.1)) = 1 := by
    rw [coheight_isOpenImmersion (flopBaseSwap k), ← hy, flopContraction_awayι_apply,
      coheight_isOpenImmersion (flopContrPiece k (flopLift c)) y]
    exact hy1
  have hz : flopBaseSwap k (flopContraction k Q.1) ∈
      (flopContrPiece k (flopLift (flopBaseSwapC c))).opensRange := by
    rw [opensRange_flopContrPiece, flopBaseSwap_mem_flopBaseOpen_iff, flopBaseSwapC_swapC]
    exact (mem_flopOpen_iff_flopContraction_mem c Q.1).mp hc
  obtain ⟨y', hy'⟩ := Scheme.Hom.mem_opensRange.mp hz
  have hP : coheight (Proj.awayι (flopGrading k) (flopContrS k (flopLift (flopBaseSwapC c)))
      (flopContrS_mem k _) one_pos y') = 1 := by
    rw [coheight_isOpenImmersion (Proj.awayι (flopGrading k)
        (flopContrS k (flopLift (flopBaseSwapC c))) (flopContrS_mem k _) one_pos) y',
      ← coheight_isOpenImmersion (flopContrPiece k (flopLift (flopBaseSwapC c))) y', hy']
    exact hz1
  exact ⟨⟨_, hP⟩, (flopContraction_awayι_apply (flopLift (flopBaseSwapC c)) y').trans hy'⟩

end Torus

/-! ## The two pairs -/

section Pair

/-- The divisor `K + ¾ D_a + ¾ D_b` of `X` is `ℝ`-Cartier, since each divisor of `X` is Cartier. -/
theorem isRCartier_flopSpaceCanonical_add (a b : Fin 5) :
    IsRCartier ((flopSpaceCanonical k).K.toReal +
      (Finsupp.single (flopTorusPrime k a) (3 / 4 : ℝ) +
        Finsupp.single (flopTorusPrime k b) (3 / 4))) := by
  have h : Finsupp.single (flopTorusPrime k a) (3 / 4 : ℝ) +
        Finsupp.single (flopTorusPrime k b) (3 / 4) =
      (3 / 4 : ℝ) • Divisor.toReal (Finsupp.single (flopTorusPrime k a) (1 : ℤ)) +
        (3 / 4 : ℝ) • Divisor.toReal (Finsupp.single (flopTorusPrime k b) (1 : ℤ)) := by
    simp [Divisor.toReal, Finsupp.mapRange_single, Finsupp.smul_single]
  rw [h]
  exact Submodule.add_mem _ (Submodule.subset_span ⟨_, isCartier_flopSpace _, rfl⟩)
    (Submodule.add_mem _ (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, isCartier_flopSpace _, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, isCartier_flopSpace _, rfl⟩)))

variable (k) in
/-- The source of the flip: the pair `(X, ¾ D₂ + ¾ D₄)` with the canonical divisor `-3 D₃ - 3 D₄`. -/
def flopPairA : Pair (flopSpace k) where
  K := flopSpaceCanonical k
  Δ := Finsupp.single (flopTorusPrime k 2) (3 / 4) + Finsupp.single (flopTorusPrime k 4) (3 / 4)
  nonneg := add_nonneg (Finsupp.single_nonneg.mpr (by norm_num))
    (Finsupp.single_nonneg.mpr (by norm_num))
  rCartier := isRCartier_flopSpaceCanonical_add 2 4

variable (k) in
/-- The target of the flip: the pair `(X, ¾ D₁ + ¾ D₃)` with the canonical divisor `-3 D₃ - 3 D₄`. -/
def flopPairB : Pair (flopSpace k) where
  K := flopSpaceCanonical k
  Δ := Finsupp.single (flopTorusPrime k 1) (3 / 4) + Finsupp.single (flopTorusPrime k 3) (3 / 4)
  nonneg := add_nonneg (Finsupp.single_nonneg.mpr (by norm_num))
    (Finsupp.single_nonneg.mpr (by norm_num))
  rCartier := isRCartier_flopSpaceCanonical_add 1 3

variable (k) in
/-- Let `k` have characteristic zero. The source of the flip as a `PairModel`. -/
def flopPairModelA [CharZero k] : PairModel k where
  X := flopSpace k
  P := flopPairA k
  I := flopIntersectionData k
  projective := isProjective_flopSpace

variable (k) in
/-- Let `k` have characteristic zero. The target of the flip as a `PairModel`. -/
def flopPairModelB [CharZero k] : PairModel k where
  X := flopSpace k
  P := flopPairB k
  I := flopIntersectionData k
  projective := isProjective_flopSpace

/-- `-(K + ¾ D₂ + ¾ D₄) - 3/2 T s₀ = -3/4 (T g₂ - T s₀)`, and `T s₀` is ample over `f`. So `-(K + Δ)` is ample over `f`. -/
theorem isRAmpleOver_neg_flopPairA_KΔ :
    IsRAmpleOver (X := flopSpace k) (-(flopPairA k).KΔ) (flopContraction k) := by
  classical
  have hp : IsPrincipal (flopTorus k (fun x => (flopGenVec 2 x : ℤ)) -
      flopTorus k (fun x => (flopGenVec 0 x : ℤ))) := ⟨_, isDivOn_flopRatio 2 0⟩
  have hm : (-3 / 4 : ℝ) • (flopTorus k (fun x => (flopGenVec 2 x : ℤ)) -
      flopTorus k (fun x => (flopGenVec 0 x : ℤ))).toReal ∈
        Submodule.span ℝ (Divisor.toReal '' {E : Divisor ℤ (flopSpace k) | IsPrincipal E}) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hp, rfl⟩)
  refine ⟨1, fun _ => 3 / 2, fun _ => flopTorus k (fun x => (flopGenVec 0 x : ℤ)), one_pos,
    fun _ => by norm_num, fun _ => isRelAmple_flopTorus_flopContraction, ?_⟩
  rw [RLinEquiv, Fin.sum_univ_one]
  convert hm using 1
  ext P
  simp only [Pair.KΔ, flopPairA, flopSpaceCanonical_K, Divisor.toReal, Finsupp.neg_apply,
    Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply,
    flopTorus_apply, Fin.sum_univ_five, Finsupp.single_apply, smul_eq_mul, Fin.isValue]
  split_ifs <;> norm_num [flopGenVec]

/-- `K + ¾ D₁ + ¾ D₃ - 3/2 G = 9/2 (T g₄ - T s₀) + 3/8 (T g₁ - T s₀)`, and `G` is ample over `g`. So `K + Δ` is ample over `g`. -/
theorem isRAmpleOver_flopPairB_KΔ :
    IsRAmpleOver (X := flopSpace k) (flopPairB k).KΔ (flopContraction' k) := by
  classical
  have h4 : IsPrincipal (flopTorus k (fun x => (flopGenVec 4 x : ℤ)) -
      flopTorus k (fun x => (flopGenVec 0 x : ℤ))) := ⟨_, isDivOn_flopRatio 4 0⟩
  have h1 : IsPrincipal (flopTorus k (fun x => (flopGenVec 1 x : ℤ)) -
      flopTorus k (fun x => (flopGenVec 0 x : ℤ))) := ⟨_, isDivOn_flopRatio 1 0⟩
  have hm : (9 / 2 : ℝ) • (flopTorus k (fun x => (flopGenVec 4 x : ℤ)) -
      flopTorus k (fun x => (flopGenVec 0 x : ℤ))).toReal +
      (3 / 8 : ℝ) • (flopTorus k (fun x => (flopGenVec 1 x : ℤ)) -
        flopTorus k (fun x => (flopGenVec 0 x : ℤ))).toReal ∈
        Submodule.span ℝ (Divisor.toReal '' {E : Divisor ℤ (flopSpace k) | IsPrincipal E}) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h4, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h1, rfl⟩))
  refine ⟨1, fun _ => 3 / 2, fun _ => flopAmple k, one_pos, fun _ => by norm_num,
    fun _ => isRelAmple_flopAmple', ?_⟩
  rw [RLinEquiv, Fin.sum_univ_one]
  convert hm using 1
  ext P
  simp only [Pair.KΔ, flopPairB, flopSpaceCanonical_K, flopAmple, Divisor.toReal,
    Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply,
    flopTorus_apply, Fin.sum_univ_five, Finsupp.single_apply, smul_eq_mul, Fin.isValue]
  split_ifs <;> norm_num [flopGenVec]

end Pair

/-! ## The other contraction -/

section Other

/-- The other contraction `g = f ≫ τ` has `g_* 𝒪_X = 𝒪_Z`, since `f` does and `τ` is an isomorphism. -/
theorem isIso_flopContraction'_app (U : (FlopZ k).Opens) :
    IsIso ((flopContraction' k).app U) := by
  rw [flopContraction', Scheme.Hom.comp_app]
  exact IsIso.comp_isIso' inferInstance (isIso_flopContraction_app k (flopBaseSwap k ⁻¹ᵁ U))

/-- Let `f` be an isomorphism over `W`. Then `g = f ≫ τ` is an isomorphism over `τ⁻¹ W`. -/
theorem isIso_flopContraction'_restrict {W : (FlopZ k).Opens}
    (h : IsIso (flopContraction k ∣_ W)) :
    IsIso (flopContraction' k ∣_ flopBaseSwap k ⁻¹ᵁ W) := by
  have hW : flopBaseSwap k ⁻¹ᵁ (flopBaseSwap k ⁻¹ᵁ W) = W :=
    congrArg (fun e : FlopZ k ⟶ FlopZ k => e ⁻¹ᵁ W) (flopBaseSwap_comp_flopBaseSwap k)
  have : IsIso (flopContraction k ∣_ flopBaseSwap k ⁻¹ᵁ (flopBaseSwap k ⁻¹ᵁ W)) := by
    rw [hW]
    exact h
  rw [flopContraction', morphismRestrict_comp]
  exact IsIso.comp_isIso' this inferInstance

/-- The other contraction `g = f ≫ τ` is birational. -/
theorem isBirationalHom_flopContraction' : IsBirationalHom (flopContraction' k) := by
  obtain ⟨U, ⟨z, hz⟩, hU⟩ := isBirationalHom_flopContraction (k := k)
  refine ⟨flopBaseSwap k ⁻¹ᵁ U, ⟨flopBaseSwap k z, ?_⟩, isIso_flopContraction'_restrict hU⟩
  change flopBaseSwap k (flopBaseSwap k z) ∈ U
  rw [flopBaseSwap_flopBaseSwap_apply]
  exact hz

/-- Let `f x` be in `W`. Then `g x` is in `τ⁻¹ W`, since `τ` is an involution. -/
theorem flopContraction'_mem_preimage {W : (FlopZ k).Opens} {x : FlopX k}
    (hx : flopContraction k x ∈ W) : flopContraction' k x ∈ flopBaseSwap k ⁻¹ᵁ W := by
  change flopBaseSwap k ((flopContraction k ≫ flopBaseSwap k) x) ∈ W
  rw [Scheme.Hom.comp_apply, flopBaseSwap_flopBaseSwap_apply]
  exact hx

/-- The other contraction `g = f ≫ τ` is small, since `f` is small and `τ` is an isomorphism. -/
theorem isSmallHom_flopContraction' :
    IsSmallHom (Y := flopSpace k) (Z := flopBase k) (flopContraction' k) := by
  refine ⟨isBirationalHom_flopContraction', fun P => ?_⟩
  obtain ⟨W, hW, hWiso⟩ := (isSmallHom_flopContraction (k := k)).2 P
  exact ⟨flopBaseSwap k ⁻¹ᵁ W, flopContraction'_mem_preimage hW,
    isIso_flopContraction'_restrict hWiso⟩

end Other

/-! ## The step -/

section Step

/-- Let `a = Q ↔ a' = P` and `b = Q ↔ b' = P`. Then the coefficient of `Q` in `r a + r b` is the coefficient of `P` in `r a' + r b'`. -/
theorem single_add_single_apply_eq {a b a' b' P Q : PrimeDivisor (flopSpace k)}
    (ha : a = Q ↔ a' = P) (hb : b = Q ↔ b' = P) (r : ℝ) :
    (Finsupp.single a r + Finsupp.single b r) Q =
      (Finsupp.single a' r + Finsupp.single b' r) P := by
  classical
  rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply,
    Finsupp.single_apply, Finsupp.single_apply, if_congr ha rfl rfl, if_congr hb rfl rfl]

variable [CharZero k]

/-- The boundary `¾ D₁ + ¾ D₃` of the target is the strict transform of the boundary `¾ D₂ + ¾ D₄` of the source: `f⁻¹ τ f` sends `D₁` to `D₂` and `D₃` to `D₄`. -/
theorem isStrictTransform_flop :
    IsStrictTransform (flopPairModelA k) (flopPairModelB k) (Z := flopBase k)
      (flopContraction k) (flopContraction' k) := by
  intro Q
  obtain ⟨P, hP⟩ := exists_flopContraction_eq_swap Q
  have h := mem_flopOpen_iff_of_eq_swap hP
  have h1 := flopTorusPrime_eq_iff_of_mem_iff h (x := 2) (y := 1) (a := 2) (b := 1)
    (by decide) (by decide) (by decide)
  have h3 := flopTorusPrime_eq_iff_of_mem_iff h (x := 4) (y := 3) (a := 0) (b := 0)
    (by decide) (by decide) (by decide)
  exact ⟨P, hP.trans (Scheme.Hom.comp_apply (flopContraction k) (flopBaseSwap k) Q.1).symm,
    single_add_single_apply_eq h1 h3 (3 / 4)⟩

variable (k) in
/-- Let `k` have characteristic zero. The flop is a step of a program from `(X, ¾ D₂ + ¾ D₄)` to `(X, ¾ D₁ + ¾ D₃)`, over the cone `Z`, with `f` the contraction of `C` and `g = f ≫ τ`. -/
def flopStepData : MMPStepData (flopPairModelA k) (flopPairModelB k) where
  Z := flopBase k
  f := flopContraction k
  g := flopContraction' k
  over_f := flopContraction_comp_FlopZStr k
  over_g := flopContraction'_comp_FlopZStr k
  contraction_f := ⟨isProjectiveHom_flopContraction, isIso_flopContraction_app k⟩
  birational_f := isBirationalHom_flopContraction
  extremal := isExtremalContraction_flopContraction _
  negative := isRAmpleOver_neg_flopPairA_KΔ
  contraction_g := ⟨isProjectiveHom_flopContraction', isIso_flopContraction'_app⟩
  small_g := isSmallHom_flopContraction'
  positive := isRAmpleOver_flopPairB_KΔ
  strict := isStrictTransform_flop

/-- F4 for S20: let `k` have characteristic zero. The flop `(X, ¾ D₂ + ¾ D₄) ⇢ (X, ¾ D₁ + ¾ D₃)` is a flip: its contraction `f` is small. So the predicate `IsFlip` has an instance. -/
theorem isFlip_flopPairModelA : IsFlip (flopPairModelA k) (flopPairModelB k) :=
  ⟨flopStepData k, isSmallHom_flopContraction⟩

end Step

end MinimalModel
