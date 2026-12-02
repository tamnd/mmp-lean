/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.Basic
import MinimalModel.Fidelity.FoundationsF2
import MinimalModel.Fidelity.KleimanVariants
import MinimalModel.Fidelity.ProjectiveSpaceTermination
import MinimalModel.Fidelity.BlowDownStep
import MinimalModel.Fidelity.FlopSpaceDivisors
import MinimalModel.Fidelity.FlopPairKlt
import MinimalModel.Statements.LowDim

/-!
# Fidelity: the checks F2, F3 and F4 of S08, S13 and S15

Checks F2, F3 and F4 of spec 06.3 for the statements S08 (`BasepointFree`), S13 (`LcSurfaceMMP`) and S15 (`ThreefoldFlips`) of milestone S1. The models are the projective plane `(ℙ², 0)` over a field `k` of characteristic zero, with the canonical divisor `K = -3 L` and the line `L` given by `X₀ = 0`, and the flop `(X, ¾ D₂ + ¾ D₄)` of `MinimalModel/Fidelity/FlopStep.lean`.

* F2 for S08: on `ℙ²`, the divisor `D = L` is Cartier and nef, and with `a = 1` the divisor `a D - K = 4 L` is nef and big (`projectivePlanePairModel_basepointFree`). The conclusion holds with `b₀ = 0`: for `b ≥ 0` and a point `x` in the chart `i`, the function `(Xᵢ / X₀)ᵇ` gives the effective divisor `b Lᵢ`, which does not pass through `x` (`isFree_smul_planeLine`).
* F3 for S08: a free divisor of `ℙ²` has a degree at least zero (`planeDegree_nonneg_of_isFree`). The variant of S08 without the hypothesis that `D` is nef is false: `D = -L` and `a = 1` give `a D - K = 2 L`, which is nef and big, and no positive multiple of `-L` is free (`not_basepointFreeNoNef`).
* F2 for S13: no step of a program starts at `(ℙ², 0)` (`not_isMMPStep_projectivePlanePairModel`). The proof of `not_isMMPStep_projectiveSpacePairModel` uses two facts about `ℙⁿ⁺¹` only: the Hartogs property and the constancy of the functions with no pole near a curve. The proof is written here for any model with these two facts (`not_isMMPStep_of_forall`), and `ℙ²` is `ℙⁿ⁺¹` with `n = 1`. So each program from `(ℙ², 0)` has length zero, and `(ℙ², 0)` is a Mori fibre space (`projectivePlanePairModel_everyProgramEnds`, `projectivePlanePairModel_lcSurfaceMMP`).
* F3 for S13: the variant of S13 without the Mori fibre spaces in the conclusion is false on `(ℙ², 0)`, which is not minimal and has no step (`not_lcSurfaceMMPNoMFS`).
* F4 for S13: a model of dimension 2 has a step, the blow-down `(F₁, ½ E) ⟶ (ℙ², 0)` (`exists_isMMPStep_dim_two`). So the condition that no infinite program exists is not empty in dimension 2.
* F2 for S15: the flop `(X, ¾ D₂ + ¾ D₄)` has dimension 3, each divisor of `X` is Cartier, so `X` is `ℚ`-factorial, and the flop meets the hypotheses and the conclusion of S15 (`flopPairModelA_threefoldFlips`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## S08: free multiples of a line on the projective plane -/

section Basepoint

/-- The `ℝ`-divisor of `a L` is `a L`, for the line `L` given by `X₀ = 0`. -/
theorem toReal_single_planeLine (a : ℤ) :
    Divisor.toReal (Finsupp.single (planeLine k 0) a) = Finsupp.single (planeLine k 0) (a : ℝ) :=
  Finsupp.mapRange_single

/-- For the pair `(ℙ², 0)`, `a L - K = (a + 3) L`. -/
theorem single_planeLine_sub_KΔ (a : ℤ) :
    Divisor.toReal (Finsupp.single (planeLine k 0) a) - (projectivePlanePair k).KΔ =
      Divisor.toReal (Finsupp.single (planeLine k 0) (a + 3)) := by
  rw [projectivePlanePair_KΔ, toReal_single_planeLine, toReal_single_planeLine,
    toReal_single_planeLine, ← Finsupp.single_sub]
  congr 1
  push_cast
  ring

/-- The divisor `a L` of `ℙ²` is ample when `a > 0`: it is `a` times the ample divisor `L`. -/
theorem isAmple_single_planeLine {a : ℤ} (ha : 0 < a) :
    IsAmple (Divisor.toReal (Finsupp.single (planeLine k 0) a)) := by
  refine ⟨1, fun _ => (a : ℝ), fun _ => Finsupp.single (planeLine k 0) 1, one_pos,
    fun _ => Int.cast_pos.mpr ha, fun _ => isRelAmple_planeLine, ?_⟩
  rw [RLinEquiv, Fin.sum_univ_one, toReal_single_planeLine, toReal_single_planeLine,
    Finsupp.smul_single, smul_eq_mul, Int.cast_one, mul_one, sub_self]
  exact Submodule.zero_mem _

/-- The divisor `a L` of `ℙ²` is big when `a > 0`, because it is ample. -/
theorem isBig_single_planeLine {a : ℤ} (ha : 0 < a) :
    IsBig (Divisor.toReal (Finsupp.single (planeLine k 0) a)) := by
  refine ⟨_, 0, isAmple_single_planeLine ha, le_refl 0, ?_⟩
  rw [RLinEquiv, add_zero, sub_self]
  exact Submodule.zero_mem _

/-- F4 for S08: on `ℙ²`, the divisor `0` is not big. -/
theorem not_isBig_zero_projectivePlane : ¬ IsBig (0 : Divisor ℝ (projectivePlane k)) :=
  not_isBigRel_zero_projectivePlane

/-- The divisor `b L` of `ℙ²` is free for each `b ≥ 0`. Let `x` be a point in the chart `i`. The function `(Xᵢ / X₀)ᵇ` has the divisor `b Lᵢ - b L`, so `b Lᵢ` is an effective divisor linearly equivalent to `b L`, and the line `Lᵢ` given by `Xᵢ = 0` does not pass through `x`. -/
theorem isFree_smul_planeLine (b : ℤ) (hb : 0 ≤ b) :
    IsFree (b • Finsupp.single (planeLine k 0) (1 : ℤ)) := by
  refine ⟨isCartier_projectivePlane _, fun x => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_isDivOn_planeLine_sub (k := k) (firstChart x)
  refine ⟨φ ^ b, b • Finsupp.single (planeLine k (firstChart x)) 1, ?_, ?_, Set.mem_univ x,
    fun P hP => ?_⟩
  · rw [← smul_sub]
    exact hφ.zpow b
  · rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    exact Finsupp.single_nonneg.mpr hb
  · rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_of_ne']
    rintro rfl
    exact (planeLine_specializes_iff _ x).mp hP (mem_range_firstChart x)

/-- A free divisor of `ℙ²` has a degree at least zero: a section of it gives an effective divisor `E` with `E - D` principal. -/
theorem planeDegree_nonneg_of_isFree {D : Divisor ℤ (projectivePlane k)} (h : IsFree D) :
    0 ≤ planeDegree k D := by
  obtain ⟨φ, E, hdiv, hE, -⟩ := h.2 (planeLine k 0).1
  have h0 := planeDegree_eq_zero_of_isDivOn hdiv
  rw [map_sub, sub_eq_zero] at h0
  rw [← h0]
  exact planeDegree_nonneg fun P => hE P

/-- F4 for S08: on `ℙ²`, the divisor `-L` is not free, because its degree is `-1`. -/
theorem not_isFree_single_planeLine_neg :
    ¬ IsFree (Finsupp.single (planeLine k 0) (-1 : ℤ)) := by
  intro h
  have h1 := planeDegree_nonneg_of_isFree h
  rw [planeDegree_single, primeDegree_planeLine_zero] at h1
  norm_num at h1

variable [CharZero k]

/-- Let `k` have characteristic zero. The divisor `a L` of `ℙ²` is nef when `a ≥ 0`. -/
theorem isNef_single_planeLine {a : ℤ} (ha : 0 ≤ a) :
    IsNef (planeIntersectionData k) (Divisor.toReal (Finsupp.single (planeLine k 0) a)) :=
  fun C => by
    rw [planeIntersectionData_dot, planeDegreeReal_toReal, planeDegree_single,
      primeDegree_planeLine_zero, Nat.cast_one, mul_one]
    exact mul_nonneg (Int.cast_nonneg ha) (Int.cast_nonneg (planeCurveDegree_nonneg C))

/-- F2 for S08: on `(ℙ², 0)`, the line `D = L` and `a = 1` meet the hypotheses of `BasepointFree`: the pair is klt, `D` is Cartier and nef, and `a D - K = 4 L` is nef and big. The conclusion holds with `b₀ = 0`, since `b L` is free for each `b ≥ 0`. -/
theorem projectivePlanePairModel_basepointFree :
    IsKlt (projectivePlanePairModel k).P ∧
      IsCartier (Finsupp.single (planeLine k 0) (1 : ℤ) : Divisor ℤ (projectivePlanePairModel k).X) ∧
      IsNef (projectivePlanePairModel k).I
        (Divisor.toReal (Finsupp.single (planeLine k 0) (1 : ℤ))) ∧
      IsNef (projectivePlanePairModel k).I
        ((1 : ℝ) • Divisor.toReal (X := (projectivePlanePairModel k).X)
          (Finsupp.single (planeLine k 0) (1 : ℤ)) - (projectivePlanePairModel k).P.KΔ) ∧
      IsBig ((1 : ℝ) • Divisor.toReal (X := (projectivePlanePairModel k).X)
        (Finsupp.single (planeLine k 0) (1 : ℤ)) - (projectivePlanePairModel k).P.KΔ) ∧
      ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b →
        IsFree ((b : ℤ) • (Finsupp.single (planeLine k 0) (1 : ℤ) :
          Divisor ℤ (projectivePlanePairModel k).X)) := by
  have hD : (1 : ℝ) • Divisor.toReal (Finsupp.single (planeLine k 0) (1 : ℤ)) -
      (projectivePlanePair k).KΔ = Divisor.toReal (Finsupp.single (planeLine k 0) (4 : ℤ)) := by
    rw [one_smul, single_planeLine_sub_KΔ]
    norm_num
  have hnef : IsNef (planeIntersectionData k) ((1 : ℝ) •
      Divisor.toReal (Finsupp.single (planeLine k 0) (1 : ℤ)) - (projectivePlanePair k).KΔ) := by
    rw [hD]
    exact isNef_single_planeLine (by norm_num)
  have hbig : IsBig ((1 : ℝ) • Divisor.toReal (Finsupp.single (planeLine k 0) (1 : ℤ)) -
      (projectivePlanePair k).KΔ) := by
    rw [hD]
    exact isBig_single_planeLine (by norm_num)
  exact ⟨projectivePlanePair_isKlt, isCartier_projectivePlane _,
    isNef_single_planeLine zero_le_one, hnef, hbig,
    0, fun b _ => isFree_smul_planeLine (b : ℤ) (Int.natCast_nonneg b)⟩

variable (k) in
/-- S08 without the hypothesis that `D` is nef. -/
def BasepointFreeNoNef [IsAlgClosed k] : Prop :=
  ∀ A : PairModel k, IsKlt A.P → ∀ D : Divisor ℤ A.X, IsCartier D →
    ∀ a : ℝ, 0 < a → IsNef A.I (a • D.toReal - A.P.KΔ) → IsBig (a • D.toReal - A.P.KΔ) →
      ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → IsFree ((b : ℤ) • D)

/-- F3 for S08: the variant without the hypothesis that `D` is nef is false. On `(ℙ², 0)` with `D = -L` and `a = 1`, the divisor `a D - K = 2 L` is nef and big, but the multiple `b D` has the degree `-b`, so it is not free for `b > 0`. -/
theorem not_basepointFreeNoNef [IsAlgClosed k] : ¬ BasepointFreeNoNef k := by
  intro h
  have hD : (1 : ℝ) • Divisor.toReal (Finsupp.single (planeLine k 0) (-1 : ℤ)) -
      (projectivePlanePair k).KΔ = Divisor.toReal (Finsupp.single (planeLine k 0) (2 : ℤ)) := by
    rw [one_smul, single_planeLine_sub_KΔ]
    norm_num
  have hnef : IsNef (planeIntersectionData k) ((1 : ℝ) •
      Divisor.toReal (Finsupp.single (planeLine k 0) (-1 : ℤ)) - (projectivePlanePair k).KΔ) := by
    rw [hD]
    exact isNef_single_planeLine (by norm_num)
  have hbig : IsBig ((1 : ℝ) • Divisor.toReal (Finsupp.single (planeLine k 0) (-1 : ℤ)) -
      (projectivePlanePair k).KΔ) := by
    rw [hD]
    exact isBig_single_planeLine (by norm_num)
  obtain ⟨b₀, hb⟩ := h (projectivePlanePairModel k) projectivePlanePair_isKlt
    (Finsupp.single (planeLine k 0) (-1 : ℤ)) (isCartier_projectivePlane _) 1 one_pos hnef hbig
  have h1 : 0 ≤ planeDegree k (((b₀ + 1 : ℕ) : ℤ) • Finsupp.single (planeLine k 0) (-1 : ℤ)) :=
    planeDegree_nonneg_of_isFree (hb (b₀ + 1) (Nat.le_succ b₀))
  rw [map_smul, planeDegree_single, primeDegree_planeLine_zero, smul_eq_mul] at h1
  have h2 : (0 : ℤ) ≤ b₀ := Int.natCast_nonneg b₀
  push_cast at h1
  linarith

end Basepoint

/-! ## S13: every program from the projective plane ends -/

section Surface

/-- Let `k` be algebraically closed. Let `A` be a model with the Hartogs property at each point, such that for each curve `C` and each open set `W` that contains `C`, the functions with no pole on `W` are constants as soon as they are constants modulo the functions that vanish at `C`. Then no step of a program starts at `A`. This is the proof of `MinimalModel.not_isMMPStep_projectiveSpacePairModel`, which uses these two facts about `ℙⁿ⁺¹` only. -/
theorem not_isMMPStep_of_forall [IsAlgClosed k] {A : PairModel k}
    (hHart : ∀ x : A.X.toScheme, IsHartogsAt x)
    (hC : ∀ (C : Curve A.X) (W : Set A.X.toScheme), IsOpen W → C.1 ∈ W →
      (∀ φ : FF A.X, φ ≠ 0 → (∀ P : PrimeDivisor A.X, P.1 ∈ W → 0 ≤ ordAt φ P) →
        ∃ c : k, φ - algebraMap k (FF A.X) c ∈ vanishAt C.1) →
      ∀ φ : FF A.X, φ ≠ 0 → (∀ P : PrimeDivisor A.X, P.1 ∈ W → 0 ≤ ordAt φ P) →
        ∃ c : k, φ = algebraMap k (FF A.X) c)
    (B : PairModel k) : ¬ IsMMPStep A B := by
  rintro ⟨s⟩
  obtain ⟨C₀, hC₀, -⟩ := s.extremal
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, -⟩ := s.Z.toScheme.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (s.f.base C₀.1)) isOpen_univ
  have hVi : IsIso (s.f.app V) := s.contraction_f.2 V
  have : Nonempty (s.f ⁻¹ᵁ V) := ⟨⟨C₀.1, hzV⟩⟩
  have : Nonempty V := ⟨⟨_, hzV⟩⟩
  -- each function with no pole on `f⁻¹ V` is a constant modulo the functions that vanish at `C`
  have hH : ∀ φ : FF A.X, φ ≠ 0 →
      (∀ P : PrimeDivisor A.X, P.1 ∈ s.f ⁻¹ᵁ V → 0 ≤ ordAt φ P) →
      ∃ c : k, φ - algebraMap k _ c ∈ vanishAt C₀.1 := fun φ hφ h =>
    exists_sub_mem_vanishAt_of_isIso_app s.over_f hVi hC₀ hzV fun w hw =>
      hHart w φ hφ fun Q hQ => h Q (hQ.mem_open (s.f ⁻¹ᵁ V).isOpen hw)
  -- so each section on `f⁻¹ V` is a constant
  have hconst : ∀ t : Γ(A.X.toScheme, s.f ⁻¹ᵁ V), ∃ c : k,
      A.X.toScheme.germToFunctionField (s.f ⁻¹ᵁ V) t = algebraMap k _ c := by
    intro t
    by_cases ht : A.X.toScheme.germToFunctionField (s.f ⁻¹ᵁ V) t = 0
    · exact ⟨0, by rw [ht, map_zero]⟩
    · exact hC C₀ _ (s.f ⁻¹ᵁ V).isOpen hzV hH _ ht fun P hP =>
        (mem_stalkSubring_iff P ht).mp
          ⟨_, Scheme.algebraMap_germ_eq_germToFunctionField _ hP t⟩
  -- so the sections on `V` are the constants
  let ψ : k →+* Γ(s.Z.toScheme, V) :=
    (s.Z.toScheme.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom.comp s.Z.toΓ
  have hψ : ∀ c, A.X.toScheme.germToFunctionField (s.f ⁻¹ᵁ V)
      (s.f.app V (ψ c)) = algebraMap k _ c := by
    intro c
    change A.X.toScheme.germToFunctionField (s.f ⁻¹ᵁ V)
      ((s.Z.toScheme.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ s.f.app V) (s.Z.toΓ c)) = _
    rw [Scheme.Hom.naturality, ConcreteCategory.comp_apply, TopCat.Presheaf.germ_res_apply]
    change A.X.toScheme.presheaf.germ ⊤ _ _ (s.f.appTop (s.Z.toΓ c)) = _
    rw [appTop_toΓ s.over_f]
    rfl
  have hsurj : Function.Surjective ψ := by
    intro t'
    obtain ⟨c, hc⟩ := hconst (s.f.app V t')
    refine ⟨c, (ConcreteCategory.bijective_of_isIso (s.f.app V)).1 ?_⟩
    exact Scheme.germToFunctionField_injective _ _ ((hψ c).trans hc.symm)
  have hfield : IsField Γ(s.Z.toScheme, V) :=
    MulEquiv.isField (Field.toIsField k) (RingEquiv.ofBijective ψ ⟨ψ.injective, hsurj⟩).symm
  -- so `V` is the point `z`
  have hVz : ∀ w ∈ V, w = s.f.base C₀.1 := fun _ hw => hV.subsingleton_of_isField hfield hw hzV
  -- the contraction is an isomorphism over an open set that contains `z`
  obtain ⟨U, hU, hUi⟩ := s.birational_f
  obtain ⟨w, hwU, hwV⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen hU ⟨_, hzV⟩
  have hzU : s.f.base C₀.1 ∈ U := hVz w hwV ▸ hwU
  -- a point of the closure of `C`
  have hmin : ¬ IsMin C₀.1 := by
    rw [← height_eq_zero, C₀.2]
    exact one_ne_zero
  obtain ⟨p, hp⟩ := not_isMin_iff.mp hmin
  have hpz : s.f.base p = s.f.base C₀.1 := by
    have h1 : s.f.base C₀.1 ⤳ s.f.base p := hp.le.map s.f.continuous
    rw [specializes_iff_mem_closure, hC₀.closure_eq] at h1
    exact h1
  have hpU : s.f.base p ∈ U := hpz ▸ hzU
  have h2 := (s.f ∣_ U).isOpenEmbedding.injective (a₁ := ⟨p, hpU⟩) (a₂ := ⟨C₀.1, hzU⟩)
    (Subtype.ext ((morphismRestrict_base_coe s.f U ⟨p, hpU⟩).trans
      (hpz.trans (morphismRestrict_base_coe s.f U ⟨C₀.1, hzU⟩).symm)))
  exact hp.ne (congrArg Subtype.val h2)

variable [IsAlgClosed k] [CharZero k]

/-- Let `k` be algebraically closed of characteristic zero. No step of a program starts at `(ℙ², 0)`. The plane `ℙ²` is the projective space `ℙⁿ⁺¹` with `n = 1`, so it has the Hartogs property, and a function with no pole near a curve that is a constant modulo the functions that vanish at the curve is a constant. -/
theorem not_isMMPStep_projectivePlanePairModel (B : PairModel k) :
    ¬ IsMMPStep (projectivePlanePairModel k) B :=
  not_isMMPStep_of_forall (A := projectivePlanePairModel k) (fun x => isHartogsAt_projectivePlane x)
    (fun C _ hW hCW H _ hφ h => exists_eq_algebraMap_of_sub_mem_vanishAt (n := 1) C hW hCW H hφ h) B

/-- Let `k` be algebraically closed of characteristic zero. Each program from `(ℙ², 0)` ends: there is no step, so there is no infinite program, and a finite program has length zero and ends at `(ℙ², 0)`, which is a Mori fibre space. -/
theorem projectivePlanePairModel_everyProgramEnds :
    EveryProgramEnds (projectivePlanePairModel k) := by
  refine ⟨?_, fun p n hn => ?_⟩
  · rintro ⟨model, h0, hs⟩
    have h := hs 0
    rw [h0] at h
    exact not_isMMPStep_projectivePlanePairModel _ h
  · rcases n with _ | m
    · rw [p.start]
      exact Or.inr (Or.inl projectivePlanePairModel_isMoriFibreSpace)
    · have h := p.step 0 (by rw [hn]; exact_mod_cast Nat.succ_pos m)
      rw [p.start] at h
      exact absurd h (not_isMMPStep_projectivePlanePairModel _)

/-- F2 for S13: the pair `(ℙ², 0)` is an lc pair of dimension 2, and each program from it ends. -/
theorem projectivePlanePairModel_lcSurfaceMMP :
    (projectivePlanePairModel k).X.dim = 2 ∧ IsLc (projectivePlanePairModel k).P ∧
      EveryProgramEnds (projectivePlanePairModel k) :=
  ⟨projectivePlane_dim k, projectivePlanePair_isLc, projectivePlanePairModel_everyProgramEnds⟩

variable (k) in
/-- S13 without the Mori fibre spaces in the conclusion: each finite program ends at a minimal model or extends by a step. -/
def LcSurfaceMMPNoMFS : Prop :=
  ∀ A : PairModel k, A.X.dim = 2 → IsLc A.P → ¬ HasInfiniteProgram A ∧
    ∀ (p : Program A) (n : ℕ), p.len = n → IsMinimal (p.model n) ∨ ∃ B, IsMMPStep (p.model n) B

/-- F3 for S13: the variant without the Mori fibre spaces is false. The program of length zero from `(ℙ², 0)` ends at `(ℙ², 0)`, which is not minimal, since `K · L = -3`, and has no step. -/
theorem not_lcSurfaceMMPNoMFS : ¬ LcSurfaceMMPNoMFS k := by
  intro h
  rcases (h (projectivePlanePairModel k) (projectivePlane_dim k) projectivePlanePair_isLc).2
      (Program.trivial (projectivePlanePairModel k)) 0 (by simp [Program.trivial]) with
    h1 | ⟨B, hB⟩
  · exact projectivePlanePairModel_not_isMinimal h1
  · exact not_isMMPStep_projectivePlanePairModel B hB

end Surface

/-- F4 for S13: let `k` have characteristic zero. A model of dimension 2 has a step of a program, the blow-down `(F₁, ½ E) ⟶ (ℙ², 0)`. So the condition of S13 that no infinite program exists is not empty in dimension 2. -/
theorem exists_isMMPStep_dim_two [CharZero k] :
    ∃ A B : PairModel k, A.X.dim = 2 ∧ IsMMPStep A B :=
  ⟨blowUpHalfPairModel k, projectivePlanePairModel k, blowUpPlane_dim k,
    isMMPStep_blowUpHalfPairModel⟩

/-! ## S15: the flop is a 3-fold flip -/

section Flip

variable [CharZero k]

/-- F2 for S15: let `k` have characteristic zero. The flop `(X, ¾ D₂ + ¾ D₄)` has dimension 3, and `X` is `ℚ`-factorial, since each divisor of `X` is Cartier. The contraction `f` to the cone `Z` meets the hypotheses of `ThreefoldFlips`, and the flop `(X, ¾ D₁ + ¾ D₃)` with `g = f ≫ τ` meets its conclusion. -/
theorem flopPairModelA_threefoldFlips :
    (flopPairModelA k).X.dim = 3 ∧ IsQFactorial (flopPairModelA k).X ∧
      IsKlt (flopPairModelA k).P ∧
      (flopStepData k).f ≫ (flopStepData k).Z.str = (flopPairModelA k).X.str ∧
      IsProjective (flopStepData k).Z ∧ IsContraction (flopStepData k).f ∧
      IsSmallHom (flopStepData k).f ∧
      IsExtremalContraction (flopPairModelA k).I (flopStepData k).f ∧
      IsRAmpleOver (-(flopPairModelA k).P.KΔ) (flopStepData k).f ∧
      ∃ (B : PairModel k) (g : B.X.toScheme ⟶ (flopStepData k).Z.toScheme),
        g ≫ (flopStepData k).Z.str = B.X.str ∧ IsContraction g ∧ IsSmallHom g ∧
          IsRAmpleOver B.P.KΔ g ∧ IsStrictTransform (flopPairModelA k) B (flopStepData k).f g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := flopPairModelA_kltFlips_hyp (k := k)
  exact ⟨flopSpace_dim k, fun D => ⟨1, one_pos, isCartier_flopSpace _⟩, h1, h2, h3, h4, h5, h6, h7,
    (flopPairModelA_kltFlips_concl (k := k)).2⟩

end Flip

end MinimalModel
