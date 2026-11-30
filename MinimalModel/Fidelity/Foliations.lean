/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.PointStatements
import MinimalModel.Statements.OtherSettings

/-!
# Fidelity: the foliations of S60

Checks F2 and F3 of spec 06.3 for the statement S60 and its vocabulary in `Foliations.lean`.

* F2 for the canonical divisor: the foliation by points (the field `k(X)`) has rank zero, and its canonical divisor is zero on each normal variety (`AlgIntFoliation.points_isDivOfForm`). This is the case `ℱ = 0` of LMX25 Definition 2.6, where `det ℱ = 𝒪_X`. The order of its form along each valuation is zero (`AlgIntFoliation.points_formOrd`).
* F2 for the hypotheses of S60: the point `Spec k` with the foliation by points and `B = 0` is a projective lc foliated triple, and `(Spec k, 0)` is klt (`pointFoliatedModel_hypotheses`).
* F2 for the form of S60: the conclusion of S60 gives a program with scaling of an ample divisor that ends with a Mori fibre space (`AlgIntFoliationMMP.exists_mfs`). This is the "we may run" part of LMX25 Theorem 1.4.
* F3 for S60: without the condition that `K_ℱ + B` is not pseudo-effective, the statement is false over each field (`not_algIntFoliationMMPPseff`). On the point, `K_ℱ + B` is pseudo-effective, and the point has no Mori fibre space and no step.
* F3 for S60: a foliated triple with a coefficient of `B` above `1` is not lc (`not_isFoliatedLc_of_one_lt`).

The checks in this file do not reach the foliation `T_X` (the field `k`), where S60 is the program for the pair `(X, B)`. The file `MinimalModel/Fidelity/ProjectiveLineFoliation.lean` has this case on the projective line `ℙ¹`: the foliation `T_X` has rank one, its canonical divisor is `-2 [∞]`, and the triple `(ℙ¹, T_X, 0)` meets all the hypotheses of S60.
-/

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace MinimalModel

section General

variable {k : Type u} [Field k] {X : NormalVariety k}

namespace AlgIntFoliation

/-- The foliation by points: the field of rational first integrals is all of `k(X)`. -/
def points (X : NormalVariety k) : AlgIntFoliation X := ⟨⊤, fun _ _ => trivial⟩

/-- The foliation by points has rank zero, because `Ω_{k(X)/k(X)} = 0`. -/
theorem points_rank : (points X).rank = 0 := by
  have : Subsingleton (KaehlerDifferential (points X).L (FF X)) :=
    KaehlerDifferential.subsingleton_of_surjective _ _ fun x => ⟨⟨x, trivial⟩, rfl⟩
  exact Module.finrank_zero_of_subsingleton

/-- The form `ι(0, ..., 0)` of degree `n`. It is not zero when `n = 0`. -/
def zeroForm (F : AlgIntFoliation X) : F.Form := exteriorPower.ιMulti (FF X) F.rank (fun _ => 0)

/-- In degree zero, the lattice of a subring `O` is `O` times the form of `ι` on the empty family, and that form is not zero. -/
theorem lattice_of_eq_zero {K M : Type*} [Field K] [AddCommGroup M] [Module K M] (n : ℕ) (hn : n = 0)
    (d : K → M) (O : Subring K) (g : K) :
    exteriorPower.ιMulti K n (fun _ => (0 : M)) ≠ 0 ∧
    (g • exteriorPower.ιMulti K n (fun _ => (0 : M)) ∈ AddSubgroup.closure {ω | ∃ h ∈ O,
      ∃ a : Fin n → K, (∀ i, a i ∈ O) ∧ ω = h • exteriorPower.ιMulti K n (fun i => d (a i))} ↔
      g ∈ O) := by
  subst hn
  set e := exteriorPower.ιMulti K 0 (fun _ => (0 : M))
  have he : e ≠ 0 := fun h => by
    have := congrArg (exteriorPower.zeroEquiv K M) h
    rw [exteriorPower.zeroEquiv_ιMulti, map_zero] at this
    exact one_ne_zero this
  have hfun : ∀ v : Fin 0 → M, exteriorPower.ιMulti K 0 v = e := fun v => by
    rw [Subsingleton.elim v (fun _ => 0)]
  refine ⟨he, ⟨fun hg => ?_, fun hg => AddSubgroup.subset_closure ⟨g, hg, fun _ => 0,
    fun i => i.elim0, by rw [hfun]⟩⟩⟩
  have key : ∀ x ∈ AddSubgroup.closure {ω | ∃ h ∈ O, ∃ a : Fin 0 → K, (∀ i, a i ∈ O) ∧
      ω = h • exteriorPower.ιMulti K 0 (fun i => d (a i))}, ∃ h ∈ O, x = h • e := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨h, hh, a, -, rfl⟩ := hx
      exact ⟨h, hh, by rw [hfun]⟩
    | zero => exact ⟨0, O.zero_mem, (zero_smul K e).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, O.add_mem ha hb, (add_smul a b e).symm⟩
    | neg x _ hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨-a, O.neg_mem ha, (neg_smul a e).symm⟩
  obtain ⟨h, hh, hgh⟩ := key _ hg
  rwa [smul_left_injective K he hgh]

/-- The form `zeroForm` of the foliation by points is not zero. -/
theorem points_zeroForm_ne_zero : (points X).zeroForm ≠ 0 :=
  (lattice_of_eq_zero _ points_rank (KaehlerDifferential.D (points X).L (FF X)) ⊥ 0).1

/-- The lattice of a subring `O` for the foliation by points is `O` times `zeroForm`. -/
theorem points_smul_mem_formLattice (O : Subring (FF X)) (g : FF X) :
    g • (points X).zeroForm ∈ (points X).formLattice O ↔ g ∈ O :=
  (lattice_of_eq_zero _ points_rank (KaehlerDifferential.D (points X).L (FF X)) O g).2

/-- F2: the canonical divisor of the foliation by points is zero. For each prime divisor `P` and each nonzero `g`, the form `g • zeroForm` is regular at `P` if and only if `g` is regular at `P`. -/
theorem points_isDivOfForm : (points X).IsDivOfForm 0 (points X).zeroForm :=
  ⟨points_zeroForm_ne_zero, fun P g hg => by
    rw [points_smul_mem_formLattice, mem_stalkSubring_iff P hg]
    simp⟩

/-- F2: the form of the foliation by points has order zero along each valuation. -/
theorem points_formOrd (v : Valuation (FF X) VZ) : (points X).FormOrd v (points X).zeroForm 0 :=
  fun g _ => by
    rw [points_smul_mem_formLattice, Valuation.mem_integer_iff]
    rfl

/-- The canonical divisor `K_ℱ = 0` of the foliation by points. -/
def pointsCanonical (X : NormalVariety k) : FoliationCanonicalDivisor (points X) :=
  ⟨0, (points X).zeroForm, points_isDivOfForm⟩

end AlgIntFoliation

/-- F3: a foliated triple with a coefficient of `B` above `1` is not lc. -/
theorem not_isFoliatedLc_of_one_lt {P : FoliatedPair X} {Q : PrimeDivisor X} (hQ : 1 < P.B Q) :
    ¬ IsFoliatedLc P :=
  fun h => absurd (h.1 Q) (not_le.mpr hQ)

/-- A model with no curves has no step of a program for foliated triples, because a step contracts a curve. -/
theorem not_isFoliatedScalingStep_of_isEmpty {A B : FoliatedModel k} (h : IsEmpty (Curve A.X))
    (C : Divisor ℝ A.X) (C' : Divisor ℝ B.X) : ¬ IsFoliatedScalingStep A B C C' :=
  fun ⟨s, _⟩ => let ⟨C₀, _⟩ := s.extremal; h.elim C₀

/-- A model of dimension zero is not a Mori fibre space. -/
theorem not_isFoliatedMoriFibreSpace_of_dim {A : FoliatedModel k} (h : A.X.dim = 0) :
    ¬ IsFoliatedMoriFibreSpace A :=
  fun ⟨_, _, _, _, hd, _⟩ => by omega

/-- An ample divisor on a projective variety: a relatively ample Cartier divisor over `k`. -/
theorem exists_isAmple (hX : IsProjective X) : ∃ H : Divisor ℝ X, IsAmple H := by
  obtain ⟨-, D, hD⟩ := hX
  refine ⟨D.toReal, 1, fun _ => 1, fun _ => D, one_pos, fun _ => one_pos, fun _ => hD, ?_⟩
  rw [RLinEquiv, Fin.sum_univ_one, one_smul, sub_self]
  exact Submodule.zero_mem _

/-- F2 for the form of S60: its conclusion for a model `A` gives a program with scaling of an ample divisor that ends with a Mori fibre space. This is the "we may run" part of LMX25 Theorem 1.4. Extend a program by one step with scaling as long as its last model is not a Mori fibre space. This never stops only if there is an infinite program. -/
theorem AlgIntFoliationMMP.exists_mfs {A : FoliatedModel k}
    (h : ∀ (model : ℕ → FoliatedModel k) (C : ∀ i, Divisor ℝ (model i).X), model 0 = A →
      IsAmple (C 0) →
      (¬ ∀ i, IsFoliatedScalingStep (model i) (model (i + 1)) (C i) (C (i + 1))) ∧
      ∀ n : ℕ, (∀ i < n, IsFoliatedScalingStep (model i) (model (i + 1)) (C i) (C (i + 1))) →
        IsFoliatedMoriFibreSpace (model n) ∨
          ∃ (B : FoliatedModel k) (C' : Divisor ℝ B.X), IsFoliatedScalingStep (model n) B (C n) C') :
    ∃ (n : ℕ) (model : ℕ → FoliatedModel k) (C : ∀ i, Divisor ℝ (model i).X), model 0 = A ∧
      IsAmple (C 0) ∧ (∀ i < n, IsFoliatedScalingStep (model i) (model (i + 1)) (C i) (C (i + 1))) ∧
      IsFoliatedMoriFibreSpace (model n) := by
  classical
  obtain ⟨H, hH⟩ := exists_isAmple A.projective
  let T := Σ M : FoliatedModel k, Divisor ℝ M.X
  let next : T → T := fun t =>
    if hs : ∃ (B : FoliatedModel k) (C' : Divisor ℝ B.X), IsFoliatedScalingStep t.1 B t.2 C' then
      ⟨hs.choose, hs.choose_spec.choose⟩ else t
  let seq : ℕ → T := fun i => next^[i] ⟨A, H⟩
  have hnext : ∀ t : T, (∃ (B : FoliatedModel k) (C' : Divisor ℝ B.X),
      IsFoliatedScalingStep t.1 B t.2 C') → IsFoliatedScalingStep t.1 (next t).1 t.2 (next t).2 := by
    intro t hs
    have e : next t = ⟨hs.choose, hs.choose_spec.choose⟩ := by simp only [next, hs, dite_true]
    rw [e]
    exact hs.choose_spec.choose_spec
  obtain ⟨hinf, hend⟩ := h (fun i => (seq i).1) (fun i => (seq i).2) rfl hH
  by_contra hno
  apply hinf
  have hall : ∀ n, ∀ i < n, IsFoliatedScalingStep (seq i).1 (seq (i + 1)).1 (seq i).2 (seq (i + 1)).2 := by
    intro n
    induction n with
    | zero => exact fun i hi => absurd hi (Nat.not_lt_zero i)
    | succ n ih =>
      intro i hi
      rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with hlt | rfl
      · exact ih i hlt
      · rcases hend i ih with hm | hs
        · exact absurd ⟨i, fun j => (seq j).1, fun j => (seq j).2, rfl, hH, ih, hm⟩ hno
        · have := hnext (seq i) hs
          simp only [seq] at this ⊢
          rw [Function.iterate_succ_apply']
          exact this
  exact fun i => hall (i + 1) i (Nat.lt_succ_self i)

end General

section Point

variable (k : Type u) [Field k]

/-- The foliated triple `(Spec k, ℱ, 0)`, with the foliation by points. -/
def pointFoliatedPair : FoliatedPair (pointVariety k) where
  F := AlgIntFoliation.points _
  K := AlgIntFoliation.pointsCanonical _
  B := 0
  nonneg := le_rfl
  rCartier := isRCartier_of_isEmpty _

/-- The model `(Spec k, ℱ, 0)` with its empty intersection data. -/
def pointFoliatedModel : FoliatedModel k where
  X := pointVariety k
  P := pointFoliatedPair k
  I := IntersectionData.ofIsEmpty
  projective := pointVariety_isProjective k

instance : IsEmpty (PrimeDivisor (pointFoliatedModel k).X) :=
  inferInstanceAs (IsEmpty (PrimeDivisor (pointVariety k)))

instance : IsEmpty (Curve (pointFoliatedModel k).X) := inferInstanceAs (IsEmpty (Curve (pointVariety k)))

/-- F2 for the hypotheses of S60: the model `(Spec k, ℱ, 0)` is lc, and the pair `(Spec k, 0)` is klt with `0 ≤ B`. -/
theorem pointFoliatedModel_hypotheses :
    IsFoliatedLc (pointFoliatedModel k).P ∧
      ∃ P₀ : Pair (pointFoliatedModel k).X, IsKlt P₀ ∧ P₀.Δ ≤ (pointFoliatedModel k).P.B :=
  ⟨⟨fun Q => isEmptyElim Q, fun v hv => absurd hv (pointVariety_not_isDivisorial k v)⟩,
    pointPair k, pointPair_isKlt k, le_rfl⟩

/-- On the point, `K_ℱ + B` is pseudo-effective: each divisor is ample. -/
theorem pointFoliatedModel_isPseudoEffective : IsPseudoEffective (pointFoliatedModel k).P.KFB :=
  ⟨0, isAmple_of_isEmpty (pointFoliatedModel k).projective 0, fun _ _ =>
    ⟨0, 0, isAmple_of_isEmpty (pointFoliatedModel k).projective 0, le_rfl, rLinEquiv_of_isEmpty _ _⟩⟩

/-- S60 without the condition that `K_ℱ + B` is not pseudo-effective. -/
def AlgIntFoliationMMPPseff [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ A : FoliatedModel k, IsFoliatedLc A.P → (∃ P₀ : Pair A.X, IsKlt P₀ ∧ P₀.Δ ≤ A.P.B) →
    ∀ (model : ℕ → FoliatedModel k) (C : ∀ i, Divisor ℝ (model i).X), model 0 = A →
      IsAmple (C 0) →
      (¬ ∀ i, IsFoliatedScalingStep (model i) (model (i + 1)) (C i) (C (i + 1))) ∧
      ∀ n : ℕ, (∀ i < n, IsFoliatedScalingStep (model i) (model (i + 1)) (C i) (C (i + 1))) →
        IsFoliatedMoriFibreSpace (model n) ∨
          ∃ (B : FoliatedModel k) (C' : Divisor ℝ B.X), IsFoliatedScalingStep (model n) B (C n) C'

/-- F3 for S60: without the condition that `K_ℱ + B` is not pseudo-effective, the statement is false. The point is lc and klt, but it has no Mori fibre space and no step, so the program of length zero cannot end. -/
theorem not_algIntFoliationMMPPseff [IsAlgClosed k] [CharZero k] : ¬ AlgIntFoliationMMPPseff k := by
  intro h
  obtain ⟨hlc, hklt⟩ := pointFoliatedModel_hypotheses k
  let A := pointFoliatedModel k
  have hC : IsAmple (0 : Divisor ℝ A.X) := isAmple_of_isEmpty A.projective 0
  have := (h A hlc hklt (fun _ => A) (fun _ => (0 : Divisor ℝ A.X)) rfl hC).2 0
    (fun i hi => absurd hi (Nat.not_lt_zero i))
  rcases this with hm | ⟨B, C', hs⟩
  · exact not_isFoliatedMoriFibreSpace_of_dim (A := A) (pointVariety_dim k) hm
  · exact not_isFoliatedScalingStep_of_isEmpty (A := A) inferInstance _ _ hs

/-- S60 is the variant above with the condition that `K_ℱ + B` is not pseudo-effective. -/
theorem algIntFoliationMMP_of_pseff [IsAlgClosed k] [CharZero k] (h : AlgIntFoliationMMPPseff k) :
    AlgIntFoliationMMP k :=
  fun A hlc hklt _ => h A hlc hklt

end Point

end MinimalModel

end
