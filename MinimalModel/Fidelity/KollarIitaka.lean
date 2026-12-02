/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.BlowDownStep
import MinimalModel.Fidelity.CanonicalRingForms
import MinimalModel.Fidelity.Cohomology
import MinimalModel.Fidelity.Milestone0
import MinimalModel.Fidelity.MldFujita
import MinimalModel.Fidelity.PointPairs
import MinimalModel.Fidelity.PositiveNegative
import MinimalModel.Statements.Abundance
import MinimalModel.Statements.Foundations
import MinimalModel.Statements.Termination

/-!
# Fidelity: the checks F2, F3 and F4 of S03, S29 and S46

Checks F2, F3 and F4 of spec 06.3 for three statements of milestone S1: Kollár's injectivity and torsion-freeness theorems S03 (`KollarTorsionFree`), the reduction of Han and Liu S29 (`HanLiuReduction`) and Iitaka's conjecture S46 (`IitakaConj`). The base field is algebraically closed of characteristic zero where the statements ask for it.

* On a variety with no prime divisor, each rational function is a section of `𝒪_X(D)` over each set (`divisorialSections_eq_top_of_isEmpty`). So multiplication by a nonzero `φ` is bijective on sections (`mulSectionsHom_bijective_of_isEmpty`), and the map of sheaves `mulSheafHom` is an isomorphism (`isIso_mulSheafHom_of_isEmpty`). An isomorphism of sheaves gives an injective map on cohomology (`cohomMap_injective_of_isIso`).
* F2 for S03: the point `Spec k` is smooth and projective, and for each choice of the data both conclusions hold there: the map of Kollár's injectivity (`pointVariety_kollarInjectivity`) and the map of the torsion-freeness for the identity `Spec k → Spec k` (`pointVariety_kollarTorsionFreeness`) are injective on each `Hⁱ`.
* F2 for S29: the reduction holds in dimension zero (`hanLiuReduction_zero`). F3 for S29: termination in the dimensions up to `d` implies S29 in dimension `d` (`hanLiuReduction_of_termination`), and the variant with "some program is finite" in its conclusion holds in each dimension, with the program of length zero (`hanLiuReductionSomeProgram`). F4 for S29: in dimension one the ACC hypothesis holds (`encMldACC_one`), so S29 in dimension one says exactly that termination for `ℚ`-factorial terminal pairs gives termination (`hanLiuReduction_one_iff`). The hypothesis on `ℚ`-factorial terminal pairs holds in dimension zero (`qFactorialTerminalTermination_zero`).
* `⌊m D⌋ = m D` for an integral divisor `D` (`roundDown_toReal`). Each canonical divisor of `ℙⁿ⁺¹` has Kodaira dimension `⊥` (`kodairaDim_projectiveSpace`), since no multiple `m K` with `m ≥ 1` has a section. The canonical divisor `0` of the point has a Kodaira dimension other than `⊥` (`kodairaDim_pointCanonical_ne_bot`), so `kodairaDim` is not `⊥` for each canonical divisor.
* F2 for S46: for the identity `ℙ² → ℙ²`, with `V = ℙ²`, the inequality `κ(F) + κ(Y) ≤ κ(X)` holds for each fibre and each choice of the canonical divisors, since `κ(Y) = ⊥` (`projectivePlane_iitakaConj`).
-/

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {n : ℕ}

/-! ## S03 on a variety with no prime divisor -/

section Kollar

variable {X : NormalVariety k}

/-- On a variety with no prime divisor, each rational function is a section of `𝒪_X(D)` over each set. -/
theorem divisorialSections_eq_top_of_isEmpty [IsEmpty (PrimeDivisor X)] (D : Divisor ℤ X)
    (S : Set X.toScheme) : divisorialSections D S = ⊤ := by
  refine eq_top_iff.mpr fun ψ _ => ?_
  by_cases h : ψ = 0
  · rw [h]
    exact zero_mem _
  · exact AddSubgroup.subset_closure ⟨h, fun P => (IsEmpty.false P).elim⟩

/-- On a variety with no prime divisor, multiplication by a nonzero `φ` is a bijection from the sections of `𝒪_X(D)` to the sections of `𝒪_X(D + E)`. -/
theorem mulSectionsHom_bijective_of_isEmpty [IsEmpty (PrimeDivisor X)] {D E : Divisor ℤ X}
    {S : Set X.toScheme} {φ : FF X} (hφ : φ ≠ 0)
    (hE : ∀ P : PrimeDivisor X, P.1 ∈ S → 0 ≤ E P + ordAt φ P) :
    Function.Bijective (mulSectionsHom (D := D) hφ hE) := by
  refine ⟨fun a b hab => ?_, fun c => ?_⟩
  · have h : φ * (a : FF X) = φ * b := congrArg Subtype.val hab
    exact Subtype.ext (mul_left_cancel₀ hφ h)
  · refine ⟨⟨φ⁻¹ * c, ?_⟩, Subtype.ext ?_⟩
    · rw [divisorialSections_eq_top_of_isEmpty]
      exact AddSubgroup.mem_top _
    · show φ * (φ⁻¹ * (c : FF X)) = c
      rw [← mul_assoc, mul_inv_cancel₀ hφ, one_mul]

/-- On a variety with no prime divisor, multiplication by a nonzero `φ` is an isomorphism of presheaves. -/
theorem isIso_mulPresheafHom_of_isEmpty [IsEmpty (PrimeDivisor X)] {D E : Divisor ℤ X}
    {V : X.toScheme.Opens} {φ : FF X} (hφ : φ ≠ 0)
    (hE : ∀ P : PrimeDivisor X, P.1 ∈ V → 0 ≤ E P + ordAt φ P) :
    IsIso (mulPresheafHom (D := D) (E := E) hφ hE) := by
  have : ∀ W, IsIso ((mulPresheafHom (D := D) (E := E) hφ hE).app W) := fun W =>
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (mulSectionsHom_bijective_of_isEmpty (D := D) (E := E)
        (S := Subtype.val '' (W.unop : Set V)) hφ
        (fun P hP => hE P (by obtain ⟨x, -, hx⟩ := hP; exact hx ▸ x.2)))
  exact NatIso.isIso_of_isIso_app _

/-- On a variety with no prime divisor, multiplication by a nonzero `φ` is an isomorphism of sheaves from `𝒪_V(D)` to `𝒪_V(D + E)`. -/
theorem isIso_mulSheafHom_of_isEmpty [IsEmpty (PrimeDivisor X)] {D E : Divisor ℤ X}
    {V : X.toScheme.Opens} {φ : FF X} (hφ : φ ≠ 0)
    (hE : ∀ P : PrimeDivisor X, P.1 ∈ V → 0 ≤ E P + ordAt φ P) :
    IsIso (mulSheafHom (D := D) (E := E) hφ hE) := by
  have := isIso_mulPresheafHom_of_isEmpty (D := D) (E := E) hφ hE
  exact Functor.map_isIso (presheafToSheaf (Opens.grothendieckTopology V) AddCommGrpCat.{u}) _

/-- An isomorphism of sheaves `𝒪_V(D) → 𝒪_V(D')` gives an injective map on `Hⁱ`: the map of the inverse is a left inverse. -/
theorem cohomMap_injective_of_isIso {D D' : Divisor ℤ X} {V : X.toScheme.Opens}
    (f : divisorialSheaf D V ⟶ divisorialSheaf D' V) [IsIso f] (i : ℕ) :
    Function.Injective (cohomMap f i) := by
  refine Function.LeftInverse.injective (g := fun z => Sheaf.H.map (inv f) i z) fun x => ?_
  show Sheaf.H.map (inv f) i (Sheaf.H.map f i x) = x
  rw [← Sheaf.H.map_comp_apply, IsIso.hom_inv_id, Sheaf.H.map_id_apply]

/-- On a variety with no prime divisor, multiplication by a nonzero `φ` gives an injective map on each `Hⁱ`. -/
theorem cohomMap_mulSheafHom_injective_of_isEmpty [IsEmpty (PrimeDivisor X)] {D E : Divisor ℤ X}
    {V : X.toScheme.Opens} {φ : FF X} (hφ : φ ≠ 0)
    (hE : ∀ P : PrimeDivisor X, P.1 ∈ V → 0 ≤ E P + ordAt φ P) (i : ℕ) :
    Function.Injective (cohomMap (mulSheafHom (D := D) (E := E) hφ hE) i) := by
  have := isIso_mulSheafHom_of_isEmpty (D := D) (E := E) hφ hE
  exact cohomMap_injective_of_isIso _ i

variable (k)

/-- The point `Spec k` is smooth over `k`: its structure morphism is the identity. -/
theorem isSmooth_pointVariety : (pointVariety k).IsSmooth := by
  change Smooth (𝟙 (Spec (CommRingCat.of k)))
  infer_instance

/-- F2 for S03, injectivity: the point is smooth and projective, and for each `K`, `L`, `n`, `φ`, `m` and `q`, the map of Kollár's injectivity theorem on `H^q` is injective. -/
theorem pointVariety_kollarInjectivity :
    (pointVariety k).IsSmooth ∧ IsProjective (pointVariety k) ∧
      ∀ (K : CanonicalDivisor (pointVariety k)) (L : Divisor ℤ (pointVariety k)) (n : ℕ)
        (φ : FF (pointVariety k)) (hφ : φ ≠ 0)
        (hs : ∀ P : PrimeDivisor (pointVariety k),
          P.1 ∈ (⊤ : (pointVariety k).toScheme.Opens) → 0 ≤ ((n : ℤ) • L) P + ordAt φ P)
        (m q : ℕ), Function.Injective (cohomMap (mulSheafHom (D := K.K + (m : ℤ) • L) hφ hs) q) :=
  ⟨isSmooth_pointVariety k, pointVariety_isProjective k, fun _ _ _ _ hφ hs _ q =>
    cohomMap_mulSheafHom_injective_of_isEmpty hφ hs q⟩

/-- F2 for S03, torsion-freeness: for the identity `Spec k → Spec k`, the hypotheses on the varieties and the morphism hold, and for each `D`, `W`, `a` and `i`, multiplication by `a` is injective on `Hⁱ`. -/
theorem pointVariety_kollarTorsionFreeness :
    𝟙 (pointVariety k).toScheme ≫ (pointVariety k).str = (pointVariety k).str ∧
      (pointVariety k).IsSmooth ∧ IsProjective (pointVariety k) ∧
      Function.Surjective
        (𝟙 (pointVariety k).toScheme : (pointVariety k).toScheme ⟶ (pointVariety k).toScheme).base ∧
      ∀ (D : Divisor ℤ (pointVariety k)) (W : (pointVariety k).toScheme.Opens)
        (hX : genericPoint (pointVariety k).toScheme ∈
          (𝟙 (pointVariety k).toScheme : (pointVariety k).toScheme ⟶ (pointVariety k).toScheme) ⁻¹ᵁ W)
        (a : Γ((pointVariety k).toScheme, W))
        (ha : ((𝟙 (pointVariety k).toScheme :
            (pointVariety k).toScheme ⟶ (pointVariety k).toScheme).app W ≫
          (pointVariety k).toScheme.presheaf.germ _ _ hX).hom a ≠ 0)
        (hreg : ∀ P : PrimeDivisor (pointVariety k), P.1 ∈
            (𝟙 (pointVariety k).toScheme : (pointVariety k).toScheme ⟶ (pointVariety k).toScheme) ⁻¹ᵁ W →
          0 ≤ (0 : Divisor ℤ (pointVariety k)) P + ordAt (((𝟙 (pointVariety k).toScheme :
            (pointVariety k).toScheme ⟶ (pointVariety k).toScheme).app W ≫
            (pointVariety k).toScheme.presheaf.germ _ _ hX).hom a) P)
        (i : ℕ), Function.Injective (cohomMap (mulSheafHom (D := D) ha hreg) i) :=
  ⟨Category.id_comp _, isSmooth_pointVariety k, pointVariety_isProjective k,
    fun x => ⟨x, Subsingleton.elim (α := (pointVariety k).toScheme) _ _⟩,
    fun _ _ _ _ ha hreg i => cohomMap_mulSheafHom_injective_of_isEmpty ha hreg i⟩

end Kollar

/-! ## S29 -/

section HanLiu

variable (k) [IsAlgClosed k] [CharZero k]

/-- In dimension zero, `ℚ`-factorial terminal pairs have no infinite sequence of flips, since a variety of dimension zero has no curves. -/
theorem qFactorialTerminalTermination_zero : QFactorialTerminalTermination k 0 :=
  fun _ hA _ _ => not_hasInfiniteFlips_of_isEmpty (isEmpty_curve_of_dim_eq_zero hA)

/-- F2 for S29: in dimension zero, the conclusion of the reduction of Han and Liu holds. -/
theorem hanLiuReduction_zero : HanLiuReduction k 0 := fun _ _ m hm => by
  obtain rfl := Nat.le_zero.mp hm
  exact termination_zero k

/-- F3 for S29: termination in each dimension up to `d` implies S29 in dimension `d`. -/
theorem hanLiuReduction_of_termination {d : ℕ} (h : ∀ m ≤ d, Termination k m) :
    HanLiuReduction k d :=
  fun _ _ => h

/-- S29 with "some program from `A` is finite" in place of "each sequence of flips from `A` is finite" in its conclusion. -/
def HanLiuReductionSomeProgram (d : ℕ) : Prop :=
  EncMldACC k d → QFactorialTerminalTermination k d → ∀ m ≤ d, TerminationSomeProgram k m

/-- F3 for S29: the variant with "some program" holds in each dimension, with the program of length zero. -/
theorem hanLiuReductionSomeProgram (d : ℕ) : HanLiuReductionSomeProgram k d :=
  fun _ _ m _ => terminationSomeProgram k m

/-- F4 for S29: in dimension one the ACC hypothesis holds, so S29 says that termination for `ℚ`-factorial terminal pairs of dimension one gives termination in dimension one. -/
theorem hanLiuReduction_one_iff :
    HanLiuReduction k 1 ↔ (QFactorialTerminalTermination k 1 → Termination k 1) := by
  constructor
  · intro h hq
    exact h (encMldACC_one k) hq 1 le_rfl
  · intro h _ hq m hm
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · exact termination_zero k
    · exact h hq

end HanLiu

/-! ## S46 on the identity of `ℙ²` -/

section Iitaka

/-- `⌊m D⌋ = m D` for an integral divisor `D`. -/
theorem roundDown_toReal {X : NormalVariety k} (m : ℕ) (D : Divisor ℤ X) :
    D.toReal.roundDown m = (m : ℤ) • D := by
  ext P
  simp only [Divisor.roundDown, Divisor.toReal, Finsupp.mapRange_apply, Finsupp.smul_apply,
    smul_eq_mul]
  have h : (m : ℝ) * ((D P : ℤ) : ℝ) = (((m : ℤ) * D P : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h, Int.floor_intCast]

/-- Each canonical divisor of `ℙⁿ⁺¹` has Kodaira dimension `⊥`: no multiple `m K` with `m ≥ 1` has a section. -/
theorem kodairaDim_projectiveSpace (K : CanonicalDivisor (projectiveSpace k (n + 1))) :
    kodairaDim K = ⊥ := by
  have h : ∀ m : ℕ, 0 < m → h0 (K.K.toReal.roundDown m) = 0 := fun m hm => by
    rw [roundDown_toReal, h0, sections_canonicalDivisor_eq_bot K hm.ne', finrank_bot]
  unfold kodairaDim iitakaDim
  exact ite_cond_eq_true _ _ (eq_true h)

variable (k) in
/-- The canonical divisor `0` of the point has a Kodaira dimension other than `⊥`: the constant `1` is a section of each multiple, and the function field of the point is `k`, of dimension one. -/
theorem kodairaDim_pointCanonical_ne_bot : kodairaDim (pointCanonical k) ≠ ⊥ := by
  have : Module.Finite k (FF (pointVariety k)) :=
    Module.Finite.of_surjective (Algebra.linearMap k (FF (pointVariety k)))
      (pointVariety_algebraMap_surjective k)
  have h : ¬ ∀ m : ℕ, 0 < m → h0 ((pointCanonical k).K.toReal.roundDown m) = 0 := fun h => by
    have h1 := h 1 one_pos
    rw [h0, Submodule.finrank_eq_zero] at h1
    exact pointVariety_sections_ne_bot k _ h1
  unfold kodairaDim iitakaDim
  rw [ite_cond_eq_false _ _ (eq_false h)]
  exact WithBot.coe_ne_bot

variable (k)

/-- F2 for S46: the identity `ℙ² → ℙ²` meets the hypotheses of S46 with `n = m = 2`, and with `V = ℙ²` the inequality `κ(F) + κ(Y) ≤ κ(X)` holds for each closed fibre `F` and each choice of the canonical divisors, since `κ(Y) = ⊥`. -/
theorem projectivePlane_iitakaConj :
    (projectivePlane k).IsSmooth ∧ IsProjective (projectivePlane k) ∧
      (projectivePlane k).dim = 2 ∧
      𝟙 (projectivePlane k).toScheme ≫ (projectivePlane k).str = (projectivePlane k).str ∧
      IsContraction (𝟙 (projectivePlane k).toScheme : _ ⟶ (projectivePlane k).toScheme) ∧
      ∃ V : (projectivePlane k).toScheme.Opens, (V : Set (projectivePlane k).toScheme).Nonempty ∧
        ∀ y ∈ V, IsClosed ({y} : Set (projectivePlane k).toScheme) →
          ∀ (F : NormalVariety k) (e : F.toScheme ≅ (𝟙 (projectivePlane k).toScheme :
              (projectivePlane k).toScheme ⟶ (projectivePlane k).toScheme).fiber y),
            e.hom ≫ (𝟙 (projectivePlane k).toScheme :
              (projectivePlane k).toScheme ⟶ (projectivePlane k).toScheme).fiberι y ≫
              (projectivePlane k).str = F.str →
            ∀ (KX KY : CanonicalDivisor (projectivePlane k)) (KF : CanonicalDivisor F),
              kodairaDim KF + kodairaDim KY ≤ kodairaDim KX :=
  ⟨isSmooth_projectivePlane k, isProjective_projectivePlane, projectivePlane_dim k,
    Category.id_comp _, isContraction_id_projectivePlane, ⊤, ⟨genericPoint _, trivial⟩,
    fun _ _ _ _ _ _ _ KY KF => by
      rw [show kodairaDim KY = ⊥ from kodairaDim_projectiveSpace (n := 1) KY, WithBot.add_bot]
      exact bot_le⟩

end Iitaka

end MinimalModel

end
