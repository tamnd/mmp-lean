/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.TrivialityAttacksMld

/-!
# Fidelity checks F2 and F3 for S49 and S50 in dimension one

Check F2 of spec 06.3 asks for an instance of the hypotheses of a statement, with its conclusion. Check F3 asks that each wrong variant of a statement is false or trivial. This file proves S49 (`MinimalModel.ACCMld`) and S50 (`MinimalModel.LSCMld`) in dimension one, so their conclusions hold on each curve. The file `TrivialityAttacksMld.lean` shows that the hypotheses can be met, with the pair `(𝔸¹, ½ [0])` (`affineLinePair_half_hypotheses`).

* On a variety of dimension one, a closed point has coheight one, so it is a prime divisor (`coheight_eq_one_of_isClosed` and `closedPointDivisor`). The mld of an lc pair at a closed point `x` is `1 - Δ(x)` (`mld_eq_of_isClosed`).
* F2 for S49: `ACCMld k 1` holds (`accMld_one`). The mlds at the closed points are the numbers `1 - c` with `c ∈ I`, and a strictly increasing sequence of them gives a strictly decreasing sequence in `I`.
* F2 for S50: `LSCMld k 1` holds (`lscMld_one`). For `t < 1` the closed points with `mld ≤ t` are finitely many points of the support of `Δ`, and their complement is open. For `t ≥ 1` no closed point has `mld > t`.
* F3 for S49: without the hypothesis that `I` satisfies the DCC, S49 is false in dimension one (`not_accMldNoDCC`), by `exists_strictMono_mld_dim_one`.

The check F3 for S50 is open.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

/-! ## Closed points of a curve -/

/-- On a variety of dimension one, a closed point has coheight one. The point is not the generic point `η`, since otherwise the variety is the closure of `η`, a single point, of dimension zero. In the specialization order, `x ≤ η` as `η ⤳ x`, so `x` is not maximal and its coheight is not zero. It is at most one by `coheight_le_one_of_dim_eq_one`. -/
theorem coheight_eq_one_of_isClosed (hX : X.dim = 1) {x : X.toScheme}
    (hx : IsClosed ({x} : Set X.toScheme)) : coheight x = 1 := by
  refine le_antisymm (coheight_le_one_of_dim_eq_one hX x) ?_
  rw [Order.one_le_iff_ne_zero, Ne, Order.coheight_eq_zero]
  intro hmax
  have hη : genericPoint X.toScheme ⤳ x := (genericPoint_spec X.toScheme).specializes trivial
  have h1 : x ⤳ genericPoint X.toScheme := hmax (hη : x ≤ _)
  have hxη : x = genericPoint X.toScheme := (h1.antisymm hη).eq
  have hsub : Subsingleton X.toScheme := ⟨fun a b => by
    have ha : a ∈ closure ({x} : Set X.toScheme) := by
      rw [hxη]
      exact ((genericPoint_spec X.toScheme).specializes trivial).mem_closure
    have hb : b ∈ closure ({x} : Set X.toScheme) := by
      rw [hxη]
      exact ((genericPoint_spec X.toScheme).specializes trivial).mem_closure
    rw [hx.closure_eq] at ha hb
    exact ha.trans hb.symm⟩
  have h0 : topologicalKrullDim X.toScheme ≤ 0 := by
    rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
    exact Order.krullDim_nonpos_of_subsingleton
  unfold NormalVariety.dim at hX
  generalize topologicalKrullDim X.toScheme = d at h0 hX
  induction d using WithBot.recBotCoe with
  | bot => simp at hX
  | coe n =>
    rw [WithBot.unbotD_coe] at hX
    have hn : n ≤ 0 := by exact_mod_cast h0
    rw [nonpos_iff_eq_zero.mp hn] at hX
    simp at hX

/-- On a variety of dimension one, a closed point as a prime divisor. -/
def closedPointDivisor (hX : X.dim = 1) {x : X.toScheme} (hx : IsClosed ({x} : Set X.toScheme)) :
    PrimeDivisor X :=
  ⟨x, coheight_eq_one_of_isClosed hX hx⟩

/-- On a variety of dimension one, the mld of an lc pair at a closed point `x` is `1 - Δ(x)`. -/
theorem mld_eq_of_isClosed (hX : X.dim = 1) {P : Pair X} (hlc : IsLc P) {x : X.toScheme}
    (hx : IsClosed ({x} : Set X.toScheme)) :
    mld P x = ((1 - P.Δ (closedPointDivisor hX hx) : ℝ) : WithBot ℝ) :=
  mld_eq_of_dim_eq_one hX P (closedPointDivisor hX hx) (hlc.1 _)

/-- On a variety of dimension one, a closed point `x` that is a specialization of a prime divisor `Q` is `Q`. Otherwise `x < Q` in the specialization order, and the coheight of `x` is at least two. -/
theorem eq_of_isClosed_of_specializes (hX : X.dim = 1) (Q : PrimeDivisor X) {x : X.toScheme}
    (hx : IsClosed ({x} : Set X.toScheme)) (h : Q.1 ⤳ x) : x = Q.1 := by
  by_contra hne
  have hlt : x < Q.1 := by
    refine lt_of_le_not_ge (h : x ≤ Q.1) fun hle => hne ?_
    have hmem : Q.1 ∈ closure ({x} : Set X.toScheme) := (hle : x ⤳ Q.1).mem_closure
    rw [hx.closure_eq] at hmem
    exact hmem.symm
  have h2 := Order.coheight_add_one_le hlt
  rw [Q.2, coheight_eq_one_of_isClosed hX hx] at h2
  exact absurd h2 (by decide)

/-! ## S49 -/

section ACC

variable [IsAlgClosed k] [CharZero k]

variable (k)

/-- F2 for S49: the ACC for mlds holds in dimension one. The hypotheses of `ACCMld k 1` are: a set `I ⊆ [0, 1]` with the DCC, and a sequence `a` such that each `a i` is the mld of an lc pair `(X, Δ)` of dimension one, with each coefficient of `Δ` in `I`, at a closed point `x`. The variety, the pair and the point may depend on `i`. The conclusion is that `a` is not strictly increasing. By `mld_eq_of_isClosed`, `a i = 1 - Δ(x)` with `Δ(x) ∈ I`. So a strictly increasing `a` gives the strictly decreasing sequence `1 - a i` in `I`, which the DCC forbids. -/
theorem accMld_one : ACCMld k 1 := by
  intro I _ hwf a ha hmono
  have hmem : ∀ i, 1 - a i ∈ I := fun i => by
    obtain ⟨X, P, x, hX, hlc, hI, hx, hmld⟩ := ha i
    rw [mld_eq_of_isClosed hX hlc hx, WithBot.coe_inj] at hmld
    rw [← hmld, sub_sub_cancel]
    exact hI _
  exact Set.isWF_iff_no_descending_seq.mp hwf (fun i => 1 - a i)
    (fun _ _ hij => sub_lt_sub_left (hmono hij) 1) hmem

end ACC

section NoDCC

variable (k)

/-- S49 without the hypothesis that `I` satisfies the DCC. -/
def ACCMldNoDCC (n : ℕ) : Prop :=
  ∀ I : Set ℝ, I ⊆ Set.Icc 0 1 →
    ∀ a : ℕ → ℝ, (∀ i, ∃ (X : NormalVariety k) (P : Pair X) (x : X.toScheme), X.dim = n ∧
      IsLc P ∧ P.Δ.CoeffsIn I ∧ IsClosed ({x} : Set X.toScheme) ∧ mld P x = (a i : WithBot ℝ)) →
    ¬ StrictMono a

/-- F3 for S49: without the hypothesis that `I` satisfies the DCC, the statement is false in dimension one. The coefficients `1 / (i + 2)` on `𝔸¹` give the strictly increasing mlds `1 - 1 / (i + 2)` (`exists_strictMono_mld_dim_one`). -/
theorem not_accMldNoDCC : ¬ ACCMldNoDCC k 1 := fun h =>
  let ⟨I, hI, a, hmono, ha⟩ := exists_strictMono_mld_dim_one (k := k)
  h I hI a ha hmono

end NoDCC

/-! ## S50 -/

section LSC

variable [IsAlgClosed k] [CharZero k]

variable (k)

/-- F2 for S50: the lower semicontinuity of mlds holds in dimension one. The hypotheses of `LSCMld k 1` are an lc pair `(X, Δ)` of dimension one and a real `t`. The conclusion is an open set `U` such that a closed point `x` is in `U` if and only if `t < mld(x)`. By `mld_eq_of_isClosed`, `mld(x) = 1 - Δ(x)`. If `t ≥ 1`, then no closed point has `mld(x) > t`, since `Δ ≥ 0`, and `U = ∅`. If `t < 1`, then the prime divisors `Q` with `1 - Δ Q ≤ t` are in the support of `Δ`, so they are finitely many, and `U` is the complement of the union of their closures. -/
theorem lscMld_one : LSCMld k 1 := by
  intro X P hX hlc t
  by_cases ht : 1 ≤ t
  · refine ⟨∅, isOpen_empty, fun x hx => ⟨fun h => h.elim, fun h => ?_⟩⟩
    rw [mld_eq_of_isClosed hX hlc hx, WithBot.coe_lt_coe] at h
    have h0 : 0 ≤ P.Δ (closedPointDivisor hX hx) := P.nonneg _
    linarith
  · replace ht := not_le.mp ht
    classical
    let B : Finset (PrimeDivisor X) := P.Δ.support.filter fun Q => 1 - P.Δ Q ≤ t
    refine ⟨(⋃ Q ∈ B, closure ({Q.1} : Set X.toScheme))ᶜ, ?_, fun x hx => ?_⟩
    · exact (B.finite_toSet.isClosed_biUnion fun Q _ => isClosed_closure).isOpen_compl
    · rw [mld_eq_of_isClosed hX hlc hx, WithBot.coe_lt_coe, Set.mem_compl_iff, Set.mem_iUnion₂]
      constructor
      · intro hU
        by_contra hle
        replace hle := not_lt.mp hle
        refine hU ⟨closedPointDivisor hX hx, ?_, subset_closure rfl⟩
        refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr fun h0 => ?_, hle⟩
        rw [h0] at hle
        linarith
      · rintro hlt ⟨Q, hQ, hxQ⟩
        have hxQ' : x = Q.1 := eq_of_isClosed_of_specializes hX Q hx (specializes_iff_mem_closure.mpr hxQ)
        have hQx : Q = closedPointDivisor hX hx := Subtype.ext hxQ'.symm
        subst hQx
        exact absurd (Finset.mem_filter.mp hQ).2 (not_le.mpr hlt)

end LSC

end MinimalModel

end
