/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import MinimalModel.ForMathlib.NoetherNormalization

/-!
# Fidelity: Noether normalization for convergent power series

Checks F2 and F3 of spec 06.3 for `MinimalModel/ForMathlib/NoetherNormalization.lean`, in the ring `ℂ{z, w}` of convergent power series in two variables, with `z = X 0` and `w = X 1`. This is the first step of the irreducible components of analytic germs, which the global map from Cartier divisors to Weil divisors needs. It does not state S59 `KahlerThreefoldMMP`.

* F2: the ring `ℂ{z, w}` has Krull dimension two (`ringKrullDim_convergent_two`). The quotient by `w` has Krull dimension one (`ringKrullDim_convergent_two_quotient_w`), so the curve `w = 0` has a Noether normalization by one linear form (`exists_isNoetherNormalization_w`), and each of its Noether normalizations has one linear form (`isNoetherNormalization_w_dim`). A Noether normalization of the point has no linear form (`isNoetherNormalization_maximalIdeal_dim`).
* F3: the projection to `w` is not a Noether normalization of the curve `w = 0` (`not_isNoetherNormalization_w`), because `w` goes to zero in the quotient. So the choice of the linear forms matters.
-/

open ConvergentPowerSeries

noncomputable section

namespace MinimalModel

/-- F2: the ring `ℂ{z, w}` has Krull dimension two. -/
theorem ringKrullDim_convergent_two : ringKrullDim (ConvergentPowerSeries (Fin 2) ℂ) = 2 := by
  rw [ringKrullDim_eq_card, Fintype.card_fin]
  rfl

/-- F2: the quotient of `ℂ{z, w}` by `w` has Krull dimension one. -/
theorem ringKrullDim_convergent_two_quotient_w :
    ringKrullDim (ConvergentPowerSeries (Fin 2) ℂ ⧸
      Ideal.span {(X 1 : ConvergentPowerSeries (Fin 2) ℂ)}) = 1 := by
  have h := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (X_mem_nonZeroDivisors (σ := Fin 2) (𝕜 := ℂ) 1)
    (X_mem_maximalIdeal (σ := Fin 2) (𝕜 := ℂ) 1)
  rw [ringKrullDim_convergent_two] at h
  generalize ringKrullDim (ConvergentPowerSeries (Fin 2) ℂ ⧸
    Ideal.span {(X 1 : ConvergentPowerSeries (Fin 2) ℂ)}) = n at h ⊢
  induction n using WithBot.recBotCoe with
  | bot => exact absurd h (by decide)
  | coe n =>
    induction n using ENat.recTopCoe with
    | top => exact absurd h (by decide)
    | coe n =>
      have h' : ((n + 1 : ℕ) : WithBot ℕ∞) = ((2 : ℕ) : WithBot ℕ∞) := by
        push_cast; exact h
      have hn : n = 1 := by
        have h'' : n + 1 = 2 := by
          have := WithBot.coe_injective h'
          exact_mod_cast this
        omega
      rw [hn]
      rfl

/-- F2: each Noether normalization of the curve `w = 0` in `ℂ²` has one linear form. -/
theorem isNoetherNormalization_w_dim {d : ℕ} {c : Matrix (Fin d) (Fin 2) ℂ}
    (h : IsNoetherNormalization (Ideal.span {(X 1 : ConvergentPowerSeries (Fin 2) ℂ)}) c) :
    d = 1 := by
  have hd := h.ringKrullDim_quotient
  rw [ringKrullDim_convergent_two_quotient_w] at hd
  exact_mod_cast hd.symm

/-- The ideal of the curve `w = 0` is proper. -/
theorem span_w_ne_top : Ideal.span {(X 1 : ConvergentPowerSeries (Fin 2) ℂ)} ≠ ⊤ :=
  Ideal.span_singleton_ne_top fun h =>
    (IsLocalRing.mem_maximalIdeal _).mp (X_mem_maximalIdeal (σ := Fin 2) (𝕜 := ℂ) 1) h

/-- F2: the curve `w = 0` in `ℂ²` has a Noether normalization by one linear form. -/
theorem exists_isNoetherNormalization_w :
    ∃ c : Matrix (Fin 1) (Fin 2) ℂ,
      IsNoetherNormalization (Ideal.span {(X 1 : ConvergentPowerSeries (Fin 2) ℂ)}) c := by
  obtain ⟨d, c, h⟩ := exists_isNoetherNormalization _ span_w_ne_top
  obtain rfl := isNoetherNormalization_w_dim h
  exact ⟨c, h⟩

/-- F2: the quotient of `ℂ{z, w}` by its maximal ideal is a field, so a Noether normalization
of the point has no linear form. -/
theorem isNoetherNormalization_maximalIdeal_dim {d : ℕ} {c : Matrix (Fin d) (Fin 2) ℂ}
    (h : IsNoetherNormalization (IsLocalRing.maximalIdeal (ConvergentPowerSeries (Fin 2) ℂ)) c) :
    d = 0 := by
  have hd := h.ringKrullDim_quotient
  rw [ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
    (IsLocalRing.maximalIdeal.isMaximal _))] at hd
  exact_mod_cast hd.symm

/-- F3: the projection to `w` is not a Noether normalization of the curve `w = 0`: the series
`X 0` goes to `w`, which is zero in the quotient. -/
theorem not_isNoetherNormalization_w :
    ¬ IsNoetherNormalization (Ideal.span {(X 1 : ConvergentPowerSeries (Fin 2) ℂ)})
      (Matrix.of fun _ : Fin 1 => (Pi.single 1 1 : Fin 2 → ℂ)) := by
  intro h
  have hX : linSubst (Matrix.of fun _ : Fin 1 => (Pi.single 1 1 : Fin 2 → ℂ)) (X 0) =
      (X 1 : ConvergentPowerSeries (Fin 2) ℂ) := by
    rw [linSubst_X]
    exact linearForm_single 1
  apply nonZeroDivisors.ne_zero (X_mem_nonZeroDivisors (σ := Fin 1) (𝕜 := ℂ) 0)
  apply h.1
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hX, map_zero, map_zero, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

end MinimalModel
