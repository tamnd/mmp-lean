/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Unramified.Basic

/-!
# The bottom intermediate field

Let `E` be a field extension of `F`. This file gives two facts about the bottom intermediate field `⊥` of `E / F`, which is the image of `F`.

* When `F` is algebraically closed, an element of `E` that is algebraic over `⊥` is in `⊥` (`IntermediateField.mem_bot_of_isAlgebraic_bot`).
* The Kähler differentials of `E` over `F` and over `⊥` are the same module (`KaehlerDifferential.botEquiv`). The map `F → ⊥` is surjective, so `Ω[⊥⁄F] = 0`, and the exact sequence `E ⊗ Ω[⊥⁄F] → Ω[E⁄F] → Ω[E⁄⊥] → 0` gives the isomorphism.

These are general facts that are not in Mathlib. They can go upstream.
-/

namespace IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The map from `F` to the bottom intermediate field is surjective. -/
theorem algebraMap_bot_surjective : Function.Surjective (algebraMap F (⊥ : IntermediateField F E)) :=
  fun x => by
    obtain ⟨c, hc⟩ := mem_bot.mp x.2
    exact ⟨c, Subtype.ext hc⟩

/-- When `F` is algebraically closed, an element that is algebraic over the bottom intermediate field is in it. -/
theorem mem_bot_of_isAlgebraic_bot [IsAlgClosed F] {x : E}
    (hx : IsAlgebraic (⊥ : IntermediateField F E) x) : x ∈ (⊥ : IntermediateField F E) := by
  have hx' : IsIntegral F x := isIntegral_trans x hx.isIntegral
  have : Algebra.IsAlgebraic F F⟮x⟯ := isAlgebraic_adjoin_simple hx'
  rw [← eq_bot_of_isAlgClosed_of_isAlgebraic F⟮x⟯]
  exact mem_adjoin_simple_self F x

end IntermediateField

namespace KaehlerDifferential

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

/-- The Kähler differentials of `⊥` over `F` are zero, since `F → ⊥` is surjective. -/
instance subsingleton_bot : Subsingleton Ω[(⊥ : IntermediateField F E)⁄F] := by
  have : Algebra.FormallyUnramified F (⊥ : IntermediateField F E) :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId F _)
      IntermediateField.algebraMap_bot_surjective
  infer_instance

/-- The map `Ω[E⁄F] → Ω[E⁄⊥]` is injective. -/
theorem map_bot_injective :
    Function.Injective (map F (⊥ : IntermediateField F E) E E) := by
  rw [← LinearMap.ker_eq_bot, ← range_mapBaseChange, LinearMap.range_eq_bot]
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [Subsingleton.elim b 0]
  | add a b ha hb => simp_all

/-- The Kähler differentials of `E` over `F` and over the bottom intermediate field are the same module. -/
noncomputable def botEquiv : Ω[E⁄F] ≃ₗ[E] Ω[E⁄(⊥ : IntermediateField F E)] :=
  LinearEquiv.ofBijective (map F (⊥ : IntermediateField F E) E E)
    ⟨map_bot_injective F E, map_surjective F (⊥ : IntermediateField F E) E⟩

@[simp]
theorem botEquiv_D (a : E) : botEquiv F E (D F E a) = D (⊥ : IntermediateField F E) E a :=
  map_D F (⊥ : IntermediateField F E) E E a

@[simp]
theorem botEquiv_symm_D (a : E) :
    (botEquiv F E).symm (D (⊥ : IntermediateField F E) E a) = D F E a := by
  rw [LinearEquiv.symm_apply_eq, botEquiv_D]

/-- The two modules of Kähler differentials have the same dimension. -/
theorem finrank_bot :
    Module.finrank E Ω[E⁄(⊥ : IntermediateField F E)] = Module.finrank E Ω[E⁄F] :=
  (botEquiv F E).finrank_eq.symm

end KaehlerDifferential
