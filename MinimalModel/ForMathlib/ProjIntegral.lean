/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.FunctionField

/-!
# `Proj` of a graded domain is integral

Let `A` be a graded domain with a nonzero element of positive degree. This file shows that the scheme `Proj A` is integral (`AlgebraicGeometry.Proj.isIntegral_of_isDomain`). The stalks are domains, because they are subrings of localizations of `A`. The zero ideal is a point of `Proj A` (`AlgebraicGeometry.Proj.botPoint`), and its closure is all of `Proj A`.

These are general facts that are not in Mathlib. They can go upstream.
-/

universe u

open HomogeneousLocalization CategoryTheory

namespace AlgebraicGeometry.Proj

variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The stalks of `Proj A` are domains when `A` is a domain. -/
instance isDomain_stalk [IsDomain A] (x : Proj 𝒜) : IsDomain ((Proj 𝒜).presheaf.stalk x) := by
  have : x.asHomogeneousIdeal.toIdeal.IsPrime := ProjectiveSpectrum.isPrime x
  have : IsDomain (Localization x.asHomogeneousIdeal.toIdeal.primeCompl) :=
    IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors _)
  have : IsDomain (AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal) :=
    Function.Injective.isDomain
      (algebraMap (AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal)
        (Localization x.asHomogeneousIdeal.toIdeal.primeCompl))
      fun a b h => val_injective _ (by simpa only [HomogeneousLocalization.algebraMap_apply] using h)
  exact Function.Injective.isDomain (stalkIso 𝒜 x).commRingCatIsoToRingEquiv
    (stalkIso 𝒜 x).commRingCatIsoToRingEquiv.injective

variable {𝒜}

/-- The zero ideal of a graded domain, as a point of `Proj A`. It needs a nonzero element `f` of positive degree. -/
def botPoint [IsDomain A] {f : A} {m : ℕ} (f_deg : f ∈ 𝒜 m) (hm : 0 < m) (hf : f ≠ 0) :
    ProjectiveSpectrum 𝒜 where
  asHomogeneousIdeal := ⊥
  isPrime := by rw [HomogeneousIdeal.toIdeal_bot]; exact Ideal.isPrime_bot
  not_irrelevant_le h := hf <| by
    have hmem : f ∈ HomogeneousIdeal.irrelevant 𝒜 := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne 𝒜 f_deg hm.ne']
    have h2 : f ∈ (⊥ : HomogeneousIdeal 𝒜).toIdeal := h hmem
    rwa [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h2

/-- Every point of `Proj A` is a specialization of the zero ideal. -/
theorem mem_closure_botPoint [IsDomain A] {f : A} {m : ℕ} (f_deg : f ∈ 𝒜 m) (hm : 0 < m)
    (hf : f ≠ 0) (x : ProjectiveSpectrum 𝒜) :
    x ∈ closure ({botPoint f_deg hm hf} : Set (ProjectiveSpectrum 𝒜)) :=
  (ProjectiveSpectrum.le_iff_mem_closure 𝒜 _ x).mp
    (show (⊥ : HomogeneousIdeal 𝒜) ≤ x.asHomogeneousIdeal from bot_le)

/-- `Proj A` is irreducible when `A` is a domain with a nonzero element of positive degree. -/
theorem irreducibleSpace_of_isDomain [IsDomain A] {f : A} {m : ℕ} (f_deg : f ∈ 𝒜 m)
    (hm : 0 < m) (hf : f ≠ 0) : IrreducibleSpace (Proj 𝒜) := by
  rw [irreducibleSpace_def]
  have h : closure ({botPoint f_deg hm hf} : Set (ProjectiveSpectrum 𝒜)) = ⊤ :=
    eq_top_iff.mpr fun x _ => mem_closure_botPoint f_deg hm hf x
  change IsIrreducible (⊤ : Set (ProjectiveSpectrum 𝒜))
  rw [← h]
  exact isIrreducible_singleton.closure

/-- `Proj A` is an integral scheme when `A` is a domain with a nonzero element of positive degree. -/
theorem isIntegral_of_isDomain [IsDomain A] {f : A} {m : ℕ} (f_deg : f ∈ 𝒜 m) (hm : 0 < m)
    (hf : f ≠ 0) : IsIntegral (Proj 𝒜) := by
  have := irreducibleSpace_of_isDomain f_deg hm hf
  have : IsReduced (Proj 𝒜) := isReduced_of_isReduced_stalk _
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- The generic point of `Proj A` is the zero ideal. -/
theorem genericPoint_eq_botPoint [IsDomain A] {f : A} {m : ℕ} (f_deg : f ∈ 𝒜 m) (hm : 0 < m)
    (hf : f ≠ 0) :
    haveI := irreducibleSpace_of_isDomain f_deg hm hf
    genericPoint (Proj 𝒜) = botPoint f_deg hm hf := by
  have := irreducibleSpace_of_isDomain f_deg hm hf
  refine ((genericPoint_spec (Proj 𝒜)).eq ?_)
  change closure ({botPoint f_deg hm hf} : Set (ProjectiveSpectrum 𝒜)) = ⊤
  exact eq_top_iff.mpr fun x _ => mem_closure_botPoint f_deg hm hf x

end AlgebraicGeometry.Proj
