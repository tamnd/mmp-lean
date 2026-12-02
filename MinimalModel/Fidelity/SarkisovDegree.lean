/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.Sarkisov

/-!
# Fidelity checks F3 for the Sarkisov degree

Check F3 of spec 06.3 for `SarkisovDegree.lean`, used by S38.

* The links with a condition are the links of S36 when the condition is `True`, and each untwisting is a Sarkisov link of S36.
* The order of the Sarkisov degrees is irreflexive and transitive, a strict order as in He, Definition 2.9.
* The identity of a Mori fibre space is a square isomorphism, so it has no untwisting. The existence part of S38 asks for an untwisting only when the map is not a square isomorphism. The variant without this hypothesis is false for each terminal Mori fibre space, through the identity.
* A square isomorphism is a sequence of links of S36 with no link, and a link of the sequence of S38 adds a link of S36. So a finite sequence of untwistings that ends at a square isomorphism is a sequence of Sarkisov links in the sense of S36.

There is no F2 here: an instance needs a Mori fibre space, that is a variety of positive dimension with its intersection numbers.
-/

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The links with a condition -/

/-- A link of type I with the condition `True` is a link of type I. -/
theorem isLinkI_iff_from (M N : MoriFibreSpace k) (σ : FF N.A.X ≃ₐ[k] FF M.A.X) :
    IsLinkI M N σ ↔ IsLinkIFrom M N σ (fun _ _ _ => True) := by
  simp only [IsLinkI, IsLinkIFrom, and_true]

/-- A link of type II with the condition `True` is a link of type II. -/
theorem isLinkII_iff_from (M N : MoriFibreSpace k) (σ : FF N.A.X ≃ₐ[k] FF M.A.X) :
    IsLinkII M N σ ↔ IsLinkIIFrom M N σ (fun _ _ _ => True) := by
  simp only [IsLinkII, IsLinkIIFrom, and_true]

/-- A link of type III with the condition `True` is a link of type III. -/
theorem isLinkIII_iff_from (M N : MoriFibreSpace k) (σ : FF N.A.X ≃ₐ[k] FF M.A.X) :
    IsLinkIII M N σ ↔ IsLinkIIIFrom M N σ (fun _ _ => True) := by
  simp only [IsLinkIII, IsLinkIIIFrom, and_true]

/-- A link of type IVm with the condition `True` is a link of type IVm. -/
theorem isLinkIVm_iff_from (M N : MoriFibreSpace k) (σ : FF N.A.X ≃ₐ[k] FF M.A.X) :
    IsLinkIVm M N σ ↔ IsLinkIVmFrom M N σ (fun _ _ => True) := by
  simp only [IsLinkIVm, IsLinkIVmFrom, and_true]

/-- A link of type IVs with the condition `True` is a link of type IVs. -/
theorem isLinkIVs_iff_from (M N : MoriFibreSpace k) (σ : FF N.A.X ≃ₐ[k] FF M.A.X) :
    IsLinkIVs M N σ ↔ IsLinkIVsFrom M N σ (fun _ _ => True) := by
  simp only [IsLinkIVs, IsLinkIVsFrom, and_true]

/-- An untwisting is a Sarkisov link. -/
theorem IsUntwisting.isSarkisovLink {N : MoriFibreSpace k} {D' : Divisor ℤ N.A.X}
    {M M' : MoriFibreSpace k} {τ : FF N.A.X ≃ₐ[k] FF M.A.X} {σ : FF M'.A.X ≃ₐ[k] FF M.A.X}
    (h : IsUntwisting N D' M M' τ σ) : IsSarkisovLink M M' σ := by
  obtain ⟨-, -, h⟩ := h
  rcases h with ⟨-, h | h⟩ | ⟨-, h | h | h⟩
  · obtain ⟨X', Ξ, p, τ₁, t, σ', h, -⟩ := h
    exact Or.inl ⟨X', Ξ, p, τ₁, t, σ', h⟩
  · obtain ⟨X', Ξ, p, τ₁, Y', q, τ', ι, σ', h, -⟩ := h
    exact Or.inr (Or.inl ⟨X', Ξ, p, τ₁, Y', q, τ', ι, σ', h⟩)
  · obtain ⟨Ξ, s, Y', q, τ', σ', h, -⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨Ξ, s, Y', q, τ', σ', h⟩))
  · obtain ⟨R, Ξ, s, t, h, -⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨R, Ξ, s, t, h⟩)))
  · obtain ⟨R, Ξ, s, t, h, -⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨R, Ξ, s, t, h⟩)))

/-! ## The order of the degrees -/

/-- The order of the Sarkisov degrees is irreflexive. -/
theorem SarkisovDegree.lt_irrefl (d : SarkisovDegree) : ¬ d.Lt d := by
  rintro (h | ⟨-, h⟩ | ⟨-, -, h⟩) <;> exact _root_.lt_irrefl _ h

/-- The order of the Sarkisov degrees is transitive. -/
theorem SarkisovDegree.Lt.trans {a b c : SarkisovDegree} (h₁ : a.Lt b) (h₂ : b.Lt c) : a.Lt c := by
  rcases h₁ with h₁ | ⟨e₁, h₁⟩ | ⟨e₁, f₁, h₁⟩ <;> rcases h₂ with h₂ | ⟨e₂, h₂⟩ | ⟨e₂, f₂, h₂⟩
  · exact Or.inl (h₁.trans h₂)
  · exact Or.inl (h₁.trans_eq e₂)
  · exact Or.inl (h₁.trans_eq e₂)
  · exact Or.inl (e₁.trans_lt h₂)
  · exact Or.inr (Or.inl ⟨e₁.trans e₂, h₂.trans h₁⟩)
  · exact Or.inr (Or.inl ⟨e₁.trans e₂, f₂.symm.trans_lt h₁⟩)
  · exact Or.inl (e₁.trans_lt h₂)
  · exact Or.inr (Or.inl ⟨e₁.trans e₂, h₂.trans_eq f₁.symm⟩)
  · exact Or.inr (Or.inr ⟨e₁.trans e₂, f₁.trans f₂, h₁.trans h₂⟩)

/-! ## Square isomorphisms -/

/-- The identity of a Mori fibre space is a square isomorphism. -/
theorem IsSquareIso.refl (M : MoriFibreSpace k) : IsSquareIso M M AlgEquiv.refl :=
  ⟨Iso.refl _, Iso.refl _, by simp, by simp, by simp, isFieldPullback_id M.A.X⟩

/-- The identity of a Mori fibre space has no untwisting. -/
theorem not_isUntwisting_refl (N : MoriFibreSpace k) (D' : Divisor ℤ N.A.X) (M' : MoriFibreSpace k)
    (σ : FF M'.A.X ≃ₐ[k] FF N.A.X) : ¬ IsUntwisting N D' N M' AlgEquiv.refl σ :=
  fun h => h.2.1 (IsSquareIso.refl N)

/-- The existence part of S38 without the hypothesis that the map is not a square isomorphism is false for each Mori fibre space, through the identity. -/
theorem not_exists_untwisting_refl (N : MoriFibreSpace k) (D' : Divisor ℤ N.A.X) :
    ¬ ∃ (M' : MoriFibreSpace k) (σ : FF M'.A.X ≃ₐ[k] FF N.A.X) (τ' : FF N.A.X ≃ₐ[k] FF M'.A.X),
      AlgEquiv.refl = τ'.trans σ ∧ IsUntwisting N D' N M' AlgEquiv.refl σ :=
  fun ⟨M', σ, _, _, h⟩ => not_isUntwisting_refl N D' M' σ h

/-- A square isomorphism is a sequence of Sarkisov links with no link. -/
theorem IsSquareIso.sarkisovChain {M N : MoriFibreSpace k} {σ : FF N.A.X ≃ₐ[k] FF M.A.X}
    (h : IsSquareIso M N σ) : SarkisovChain M N σ := by
  obtain ⟨ξ, η, h₁, h₂, h₃, h₄⟩ := h
  exact SarkisovChain.iso M N ξ η σ h₁ h₂ h₃ h₄

/-- An untwisting followed by a sequence of Sarkisov links is a sequence of Sarkisov links. So a finite sequence of untwistings that ends at a square isomorphism factors the map into the links of S36. -/
theorem IsUntwisting.sarkisovChain {N : MoriFibreSpace k} {D' : Divisor ℤ N.A.X}
    {M M' : MoriFibreSpace k} {τ : FF N.A.X ≃ₐ[k] FF M.A.X} {σ : FF M'.A.X ≃ₐ[k] FF M.A.X}
    {τ' : FF N.A.X ≃ₐ[k] FF M'.A.X} (h : IsUntwisting N D' M M' τ σ) (hτ : τ = τ'.trans σ)
    (hc : SarkisovChain M' N τ') : SarkisovChain M N τ := by
  subst hτ
  exact SarkisovChain.link h.isSarkisovLink hc

end MinimalModel
