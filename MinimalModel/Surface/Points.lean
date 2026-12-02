/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.ForMathlib.SchemeHeightCoheight
import MinimalModel.Statements.Basic

/-!
# Points of a normal variety and of a surface

This file applies `MinimalModel/ForMathlib/SchemeHeightCoheight.lean` to a normal variety `X` over a field `k`. In the specialization order of `X`, which has the generic point on top:

* `height x + coheight x = dim X` for each point `x` (`MinimalModel.NormalVariety.height_add_coheight`);
* the closed points are the points of height `0`, that is the points of coheight `dim X` (`MinimalModel.NormalVariety.isClosed_singleton_iff_coheight_eq_dim`);
* a morphism `X → Y` of normal varieties that is birational in the sense of `IsBirationalHom` gives `dim X = dim Y` (`MinimalModel.NormalVariety.dim_eq_of_isBirationalHom`).

On a surface, that is when `dim X = 2`, the prime divisors (the points of coheight one) are the curves (the points of height one) (`MinimalModel.NormalVariety.primeDivisorEquivCurve`), the closed points are the points of coheight two, and each point other than `C` in the closure of a curve `C` is a closed point (`MinimalModel.NormalVariety.isClosed_singleton_of_specializes`).

This is step A1b of milestone S5.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

namespace MinimalModel

namespace NormalVariety

variable {k : Type u} [Field k] (X : NormalVariety k)

/-- The Krull dimension of a normal variety is its dimension `dim X`. -/
theorem topologicalKrullDim_eq_dim : topologicalKrullDim X.toScheme = X.dim := by
  obtain ⟨n, hn, -⟩ := exists_topologicalKrullDim_eq_natCast X.str
  have hn' : topologicalKrullDim X.toScheme = ((n : ℕ∞) : WithBot ℕ∞) := hn
  rw [dim, hn']
  simp

/-- The height and the coheight of a point of a normal variety add up to its dimension. -/
theorem height_add_coheight (x : X.toScheme) : height x + coheight x = X.dim := by
  have h := height_add_coheight_eq_topologicalKrullDim X.str x
  rw [topologicalKrullDim_eq_dim] at h
  exact_mod_cast h

/-- The height of a point of a normal variety is at most its dimension. -/
theorem height_le_dim (x : X.toScheme) : height x ≤ X.dim :=
  (le_self_add).trans (X.height_add_coheight x).le

/-- The coheight of a point of a normal variety is at most its dimension. -/
theorem coheight_le_dim (x : X.toScheme) : coheight x ≤ X.dim :=
  (le_add_self).trans (X.height_add_coheight x).le

/-- A point of a normal variety is closed exactly when its coheight is the dimension. -/
theorem isClosed_singleton_iff_coheight_eq_dim {x : X.toScheme} :
    IsClosed ({x} : Set X.toScheme) ↔ coheight x = X.dim := by
  rw [Scheme.isClosed_singleton_iff_height_eq_zero, ← X.height_add_coheight x]
  constructor
  · intro h
    rw [h, zero_add]
  · intro h
    have hc : coheight x ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top X.dim) (X.coheight_le_dim x)
    exact WithTop.add_right_cancel hc (h.symm.trans (zero_add _).symm)

/-- A nonempty open subscheme of a normal variety has the dimension of the variety. -/
theorem topologicalKrullDim_eq_of_isOpenImmersion {Y : Scheme.{u}} (g : Y ⟶ X.toScheme)
    [IsOpenImmersion g] [Nonempty Y] : topologicalKrullDim Y = X.dim := by
  rw [AlgebraicGeometry.topologicalKrullDim_eq_of_isOpenImmersion X.str g, topologicalKrullDim_eq_dim]

/-- A birational morphism of normal varieties preserves the dimension. -/
theorem dim_eq_of_isBirationalHom {Y : NormalVariety k} (g : X.toScheme ⟶ Y.toScheme)
    (hg : IsBirationalHom g) : X.dim = Y.dim := by
  obtain ⟨U, ⟨y, hy⟩, hiso⟩ := hg
  have : Nonempty U.toScheme := ⟨⟨y, hy⟩⟩
  have : Nonempty (g ⁻¹ᵁ U).toScheme := ⟨(g ∣_ U).homeomorph.symm (Classical.arbitrary _)⟩
  have h1 := AlgebraicGeometry.topologicalKrullDim_eq_of_isOpenImmersion X.str (g ⁻¹ᵁ U).ι
  have h2 := AlgebraicGeometry.topologicalKrullDim_eq_of_isOpenImmersion Y.str U.ι
  have h3 := IsHomeomorph.topologicalKrullDim_eq _ (g ∣_ U).homeomorph.isHomeomorph
  have h : topologicalKrullDim X.toScheme = topologicalKrullDim Y.toScheme :=
    h1.symm.trans (h3.trans h2)
  rw [dim, dim, h]

/-! ## Surfaces -/

variable {X}

/-- On a surface, a point has coheight one exactly when it has height one. -/
theorem coheight_eq_one_iff_height_eq_one (hX : X.dim = 2) {x : X.toScheme} :
    coheight x = 1 ↔ height x = 1 := by
  have h := X.height_add_coheight x
  rw [hX, Nat.cast_ofNat, show (2 : ℕ∞) = 1 + 1 by norm_num] at h
  constructor
  · intro hc
    rw [hc] at h
    exact WithTop.add_right_cancel ENat.one_ne_top h
  · intro hh
    rw [hh] at h
    exact WithTop.add_left_cancel ENat.one_ne_top h

/-- On a surface, the prime divisors are the curves. -/
def primeDivisorEquivCurve (hX : X.dim = 2) : PrimeDivisor X ≃ Curve X where
  toFun P := ⟨P.1, (coheight_eq_one_iff_height_eq_one hX).mp P.2⟩
  invFun C := ⟨C.1, (coheight_eq_one_iff_height_eq_one hX).mpr C.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem primeDivisorEquivCurve_apply_coe (hX : X.dim = 2) (P : PrimeDivisor X) :
    (primeDivisorEquivCurve hX P).1 = P.1 := rfl

@[simp]
theorem primeDivisorEquivCurve_symm_apply_coe (hX : X.dim = 2) (C : Curve X) :
    ((primeDivisorEquivCurve hX).symm C).1 = C.1 := rfl

/-- On a surface, a point is closed exactly when its coheight is two. -/
theorem isClosed_singleton_iff_coheight_eq_two (hX : X.dim = 2) {x : X.toScheme} :
    IsClosed ({x} : Set X.toScheme) ↔ coheight x = 2 := by
  rw [isClosed_singleton_iff_coheight_eq_dim, hX, Nat.cast_ofNat]

/-- On a normal variety, each point other than a curve `c` in the closure of `c` is a closed point. -/
theorem isClosed_singleton_of_specializes {c p : X.toScheme} (hc : height c = 1) (h : c ⤳ p)
    (hp : p ≠ c) : IsClosed ({p} : Set X.toScheme) := by
  rw [Scheme.isClosed_singleton_iff_height_eq_zero]
  have hlt : p < c := lt_of_le_not_ge h fun h' => hp ((show p ⤳ c from h').antisymm h).eq
  have := height_add_one_le hlt
  rw [hc] at this
  rw [← nonpos_iff_eq_zero, ← ENat.add_le_add_iff_right ENat.one_ne_top, zero_add]
  exact this

end NormalVariety

end MinimalModel
