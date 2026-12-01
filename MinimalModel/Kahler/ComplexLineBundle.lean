/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import MinimalModel.Kahler.ComplexSpacePoints

/-!
# Line bundles and the canonical bundle of a reduced complex space

This file is the first part of layer 3 (the canonical class) of the vocabulary of route R9 (the Kähler setting). It gives the line bundles on the open sets of a reduced complex space, the canonical bundle of the regular locus, and the condition of Höring-Peternell that a reflexive power `ω_X^{[m]}` of the canonical sheaf is locally free. It does not state S59 `KahlerThreefoldMMP` (Höring-Peternell).

On a compact complex space that is not projective, the canonical bundle need not have a meromorphic section, so `K_X` need not be a Weil divisor. This is why Höring and Peternell (Minimal models for Kähler threefolds, Invent. Math. 203 (2016), Section 2) ask, in the definition of a `ℚ`-factorial space, that some reflexive power `ω_X^{[m]}` be locally free. This file works with line bundles, not with divisors, for this reason.

A line bundle is given by its transition functions (Hartshorne, Algebraic geometry, II Exercise 5.18; Grauert-Remmert, Coherent analytic sheaves). For each point `x` of an open set `W`, there is an open neighbourhood `U x` of `x` in `W` with a frame `e x` of the bundle over `U x`. On `U x ∩ U y` the frames differ by a unit: `e y = g x y • e x`. The units satisfy the cocycle condition `g x z = g x y * g y z` on triple intersections.

* `ReducedComplexSpace.restr`: the restriction of sections to a smaller open set, as a ring homomorphism.
* `ReducedComplexSpace.HasValueAt f y a`: the section `f` takes the value `a` at `y`, that is the germ of `f - a` at `y` is in the maximal ideal.
* `ReducedComplexSpace.LineBundle X W`: a line bundle on the open set `W`, given by an open cover of `W` indexed by the points of `W`, and transition units with the cocycle condition.
* `LineBundle.IsIso L L'`: the two line bundles on `W` are isomorphic. An isomorphism maps the frame `e x` of `L` to `h x y • e' y` on `U x ∩ U' y`.
* `LineBundle.pow L m`: the tensor power `L ^ m`, with transition units `g x y ^ m`. `LineBundle.restrict L`: the restriction of `L` to a smaller open set. `LineBundle.trivial W`: the trivial line bundle, with transition units `1`.
* `ReducedComplexSpace.RegularChart X n`: an open set of `X` with an isomorphism over `ℂ` to an open set `V` of `ℂⁿ`. `RegularChart.coord`: the coordinates of a point. `ReducedComplexSpace.regularLocus X`: the open set of the regular points.
* `jacobianDet F z`: the determinant of the derivative of `F : ℂⁿ → ℂⁿ` at `z`.
* `LineBundle.IsCanonical L`: `L` is the canonical bundle `Λⁿ T*` of the regular points of `W`. The frame `e x` is `dz₁ ∧ ⋯ ∧ dzₙ` in the coordinates `z` of a chart at `x`. Then `e y = det (∂z'/∂z) • e x` for the coordinates `z'` of the chart at `y`, so the value of `g x y` at `p` is the Jacobian determinant of the change of coordinates at `p`.
* `ReducedComplexSpace.HasInvertibleCanonicalPower X m`: some line bundle on `X` restricts on the regular locus to the `m`-th power of a canonical bundle. `ReducedComplexSpace.IsQGorenstein X`: this holds for some `m > 0`.

On a normal space, the reflexive power `ω_X^{[m]}` is the push-forward of `ω_{X_reg}^{⊗m}` from the regular locus, whose complement has codimension at least two. A line bundle on a normal space is the push-forward of its restriction to the regular locus. So `ω_X^{[m]}` is locally free exactly when some line bundle on `X` restricts to `ω_{X_reg}^{⊗m}`, which is `HasInvertibleCanonicalPower X m`. This file does not prove these facts. Any two canonical bundles of the regular locus are isomorphic, so `HasInvertibleCanonicalPower` does not depend on the choice of the canonical bundle. This file does not prove this either.

The checks F2 and F3 are in `MinimalModel/Fidelity/ComplexLineBundles.lean`.
-/

open CategoryTheory Opposite TopologicalSpace Filter Topology

noncomputable section

namespace MinimalModel

namespace ReducedComplexSpace

variable (X : ReducedComplexSpace)

/-- The restriction of the sections of the structure sheaf from `U` to an open set `V ≤ U`. -/
abbrev restr {U V : Opens X.toLocallyRingedSpace} (h : V ≤ U) :
    X.toLocallyRingedSpace.presheaf.obj (op U) →+* X.toLocallyRingedSpace.presheaf.obj (op V) :=
  (X.toLocallyRingedSpace.presheaf.map (homOfLE h).op).hom

variable {X}

theorem restr_restr {U V V' : Opens X.toLocallyRingedSpace} (h : V ≤ U) (h' : V' ≤ V)
    (f : X.toLocallyRingedSpace.presheaf.obj (op U)) :
    X.restr h' (X.restr h f) = X.restr (h'.trans h) f := by
  rw [restr, restr, restr, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem restr_self {U : Opens X.toLocallyRingedSpace} (h : U ≤ U)
    (f : X.toLocallyRingedSpace.presheaf.obj (op U)) : X.restr h f = f := by
  rw [restr, show homOfLE h = 𝟙 U from rfl, op_id, CategoryTheory.Functor.map_id]
  rfl

variable (X)

/-- The section `f` takes the value `a` at the point `y`: the germ of `f - a` at `y` is in the maximal ideal of the local ring at `y`. -/
def HasValueAt {U : Opens X.toLocallyRingedSpace} (f : X.toLocallyRingedSpace.presheaf.obj (op U))
    (y : X.toLocallyRingedSpace) (hy : y ∈ U) (a : ℂ) : Prop :=
  X.toLocallyRingedSpace.presheaf.germ U y hy (f - algebraMap ℂ _ a) ∈
    IsLocalRing.maximalIdeal (X.toLocallyRingedSpace.presheaf.stalk y)

theorem hasValueAt_algebraMap {U : Opens X.toLocallyRingedSpace} (y : X.toLocallyRingedSpace)
    (hy : y ∈ U) (a : ℂ) : X.HasValueAt (algebraMap ℂ _ a : X.toLocallyRingedSpace.presheaf.obj (op U)) y hy a := by
  rw [HasValueAt, sub_self, map_zero]
  exact Ideal.zero_mem _

theorem hasValueAt_one {U : Opens X.toLocallyRingedSpace} (y : X.toLocallyRingedSpace)
    (hy : y ∈ U) : X.HasValueAt (1 : X.toLocallyRingedSpace.presheaf.obj (op U)) y hy 1 := by
  simpa using X.hasValueAt_algebraMap (U := U) y hy 1

/-- A line bundle on the open set `W` of `X`, given by transition functions. Each point `x` of `W` has an open neighbourhood `U x` in `W` with a frame `e x` over `U x`. On `U x ∩ U y`, the frames differ by the unit `g x y`: `e y = g x y • e x`. The units satisfy the cocycle condition `g x z = g x y * g y z` on `U x ∩ U y ∩ U z`. -/
structure LineBundle (W : Opens X.toLocallyRingedSpace) where
  /-- The open set of the frame at `x`. -/
  U : W → Opens X.toLocallyRingedSpace
  mem : ∀ x, x.1 ∈ U x
  le : ∀ x, U x ≤ W
  /-- The transition units: `e y = g x y • e x` on `U x ∩ U y`. -/
  g : ∀ x y, (X.toLocallyRingedSpace.presheaf.obj (op (U x ⊓ U y)))ˣ
  cocycle : ∀ x y z,
    X.restr (inf_le_left : U x ⊓ U y ⊓ U z ≤ U x ⊓ U y) (g x y) *
      X.restr (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        U x ⊓ U y ⊓ U z ≤ U y ⊓ U z) (g y z) =
      X.restr (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        U x ⊓ U y ⊓ U z ≤ U x ⊓ U z) (g x z)

namespace LineBundle

variable {X} {W : Opens X.toLocallyRingedSpace}

/-- The line bundles `L` and `L'` on `W` are isomorphic. An isomorphism maps the frame `e x` of `L` to `h x y • e' y` on `U x ∩ U' y`, where `e' y` is the frame of `L'`. It is compatible with the transition units of `L` (`e x' = g x x' • e x`) and of `L'` (`e' y' = g' y y' • e' y`). -/
def IsIso (L L' : X.LineBundle W) : Prop :=
  ∃ h : ∀ x y, (X.toLocallyRingedSpace.presheaf.obj (op (L.U x ⊓ L'.U y)))ˣ,
    (∀ x x' y,
      X.restr (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        L.U x ⊓ L.U x' ⊓ L'.U y ≤ L.U x' ⊓ L'.U y) (h x' y) =
      X.restr (inf_le_left : L.U x ⊓ L.U x' ⊓ L'.U y ≤ L.U x ⊓ L.U x') (L.g x x') *
        X.restr (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
          L.U x ⊓ L.U x' ⊓ L'.U y ≤ L.U x ⊓ L'.U y) (h x y)) ∧
    (∀ x y y',
      X.restr (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        L.U x ⊓ L'.U y ⊓ L'.U y' ≤ L.U x ⊓ L'.U y') (h x y') *
        X.restr (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
          L.U x ⊓ L'.U y ⊓ L'.U y' ≤ L'.U y ⊓ L'.U y') (L'.g y y') =
      X.restr (inf_le_left : L.U x ⊓ L'.U y ⊓ L'.U y' ≤ L.U x ⊓ L'.U y) (h x y))

/-- The tensor power `L ^ m`: the transition units are `g x y ^ m`. -/
def pow (L : X.LineBundle W) (m : ℕ) : X.LineBundle W where
  U := L.U
  mem := L.mem
  le := L.le
  g x y := L.g x y ^ m
  cocycle x y z := by
    simp only [Units.val_pow_eq_pow_val, map_pow, ← mul_pow, L.cocycle]

/-- The restriction of a line bundle on `W` to an open set `W' ≤ W`. -/
def restrict (L : X.LineBundle W) {W' : Opens X.toLocallyRingedSpace} (hW : W' ≤ W) :
    X.LineBundle W' where
  U x := L.U ⟨x.1, hW x.2⟩ ⊓ W'
  mem x := ⟨L.mem _, x.2⟩
  le _ := inf_le_right
  g x y := Units.map (X.restr (inf_le_inf inf_le_left inf_le_left :
    L.U ⟨x.1, hW x.2⟩ ⊓ W' ⊓ (L.U ⟨y.1, hW y.2⟩ ⊓ W') ≤
      L.U ⟨x.1, hW x.2⟩ ⊓ L.U ⟨y.1, hW y.2⟩)).toMonoidHom (L.g _ _)
  cocycle x y z := by
    have hle : L.U ⟨x.1, hW x.2⟩ ⊓ W' ⊓ (L.U ⟨y.1, hW y.2⟩ ⊓ W') ⊓ (L.U ⟨z.1, hW z.2⟩ ⊓ W') ≤
        L.U ⟨x.1, hW x.2⟩ ⊓ L.U ⟨y.1, hW y.2⟩ ⊓ L.U ⟨z.1, hW z.2⟩ :=
      le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
        (inf_le_left.trans (inf_le_right.trans inf_le_left))) (inf_le_right.trans inf_le_left)
    have := congrArg (X.restr hle) (L.cocycle ⟨x.1, hW x.2⟩ ⟨y.1, hW y.2⟩ ⟨z.1, hW z.2⟩)
    simp only [map_mul, restr_restr, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass] at this ⊢
    exact this

/-- The trivial line bundle on `W`: the frame is `1` over `W`, and the transition units are `1`. -/
def trivial (W : Opens X.toLocallyRingedSpace) : X.LineBundle W where
  U _ := W
  mem x := x.2
  le _ := le_rfl
  g _ _ := 1
  cocycle _ _ _ := by simp

@[simp]
theorem pow_g (L : X.LineBundle W) (m : ℕ) (x y : W) : (L.pow m).g x y = L.g x y ^ m :=
  rfl

@[simp]
theorem restrict_g (L : X.LineBundle W) {W' : Opens X.toLocallyRingedSpace} (hW : W' ≤ W)
    (x y : W') : Units.val ((L.restrict hW).g x y) =
      X.restr (inf_le_inf inf_le_left inf_le_left :
        L.U ⟨x.1, hW x.2⟩ ⊓ W' ⊓ (L.U ⟨y.1, hW y.2⟩ ⊓ W') ≤
          L.U ⟨x.1, hW x.2⟩ ⊓ L.U ⟨y.1, hW y.2⟩)
        (L.g ⟨x.1, hW x.2⟩ ⟨y.1, hW y.2⟩ : X.toLocallyRingedSpace.presheaf.obj _) :=
  rfl

@[simp]
theorem trivial_g (x y : W) : (trivial (X := X) W).g x y = 1 :=
  rfl

end LineBundle

/-- A regular chart of `X` of dimension `n`: an open set of `X` with an isomorphism over `ℂ` to an open set `V` of `ℂⁿ`. -/
structure RegularChart (n : ℕ) where
  /-- The open set of `X`. -/
  domain : Opens X.toLocallyRingedSpace
  /-- The open set of `ℂⁿ`. -/
  V : Set (Fin n → ℂ)
  isOpen : IsOpen V
  /-- The isomorphism of locally ringed spaces from the open set of `X` to `V`. -/
  iso : X.toLocallyRingedSpace.restrict domain.isOpenEmbedding ≅
    (ComplexLocalModel.ofOpen isOpen).toLocallyRingedSpace
  /-- The isomorphism is a map over `ℂ`. -/
  iso_comp : iso.hom ≫ (ComplexLocalModel.ofOpen isOpen).structureMap =
    X.toLocallyRingedSpace.ofRestrict domain.isOpenEmbedding ≫ X.structureMap

namespace RegularChart

variable {X} {n n' : ℕ}

/-- The coordinates in `ℂⁿ` of a point of the open set of the chart. -/
def coord (c : X.RegularChart n) (y : c.domain) : Fin n → ℂ :=
  (c.iso.hom.base y).1

/-- Near `p`, the coordinates of `d` are `F` of the coordinates of `c`: `F` is the change of coordinates from `c` to `d` near `p`. -/
def IsCoordChangeNear (c : X.RegularChart n) (d : X.RegularChart n') (p : X.toLocallyRingedSpace)
    (F : (Fin n → ℂ) → Fin n' → ℂ) : Prop :=
  ∀ᶠ q in 𝓝 p, ∀ (hc : q ∈ c.domain) (hd : q ∈ d.domain), d.coord ⟨q, hd⟩ = F (c.coord ⟨q, hc⟩)

end RegularChart

/-- The regular locus of `X`: the open set of the regular points. -/
def regularLocus : Opens X.toLocallyRingedSpace where
  carrier := {x | X.IsRegularAt x}
  is_open' := isOpen_iff_forall_mem_open.mpr fun _ ⟨U, hx, n, V, hV, e, he⟩ =>
    ⟨U, fun _ hy => ⟨U, hy, n, V, hV, e, he⟩, U.2, hx⟩

theorem mem_regularLocus {x : X.toLocallyRingedSpace} : x ∈ X.regularLocus ↔ X.IsRegularAt x :=
  Iff.rfl

/-- The Jacobian determinant of `F : ℂⁿ → ℂⁿ'` at `z`: the determinant of the matrix of the partial derivatives of `F` at `z` when `n' = n`, and `0` otherwise. -/
def jacobianDet {n n' : ℕ} (F : (Fin n → ℂ) → Fin n' → ℂ) (z : Fin n → ℂ) : ℂ :=
  if h : n' = n then
    (Matrix.of fun i j : Fin n => fderiv ℂ F z (Pi.single j 1) (Fin.cast h.symm i)).det
  else 0

theorem jacobianDet_id {n : ℕ} (z : Fin n → ℂ) : jacobianDet (id : (Fin n → ℂ) → Fin n → ℂ) z = 1 := by
  simp only [jacobianDet, ↓reduceDIte, fderiv_id]
  rw [← Matrix.det_one (n := Fin n) (R := ℂ)]
  congr 1
  ext i j
  simp [Matrix.one_apply, Pi.single_apply]

namespace LineBundle

variable {X} {W : Opens X.toLocallyRingedSpace}

/-- `L` is the canonical bundle `Λⁿ T*` of `W`, whose points are regular. Each point `x` of `W` has a regular chart `c x` whose open set contains `U x`, and the frame `e x` of `L` is `dz₁ ∧ ⋯ ∧ dzₙ` in the coordinates `z` of `c x`. Then `e y = det (∂z'/∂z) • e x` for the coordinates `z'` of `c y`, so at each point `p` of `U x ∩ U y`, the value of `g x y` is the Jacobian determinant at `p` of the change of coordinates from `c x` to `c y`. The charts can have different dimensions at different points. -/
def IsCanonical (L : X.LineBundle W) : Prop :=
  ∃ (n : W → ℕ) (c : ∀ x, X.RegularChart (n x)) (hc : ∀ x, L.U x ≤ (c x).domain),
    ∀ x y p (hp : p ∈ L.U x ⊓ L.U y), ∃ F : (Fin (n x) → ℂ) → Fin (n y) → ℂ,
      (c x).IsCoordChangeNear (c y) p F ∧
      X.HasValueAt ((L.g x y : X.toLocallyRingedSpace.presheaf.obj (op (L.U x ⊓ L.U y)))) p hp
        (jacobianDet F ((c x).coord ⟨p, hc x hp.1⟩))

end LineBundle

/-- Some line bundle on `X` restricts on the regular locus to the `m`-th power of a canonical bundle. For a normal space `X`, this says that the reflexive power `ω_X^{[m]}` of the canonical sheaf is locally free. -/
def HasInvertibleCanonicalPower (m : ℕ) : Prop :=
  ∃ (L : X.LineBundle ⊤) (K : X.LineBundle X.regularLocus), K.IsCanonical ∧
    (L.restrict le_top).IsIso (K.pow m)

/-- `X` is `ℚ`-Gorenstein: some reflexive power `ω_X^{[m]}` with `m > 0` is locally free. -/
def IsQGorenstein : Prop :=
  ∃ m, 0 < m ∧ X.HasInvertibleCanonicalPower m

end ReducedComplexSpace

end MinimalModel

end
