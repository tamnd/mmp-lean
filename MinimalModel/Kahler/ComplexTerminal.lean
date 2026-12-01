/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Topology.Maps.Proper.Basic
import MinimalModel.Kahler.ComplexQFactorial

/-!
# Resolutions and terminal singularities of a reduced complex space

This file is the third part of layer 3 (the canonical class) of the vocabulary of route R9 (the Kähler setting). It gives proper bimeromorphic maps, resolutions, exceptional prime divisors and terminal singularities of reduced complex spaces. It does not state S59 `KahlerThreefoldMMP` (Höring-Peternell).

A normal `ℚ`-Gorenstein space `X` has terminal singularities when, for each resolution `f : Y → X` and each `f`-exceptional prime divisor `E` of `Y`, the discrepancy `a(E, X)` in `K_Y = f^* K_X + Σ a(E, X) E` is positive (Kollár-Mori, Birational geometry of algebraic varieties, Definition 2.34; Höring-Peternell, Minimal models for Kähler threefolds, Invent. Math. 203 (2016), Section 2). On a non-projective space `K_X` need not be a divisor, so this file uses the line bundle `ω_X^{[m]}` instead. Let `σ` be a frame of `ω_X^{[m]}` near `f(E)`. Then `m · a(E, X)` is the order along `E` of the pull-back `f^* σ`, which is a meromorphic section of `ω_Y^{⊗m}`. In coordinates `w` of `Y`, write `f^* σ = φ · (dw₁ ∧ ⋯ ∧ dwₙ)^{⊗m}`. Over the regular points of `X`, `σ = u · (dz₁ ∧ ⋯ ∧ dzₙ)^{⊗m}` in coordinates `z` of `X`, so `φ(w) = u(f(w)) · det (∂z/∂w)^m`. The discrepancy is positive exactly when, near a point of `E`, `φ` is holomorphic and vanishes on `E`.

* `Hom.IsProper f`: the map of the underlying spaces is proper.
* `Hom.IsLocalIsoAt f y`: near `y`, `f` is an open embedding and the maps of the local rings are isomorphisms, so `f` is an isomorphism from a neighbourhood of `y` onto an open set.
* `Hom.IsBimeromorphic f`: `f` is proper, and an isomorphism over the complement of a nowhere dense analytic subset `Z` of the target whose preimage is nowhere dense.
* `Hom.IsResolution f`: `f` is bimeromorphic and each point of the source is regular.
* `Hom.nonInjectiveLocus f`: the points near which `f` is not injective. `Hom.IsExceptional f E`: the prime divisor `E` lies in this locus.
* `RegularChart.IsMapNear b d f w F`: near `w`, the coordinates of `f` in the regular charts `b` and `d` are given by `F`.
* `CanonicalPowerFrame X m`: the data of a line bundle `L` on `X` that restricts on the regular locus to the `m`-th power of a canonical bundle `K`, with the regular charts of the frames of `K`, and the units `h x p` that compare the frame `e x` of `L` with the frame `κ p ^ m` of `K ^ m`. `CanonicalPowerFrame.hasInvertibleCanonicalPower`: these data give `HasInvertibleCanonicalPower X m`.
* `CanonicalPowerFrame.HasPositiveDiscrepancy T f E`: near some point `y` of `E`, in a regular chart of `Y`, the coefficient `φ` of the pull-back of a frame of `L` is holomorphic and vanishes on `E`. This is `a(E, X) > 0`.
* `ReducedComplexSpace.IsTerminal X`: `X` is normal, and for some `m > 0` and data `T` as above, the discrepancy of each exceptional prime divisor of each resolution is positive.

The exceptional prime divisors of a resolution of a normal space are the prime divisors whose image has codimension at least two. They are also the prime divisors that lie in the locus where `f` is not locally injective: a fibre of `f` through a point of such a divisor has positive dimension, and over a general point of a divisor of the normal space `X` the map `f` is an isomorphism. This file does not prove these facts. It does not prove either that the discrepancies do not depend on the choice of the data `T`, that every `ℚ`-Gorenstein space has such data, or that it suffices to look at one point of `E` (the order of a meromorphic section along an irreducible divisor is the same at each of its points). Resolutions exist (Aroca-Hironaka-Vicente), but this file does not prove it.

The checks F2 and F3 are in `MinimalModel/Fidelity/ComplexTerminal.lean`.
-/

open CategoryTheory Opposite TopologicalSpace Filter Topology

noncomputable section

namespace MinimalModel

namespace ReducedComplexSpace

namespace Hom

variable {X Y : ReducedComplexSpace} (f : Y ⟶ X)

/-- The holomorphic map `f` is proper: the map of the underlying spaces is proper. -/
def IsProper : Prop :=
  IsProperMap f.toHom.base

/-- Near `y`, `f` is an isomorphism onto an open set: on an open neighbourhood of `y`, `f` is an open embedding, and the maps of the local rings are isomorphisms. -/
def IsLocalIsoAt (y : Y.toLocallyRingedSpace) : Prop :=
  ∃ V : Opens Y.toLocallyRingedSpace, y ∈ V ∧
    IsOpenEmbedding ((V : Set Y.toLocallyRingedSpace).domRestrict f.toHom.base) ∧
    ∀ y' ∈ V, IsIso (AlgebraicGeometry.LocallyRingedSpace.Hom.stalkMap f.toHom y')

/-- `f` is a proper bimeromorphic map: it is proper, and there is a nowhere dense analytic subset `Z` of the target whose preimage is nowhere dense, such that `f` maps the complement of the preimage bijectively onto the complement of `Z` and is an isomorphism near each point of the complement of the preimage. -/
def IsBimeromorphic : Prop :=
  f.IsProper ∧ ∃ Z : Set X.toLocallyRingedSpace, X.IsAnalyticSubset Z ∧ interior Z = ∅ ∧
    interior (f.toHom.base ⁻¹' Z) = ∅ ∧ Set.BijOn f.toHom.base (f.toHom.base ⁻¹' Z)ᶜ Zᶜ ∧
    ∀ y ∉ f.toHom.base ⁻¹' Z, f.IsLocalIsoAt y

/-- `f` is a resolution: it is proper and bimeromorphic, and each point of the source is regular. -/
def IsResolution : Prop :=
  (∀ y, Y.IsRegularAt y) ∧ f.IsBimeromorphic

/-- The points near which `f` is not injective. -/
def nonInjectiveLocus : Set Y.toLocallyRingedSpace :=
  {y | ∀ V ∈ 𝓝 y, ¬ Set.InjOn f.toHom.base V}

/-- The prime divisor `E` of the source is exceptional for `f`: `f` is not injective near any point of `E`. For a bimeromorphic map to a normal space, these are the prime divisors whose image has codimension at least two. -/
def IsExceptional (E : Y.PrimeDivisor) : Prop :=
  E.1 ⊆ f.nonInjectiveLocus

end Hom

namespace RegularChart

variable {X Y : ReducedComplexSpace} {N n : ℕ}

/-- Near `w`, the coordinates of `f` in the regular charts `b` of the source and `d` of the target are given by `F`: for each point `w'` near `w` in the open set of `b` with `f w'` in the open set of `d`, the coordinates of `f w'` are `F` of the coordinates of `w'`. -/
def IsMapNear (b : Y.RegularChart N) (d : X.RegularChart n) (f : Y ⟶ X) (w : Y.toLocallyRingedSpace)
    (F : (Fin N → ℂ) → Fin n → ℂ) : Prop :=
  ∀ᶠ w' in 𝓝 w, ∀ (hb : w' ∈ b.domain) (hd : f.toHom.base w' ∈ d.domain),
    d.coord ⟨_, hd⟩ = F (b.coord ⟨w', hb⟩)

/-- The coordinates of a regular chart are continuous. -/
theorem continuous_coord (b : Y.RegularChart N) : Continuous b.coord :=
  continuous_subtype_val.comp b.iso.hom.base.hom.continuous

/-- Distinct points of a regular chart have distinct coordinates. -/
theorem coord_injective (b : Y.RegularChart N) : Function.Injective b.coord := fun w₁ w₂ h => by
  have e : ∀ w, b.iso.inv.base (b.iso.hom.base w) = w := fun w => congr($(b.iso.hom_inv_id).base w)
  rw [← e w₁, ← e w₂, show b.iso.hom.base w₁ = b.iso.hom.base w₂ from Subtype.ext h]

/-- The points of a regular chart whose coordinates lie in an open set `T` form a neighbourhood of each of them. -/
theorem image_mem_nhds (b : Y.RegularChart N) {T : Set (Fin N → ℂ)} (hT : IsOpen T) (w : b.domain)
    (hw : b.coord w ∈ T) : Subtype.val '' (b.coord ⁻¹' T) ∈ 𝓝 w.1 :=
  (b.domain.isOpenEmbedding'.isOpenMap _ (hT.preimage b.continuous_coord)).mem_nhds ⟨w, hw, rfl⟩

end RegularChart

variable (X : ReducedComplexSpace)

/-- The data that make `ω_X^{[m]}` locally free. `L` is a line bundle on `X`, and `K` is a canonical bundle of the regular locus: its frame `κ p` is `dz₁ ∧ ⋯ ∧ dzₙ` in the coordinates of the regular chart `c p`. On `L.U x ∩ K.U p`, the frame `e x` of `L` is `h x p • κ p ^ m`. The units `h` are compatible with the transition units of `L` and of `K ^ m`. -/
structure CanonicalPowerFrame (m : ℕ) where
  /-- The line bundle `ω_X^{[m]}` on `X`. -/
  L : X.LineBundle ⊤
  /-- The canonical bundle of the regular locus. -/
  K : X.LineBundle X.regularLocus
  /-- The dimension of the chart at `p`. -/
  n : X.regularLocus → ℕ
  /-- The regular chart of the frame of `K` at `p`. -/
  c : ∀ p, X.RegularChart (n p)
  le_domain : ∀ p, K.U p ≤ (c p).domain
  /-- The frames of `K` are `dz₁ ∧ ⋯ ∧ dzₙ` in the charts `c`, as in `LineBundle.IsCanonical`. -/
  isCanonical : ∀ p q r (hr : r ∈ K.U p ⊓ K.U q), ∃ F : (Fin (n p) → ℂ) → Fin (n q) → ℂ,
    (c p).IsCoordChangeNear (c q) r F ∧
    X.HasValueAt ((K.g p q : X.toLocallyRingedSpace.presheaf.obj (op (K.U p ⊓ K.U q)))) r hr
      (jacobianDet F ((c p).coord ⟨r, le_domain p hr.1⟩))
  /-- On `L.U x ∩ K.U p`, the frame `e x` of `L` is `h x p • κ p ^ m`. -/
  h : ∀ (x : (⊤ : Opens X.toLocallyRingedSpace)) (p : X.regularLocus),
    (X.toLocallyRingedSpace.presheaf.obj (op (L.U x ⊓ K.U p)))ˣ
  h_L : ∀ x x' p,
    X.restr (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
      L.U x ⊓ L.U x' ⊓ K.U p ≤ L.U x' ⊓ K.U p) (h x' p) =
    X.restr (inf_le_left : L.U x ⊓ L.U x' ⊓ K.U p ≤ L.U x ⊓ L.U x') (L.g x x') *
      X.restr (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        L.U x ⊓ L.U x' ⊓ K.U p ≤ L.U x ⊓ K.U p) (h x p)
  h_K : ∀ x p p',
    X.restr (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
      L.U x ⊓ K.U p ⊓ K.U p' ≤ L.U x ⊓ K.U p') (h x p') *
      X.restr (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        L.U x ⊓ K.U p ⊓ K.U p' ≤ K.U p ⊓ K.U p')
        ((K.g p p' : X.toLocallyRingedSpace.presheaf.obj (op (K.U p ⊓ K.U p'))) ^ m) =
    X.restr (inf_le_left : L.U x ⊓ K.U p ⊓ K.U p' ≤ L.U x ⊓ K.U p) (h x p)

namespace CanonicalPowerFrame

variable {X} {m : ℕ} (T : X.CanonicalPowerFrame m)

/-- The line bundle `K` of the data is a canonical bundle. -/
theorem isCanonical_K : T.K.IsCanonical :=
  ⟨T.n, T.c, T.le_domain, T.isCanonical⟩

include T in
/-- The data give a line bundle on `X` that restricts on the regular locus to the `m`-th power of a canonical bundle. -/
theorem hasInvertibleCanonicalPower : X.HasInvertibleCanonicalPower m := by
  refine ⟨T.L, T.K, T.isCanonical_K, fun x p => Units.map (X.restr
    (inf_le_inf_right _ inf_le_left : T.L.U ⟨x.1, trivial⟩ ⊓ X.regularLocus ⊓ T.K.U p ≤
      T.L.U ⟨x.1, trivial⟩ ⊓ T.K.U p)).toMonoidHom (T.h ⟨x.1, trivial⟩ p), fun x x' p => ?_,
    fun x p p' => ?_⟩
  · have hle : T.L.U ⟨x.1, trivial⟩ ⊓ X.regularLocus ⊓ (T.L.U ⟨x'.1, trivial⟩ ⊓ X.regularLocus) ⊓
        T.K.U p ≤ T.L.U ⟨x.1, trivial⟩ ⊓ T.L.U ⟨x'.1, trivial⟩ ⊓ T.K.U p :=
      inf_le_inf_right _ (inf_le_inf inf_le_left inf_le_left)
    have := congrArg (X.restr hle) (T.h_L ⟨x.1, trivial⟩ ⟨x'.1, trivial⟩ p)
    simp only [map_mul, restr_restr, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, LineBundle.restrict_g] at this ⊢
    convert this using 2 <;> first | rfl | exact heq_of_eq (restr_restr _ _ _)
  · have hle : T.L.U ⟨x.1, trivial⟩ ⊓ X.regularLocus ⊓ T.K.U p ⊓ T.K.U p' ≤
        T.L.U ⟨x.1, trivial⟩ ⊓ T.K.U p ⊓ T.K.U p' :=
      inf_le_inf_right _ (inf_le_inf_right _ inf_le_left)
    have := congrArg (X.restr hle) (T.h_K ⟨x.1, trivial⟩ p p')
    simp only [map_mul, map_pow, restr_restr, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, LineBundle.pow_g, Units.val_pow_eq_pow_val] at this ⊢
    convert this using 2 <;>
      first | rfl | exact heq_of_eq (restr_restr _ _ _) | exact heq_of_eq (map_pow _ _ _)

/-- The discrepancy of the prime divisor `E` of `Y` over `X` is positive. Near some point `y` of `E` there is a regular chart `b` of `Y` and a holomorphic function `φ` on an open set `O` of its coordinates that vanishes on `E`. Let `x` be a point of `X` with `f y` in the open set `L.U x` of the frame `e x` of `L`. At each point `w` of the chart with coordinates in `O` and `f w` regular in `L.U x`, `φ` is the coefficient of the pull-back of `e x` in the frame `(dw₁ ∧ ⋯ ∧ dwₙ)^{⊗m}`: `φ(w) = a · det (∂z/∂w)^m`, where `a` is the value at `f w` of the unit `h x (f w)` and `z` are the coordinates of the chart at `f w` of the data. So `φ` is the coefficient of `f^* e x` off the preimage of the singular locus, and the order of `f^* e x` along `E` is at least one. -/
def HasPositiveDiscrepancy {Y : ReducedComplexSpace} (f : Y ⟶ X) (E : Y.PrimeDivisor) : Prop :=
  ∃ y ∈ E.1, ∃ (x : (⊤ : Opens X.toLocallyRingedSpace)) (N : ℕ) (b : Y.RegularChart N)
    (hy : y ∈ b.domain) (O : Set (Fin N → ℂ)) (φ : (Fin N → ℂ) → ℂ),
    f.toHom.base y ∈ T.L.U x ∧ IsOpen O ∧ b.coord ⟨y, hy⟩ ∈ O ∧ DifferentiableOn ℂ φ O ∧
    (∀ w (hw : w ∈ b.domain), b.coord ⟨w, hw⟩ ∈ O → w ∈ E.1 → φ (b.coord ⟨w, hw⟩) = 0) ∧
    ∀ w (hw : w ∈ b.domain), b.coord ⟨w, hw⟩ ∈ O → ∀ (hx : f.toHom.base w ∈ T.L.U x)
      (hr : f.toHom.base w ∈ X.regularLocus),
      ∃ (a : ℂ) (F : (Fin N → ℂ) → Fin (T.n ⟨_, hr⟩) → ℂ),
        X.HasValueAt ((T.h x ⟨_, hr⟩ :
          X.toLocallyRingedSpace.presheaf.obj (op (T.L.U x ⊓ T.K.U ⟨_, hr⟩))))
          (f.toHom.base w) ⟨hx, T.K.mem _⟩ a ∧
        b.IsMapNear (T.c ⟨_, hr⟩) f w F ∧ φ (b.coord ⟨w, hw⟩) = a * jacobianDet F (b.coord ⟨w, hw⟩) ^ m

end CanonicalPowerFrame

/-- `X` has terminal singularities: `X` is normal, and for some `m > 0` there are data that make `ω_X^{[m]}` locally free, such that the discrepancy of each exceptional prime divisor of each resolution of `X` is positive. -/
def IsTerminal : Prop :=
  X.IsNormal ∧ ∃ (m : ℕ) (T : X.CanonicalPowerFrame m), 0 < m ∧
    ∀ (Y : ReducedComplexSpace) (f : Y ⟶ X), f.IsResolution → ∀ E : Y.PrimeDivisor,
      f.IsExceptional E → T.HasPositiveDiscrepancy f E

variable {X}

theorem IsTerminal.isNormal (h : X.IsTerminal) : X.IsNormal :=
  h.1

/-- A space with terminal singularities is `ℚ`-Gorenstein. -/
theorem IsTerminal.isQGorenstein (h : X.IsTerminal) : X.IsQGorenstein :=
  let ⟨m, T, hm, _⟩ := h.2
  ⟨m, hm, T.hasInvertibleCanonicalPower⟩

end ReducedComplexSpace

end MinimalModel

end
