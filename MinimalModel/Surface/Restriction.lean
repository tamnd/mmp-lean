/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.AffineLine
import MinimalModel.ForMathlib.PlaceOfTranscendental
import MinimalModel.ForMathlib.StalkFunctionField
import MinimalModel.Surface.Hartogs
import MinimalModel.Surface.Points
import MinimalModel.Surface.RationalCurve

/-!
# The restriction of sections to a rational curve

Let `X` be a normal surface over an algebraically closed field `k` of characteristic zero. Let `E` be a rational curve on `X`, and let `D` be a divisor with intersection number `d = D · E` (`IsIntersectionNumber`). This file proves that the sections of `D` modulo the sections of `D - E` form a space of dimension at most `d + 1`.

* The value at a point `x` of a rational function `f` in the stalk at `x` is the class of `f` in the residue field `κ(x)` (`MinimalModel.valueAt`). It is a `k`-linear map on the stalk (`MinimalModel.valueAtₗ`).
* Let `g` be a rational function with `ord_E g = -D(E)`. The restriction map sends a section `φ` of `D` to the value of `φ g⁻¹` on `E` (`MinimalModel.restrictSections`). Its kernel is the space of sections of `D - E` (`MinimalModel.ker_restrictSections`).
* The intersection number gives local equations `s` of `D + div g` near the centre of each place `w` of `E`, and the order `e w` of `s` at `w`. By the Hartogs property at the centre, the function `φ g⁻¹ s` is in the stalk there. So the restriction of `φ` is in the Riemann-Roch space `L(e)` of `E` (`MinimalModel.restrictSections_mem_rrSpace`).
* On a rational curve, `L(e)` has dimension at most `∑ e w + 1 = d + 1` (`MinimalModel.Curve.IsRational.finrank_rrSpace_le`). So `dim H⁰(D) / H⁰(D - E) ≤ d + 1` (`MinimalModel.finrank_sections_quotient_le`), and `h⁰(D) ≤ h⁰(D - E) + d + 1` (`MinimalModel.h0_le_h0_sub_add`). If `d < 0`, then `h⁰(D) = h⁰(D - E)` (`MinimalModel.h0_sub_eq_of_neg`).

The source is the exact sequence `0 → 𝒪(D - E) → 𝒪(D) → 𝒪_E(D) → 0` of Hartshorne, Algebraic Geometry, proof of Theorem V.1.6, with Riemann's inequality on `E ≅ ℙ¹`.

This is step D1, part 2, of milestone S5.
-/

universe u

open AlgebraicGeometry CategoryTheory Order WithZero

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

attribute [local instance] NormalVariety.residueFieldAlgebra

/-! ## The value of a rational function at a point -/

/-- The map from the stalk at a point to the function field is injective. -/
theorem injective_algebraMap_stalk (x : X.toScheme) :
    Function.Injective (algebraMap (X.toScheme.presheaf.stalk x) (FF X)) :=
  IsFractionRing.injective _ _

/-- The germ at `x` of the constant `c` is the constant `c` of the function field. -/
theorem algebraMap_germ_toΓ (x : X.toScheme) (c : k) :
    algebraMap (X.toScheme.presheaf.stalk x) (FF X)
        ((X.toScheme.presheaf.germ ⊤ x trivial).hom (X.toΓ c)) = algebraMap k (FF X) c := by
  have h := X.toScheme.presheaf.germ_stalkSpecializes (U := ⊤)
    (show x ∈ (⊤ : X.toScheme.Opens) from trivial) (genericPoint_specializes x)
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom h) (X.toΓ c)

/-- The class of the germ at `x` of the constant `c` in the residue field `κ(x)` is the constant `c`. -/
theorem residue_germ_toΓ (x : X.toScheme) (c : k) :
    (X.toScheme.residue x).hom ((X.toScheme.presheaf.germ ⊤ x trivial).hom (X.toΓ c)) =
      algebraMap k (X.toScheme.residueField x) c :=
  rfl

open Classical in
/-- The value at the point `x` of a rational function `f`. If `f` is in the stalk at `x`, then it is the class of `f` in the residue field `κ(x)`. If not, then it is `0`. -/
def valueAt (x : X.toScheme) (f : FF X) : X.toScheme.residueField x :=
  if h : ∃ t : X.toScheme.presheaf.stalk x, algebraMap _ (FF X) t = f then
    (X.toScheme.residue x).hom h.choose
  else 0

/-- The value at `x` of an element `t` of the stalk at `x` is the class of `t` in `κ(x)`. -/
theorem valueAt_algebraMap (x : X.toScheme) (t : X.toScheme.presheaf.stalk x) :
    valueAt x (algebraMap _ (FF X) t) = (X.toScheme.residue x).hom t := by
  have h : ∃ t' : X.toScheme.presheaf.stalk x, algebraMap _ (FF X) t' = algebraMap _ (FF X) t :=
    ⟨t, rfl⟩
  unfold valueAt
  rw [dif_pos h]
  exact congrArg (X.toScheme.residue x).hom (injective_algebraMap_stalk x h.choose_spec)

/-- The constants of the function field are in the stalk at each point. -/
theorem constant_mem_stalkSubring (x : X.toScheme) (c : k) :
    algebraMap k (FF X) c ∈ stalkSubring x :=
  RingHom.mem_range.mpr ⟨_, algebraMap_germ_toΓ x c⟩

/-- The stalk at `x`, as a `k`-subspace of the function field. -/
def stalkSubmodule (x : X.toScheme) : Submodule k (FF X) where
  carrier := stalkSubring x
  add_mem' ha hb := (stalkSubring x).add_mem ha hb
  zero_mem' := (stalkSubring x).zero_mem
  smul_mem' c f hf := by
    rw [Algebra.smul_def]
    exact (stalkSubring x).mul_mem (constant_mem_stalkSubring x c) hf

theorem mem_stalkSubmodule_iff {x : X.toScheme} {f : FF X} :
    f ∈ stalkSubmodule x ↔ f ∈ stalkSubring x :=
  Iff.rfl

theorem mem_stalkSubmodule {x : X.toScheme} {f : FF X} :
    f ∈ stalkSubmodule x ↔ ∃ t : X.toScheme.presheaf.stalk x, algebraMap _ (FF X) t = f := by
  rw [mem_stalkSubmodule_iff]
  exact RingHom.mem_range

/-- The value at `x` of a product of two functions in the stalk at `x` is the product of the values. -/
theorem valueAt_mul {x : X.toScheme} {a b : FF X} (ha : a ∈ stalkSubring x)
    (hb : b ∈ stalkSubring x) : valueAt x (a * b) = valueAt x a * valueAt x b := by
  obtain ⟨s, rfl⟩ := RingHom.mem_range.mp ha
  obtain ⟨t, rfl⟩ := RingHom.mem_range.mp hb
  rw [← map_mul, valueAt_algebraMap, valueAt_algebraMap, valueAt_algebraMap, map_mul]

/-- The value at `x` of the constant `c` is `c`. -/
theorem valueAt_algebraMap_const (x : X.toScheme) (c : k) :
    valueAt x (algebraMap k (FF X) c) = algebraMap k (X.toScheme.residueField x) c := by
  rw [← algebraMap_germ_toΓ x c, valueAt_algebraMap]
  exact residue_germ_toΓ x c

/-- The value at `x`, as a `k`-linear map from the stalk at `x` to the residue field `κ(x)`. -/
def valueAtₗ (x : X.toScheme) : stalkSubmodule x →ₗ[k] X.toScheme.residueField x where
  toFun f := valueAt x f.1
  map_add' f₁ f₂ := by
    obtain ⟨t₁, h₁⟩ := mem_stalkSubmodule.mp f₁.2
    obtain ⟨t₂, h₂⟩ := mem_stalkSubmodule.mp f₂.2
    have h : (f₁ + f₂).1 = algebraMap _ (FF X) (t₁ + t₂) := by
      rw [map_add, h₁, h₂, Submodule.coe_add]
    show valueAt x (f₁ + f₂).1 = valueAt x f₁.1 + valueAt x f₂.1
    rw [h, ← h₁, ← h₂, valueAt_algebraMap, valueAt_algebraMap, valueAt_algebraMap, map_add]
  map_smul' c f := by
    obtain ⟨t, h⟩ := mem_stalkSubmodule.mp f.2
    have h' : (c • f).1 = algebraMap _ (FF X)
        ((X.toScheme.presheaf.germ ⊤ x trivial).hom (X.toΓ c) * t) := by
      rw [map_mul, algebraMap_germ_toΓ, h, Submodule.coe_smul, Algebra.smul_def]
    show valueAt x (c • f).1 = c • valueAt x f.1
    rw [h', ← h, Algebra.smul_def, valueAt_algebraMap, valueAt_algebraMap, map_mul,
      residue_germ_toΓ]

/-! ## The order at a prime divisor and the residue field -/

/-- The image of a unit of the stalk at a prime divisor has order zero there. -/
private theorem ordAt_algebraMap_of_isUnit {x : X.toScheme} (hx : coheight x = 1)
    {a : X.toScheme.presheaf.stalk x} (ha : IsUnit a) :
    ordAt (algebraMap (X.toScheme.presheaf.stalk x) (FF X) a) ⟨x, hx⟩ = 0 := by
  obtain ⟨u, rfl⟩ := ha
  have h1 : algebraMap _ (FF X) (u : X.toScheme.presheaf.stalk x) *
      algebraMap _ (FF X) (↑u⁻¹ : X.toScheme.presheaf.stalk x) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have h0 := left_ne_zero_of_mul_eq_one h1
  have h0' := right_ne_zero_of_mul_eq_one h1
  have e := ordAt_mul_of_ne_zero h0 h0' ⟨x, hx⟩
  rw [h1] at e
  -- The order of `1` is zero.
  have e1 : ordAt ((1 : FF X) * 1) ⟨x, hx⟩ = ordAt (1 : FF X) ⟨x, hx⟩ + ordAt (1 : FF X) ⟨x, hx⟩ :=
    ordAt_mul_of_ne_zero one_ne_zero one_ne_zero _
  have e2 : ordAt ((1 : FF X) * 1) ⟨x, hx⟩ = ordAt (1 : FF X) ⟨x, hx⟩ :=
    congrArg (fun f => ordAt f ⟨x, hx⟩) (mul_one 1)
  have a1 := (mem_stalkSubring_iff ⟨x, hx⟩ h0).mp (RingHom.mem_range.mpr ⟨_, rfl⟩)
  have a2 := (mem_stalkSubring_iff ⟨x, hx⟩ h0').mp (RingHom.mem_range.mpr ⟨_, rfl⟩)
  omega

/-- A nonzero element `t` of the stalk at a prime divisor is a unit if and only if its order there is zero. -/
theorem isUnit_iff_ordAt_eq_zero {x : X.toScheme} (hx : coheight x = 1)
    {t : X.toScheme.presheaf.stalk x} (ht : t ≠ 0) :
    IsUnit t ↔ ordAt (algebraMap _ (FF X) t) ⟨x, hx⟩ = 0 := by
  refine ⟨ordAt_algebraMap_of_isUnit hx, fun h => ?_⟩
  have hf : algebraMap _ (FF X) t ≠ 0 := (map_ne_zero_iff _ (injective_algebraMap_stalk x)).mpr ht
  have hi : 0 ≤ ordAt (algebraMap _ (FF X) t)⁻¹ ⟨x, hx⟩ := by
    have := ordAt_inv hf ⟨x, hx⟩
    omega
  obtain ⟨b, hb⟩ : ∃ b : X.toScheme.presheaf.stalk x,
      algebraMap _ (FF X) b = (algebraMap _ (FF X) t)⁻¹ :=
    RingHom.mem_range.mp ((mem_stalkSubring_iff ⟨x, hx⟩ (inv_ne_zero hf)).mpr hi)
  have htb : t * b = 1 := injective_algebraMap_stalk x (by
    rw [map_mul, hb, mul_inv_cancel₀ hf, map_one])
  exact IsUnit.of_mul_eq_one b htb

/-- A nonzero element `t` of the stalk at a prime divisor has class zero in the residue field if and only if it vanishes there: its order is at least one. -/
theorem residue_eq_zero_iff_one_le_ordAt {x : X.toScheme} (hx : coheight x = 1)
    {t : X.toScheme.presheaf.stalk x} (ht : t ≠ 0) :
    (X.toScheme.residue x).hom t = 0 ↔ 1 ≤ ordAt (algebraMap _ (FF X) t) ⟨x, hx⟩ := by
  have hf : algebraMap _ (FF X) t ≠ 0 := (map_ne_zero_iff _ (injective_algebraMap_stalk x)).mpr ht
  have h0 : 0 ≤ ordAt (algebraMap _ (FF X) t) ⟨x, hx⟩ :=
    (mem_stalkSubring_iff ⟨x, hx⟩ hf).mp (RingHom.mem_range.mpr ⟨t, rfl⟩)
  have key : (X.toScheme.residue x).hom t ≠ 0 ↔ IsUnit t :=
    IsLocalRing.residue_ne_zero_iff_isUnit t
  rw [isUnit_iff_ordAt_eq_zero hx ht] at key
  constructor
  · intro h
    by_contra h'
    exact key.mpr (by omega) h
  · intro h
    by_contra h'
    have := key.mp h'
    omega

/-! ## The restriction map -/

/-- Let `g` be a nonzero rational function with `ord_x g = -D(x)` at the prime divisor `x`. For each section `φ` of `D`, the function `φ g⁻¹` is in the stalk at `x`. -/
theorem mul_inv_mem_stalkSubmodule {x : X.toScheme} (hx : coheight x = 1) {D : Divisor ℤ X}
    {g : FF X} (hg : g ≠ 0) (hDg : D ⟨x, hx⟩ + ordAt g ⟨x, hx⟩ = 0) {φ : FF X}
    (hφ : φ ∈ sections D) : φ * g⁻¹ ∈ stalkSubmodule x := by
  rw [mem_stalkSubmodule_iff]
  by_cases h0 : φ = 0
  · rw [h0, zero_mul]
    exact (stalkSubring x).zero_mem
  have hφ' := (mem_sections_iff.mp hφ).resolve_left h0
  refine (mem_stalkSubring_iff ⟨x, hx⟩ (mul_ne_zero h0 (inv_ne_zero hg))).mpr ?_
  rw [ordAt_mul_of_ne_zero h0 (inv_ne_zero hg) ⟨x, hx⟩, ordAt_inv hg ⟨x, hx⟩]
  have := hφ' ⟨x, hx⟩
  omega

/-- The restriction map to the prime divisor `x`. Let `g` be a nonzero rational function with `ord_x g = -D(x)`. The map sends a section `φ` of `D` to the value of `φ g⁻¹` at `x`. It is the map `H⁰(𝒪(D)) → H⁰(𝒪_E(D))` of the exact sequence `0 → 𝒪(D - E) → 𝒪(D) → 𝒪_E(D) → 0`, where `E` is the closure of `x`. -/
def restrictSections (x : X.toScheme) (hx : coheight x = 1) (D : Divisor ℤ X) {g : FF X}
    (hg : g ≠ 0) (hDg : D ⟨x, hx⟩ + ordAt g ⟨x, hx⟩ = 0) :
    sections D →ₗ[k] X.toScheme.residueField x :=
  (valueAtₗ x).comp (LinearMap.codRestrict (stalkSubmodule x)
    ((LinearMap.mulRight k g⁻¹).comp (sections D).subtype)
    fun φ => mul_inv_mem_stalkSubmodule hx hg hDg φ.2)

theorem restrictSections_apply {x : X.toScheme} (hx : coheight x = 1) {D : Divisor ℤ X}
    {g : FF X} (hg : g ≠ 0) (hDg : D ⟨x, hx⟩ + ordAt g ⟨x, hx⟩ = 0) (φ : sections D) :
    restrictSections x hx D hg hDg φ = valueAt x (φ.1 * g⁻¹) :=
  rfl

/-- The kernel of the restriction map to the prime divisor `x` is the space of sections of `D - x`. -/
theorem ker_restrictSections {x : X.toScheme} (hx : coheight x = 1) {D : Divisor ℤ X}
    {g : FF X} (hg : g ≠ 0) (hDg : D ⟨x, hx⟩ + ordAt g ⟨x, hx⟩ = 0) :
    LinearMap.ker (restrictSections x hx D hg hDg) =
      (sections (D - Finsupp.single ⟨x, hx⟩ 1)).comap (sections D).subtype := by
  ext φ
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, restrictSections_apply]
  obtain ⟨t, ht⟩ := mem_stalkSubmodule.mp (mul_inv_mem_stalkSubmodule hx hg hDg φ.2)
  rw [← ht, valueAt_algebraMap]
  by_cases h0 : (φ : FF X) = 0
  · have h : t = 0 := injective_algebraMap_stalk x (by rw [ht, h0, zero_mul, map_zero])
    rw [h, map_zero, h0]
    exact iff_of_true rfl (Submodule.zero_mem _)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at ht
    exact mul_ne_zero h0 (inv_ne_zero hg) ht.symm
  have hφ := (mem_sections_iff.mp φ.2).resolve_left h0
  rw [residue_eq_zero_iff_one_le_ordAt hx ht0, ht,
    ordAt_mul_of_ne_zero h0 (inv_ne_zero hg) ⟨x, hx⟩, ordAt_inv hg ⟨x, hx⟩, mem_sections_iff]
  constructor
  · intro h1
    refine Or.inr fun P => ?_
    rw [Finsupp.sub_apply]
    by_cases hP : P = ⟨x, hx⟩
    · subst hP
      have hs : Finsupp.single (α := PrimeDivisor X) ⟨x, hx⟩ (1 : ℤ) ⟨x, hx⟩ = 1 :=
        Finsupp.single_eq_same
      omega
    · rw [Finsupp.single_eq_of_ne hP]
      have := hφ P
      omega
  · rintro (h | h)
    · exact absurd h h0
    have := h ⟨x, hx⟩
    have hsub : (D - Finsupp.single (α := PrimeDivisor X) ⟨x, hx⟩ 1 : Divisor ℤ X) ⟨x, hx⟩ =
        D ⟨x, hx⟩ - Finsupp.single (α := PrimeDivisor X) ⟨x, hx⟩ 1 ⟨x, hx⟩ :=
      Finsupp.sub_apply ..
    have hs : Finsupp.single (α := PrimeDivisor X) ⟨x, hx⟩ (1 : ℤ) ⟨x, hx⟩ = 1 :=
      Finsupp.single_eq_same
    omega

/-- The divisor `D - P` is at most `D`. -/
theorem sub_single_le (D : Divisor ℤ X) (P : PrimeDivisor X) : D - Finsupp.single P 1 ≤ D :=
  Finsupp.le_def.mpr fun Q => by
    rw [Finsupp.sub_apply]
    by_cases hQ : Q = P
    · rw [hQ, Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne hQ]
      omega

/-! ## The bound on a rational curve -/

/-- The prime divisor of a curve `E` on a surface: the generic point of `E` has coheight one. -/
def Curve.toPrimeDivisor (hX : X.dim = 2) (E : Curve X) : PrimeDivisor X :=
  ⟨E.1, (NormalVariety.coheight_eq_one_iff_height_eq_one hX).mpr E.2⟩

/-- The local form of `MinimalModel.restrictSections_mem_rrSpace`. Let `E` be a curve of a surface, and let `D` be a divisor. Let `g`, `e` and the local equations be the data of an intersection number of `D` and `E`. Let `φ` be a rational function with `D + div φ ≥ 0` at the prime divisors that meet the closure of `E`, such that `φ g⁻¹` is in the stalk at `E`. Then the value of `φ g⁻¹` on `E` is in the Riemann-Roch space `L(e)` of `E`. The proof uses the Hartogs property at the centre of each place. -/
theorem valueAt_mul_inv_mem_rrSpace {E : Curve X} {D : Divisor ℤ X} {g : FF X} (hg : g ≠ 0)
    {e : Place E → ℤ}
    (hloc : ∀ w : Place E, ∃ p : X.toScheme, ∃ h : E.1 ⤳ p, IsPlaceCentre w p h ∧
      ∃ U : X.toScheme.Opens, p ∈ U ∧ ∃ s : X.toScheme.presheaf.stalk E.1, IsUnit s ∧
        (∀ Q : PrimeDivisor X, Q.1 ∈ U → D Q + ordAt g Q = ordAt (algebraMap _ (FF X) s) Q) ∧
        w.1 (X.toScheme.residue E.1 |>.hom s) = exp (-(e w)))
    {φ : FF X} (hφ : φ = 0 ∨ ∀ Q : PrimeDivisor X, (∃ z, E.1 ⤳ z ∧ Q.1 ⤳ z) →
      0 ≤ D Q + ordAt φ Q)
    (hφg : φ * g⁻¹ ∈ stalkSubring E.1) : valueAt E.1 (φ * g⁻¹) ∈ E.rrSpace e := by
  rw [Curve.mem_rrSpace]
  intro w
  obtain ⟨t, ht⟩ := RingHom.mem_range.mp hφg
  rw [← ht, valueAt_algebraMap]
  by_cases ht0 : t = 0
  · rw [ht0, map_zero, map_zero]
    exact zero_le
  have hφ0 : φ ≠ 0 := fun h =>
    ht0 (injective_algebraMap_stalk E.1 (by rw [ht, h, zero_mul, map_zero]))
  have hφ := hφ.resolve_left hφ0
  obtain ⟨p, h, hc, U, hpU, s, hs, hD, hw⟩ := hloc w
  have hs0 : algebraMap _ (FF X) s ≠ 0 := (hs.map (algebraMap _ (FF X))).ne_zero
  -- The function `φ g⁻¹ s` has no pole along the prime divisors through `p`.
  obtain ⟨σ, hσ⟩ := exists_algebraMap_stalk_eq_of_ordAt_nonneg (X := X) p
    (f := algebraMap _ (FF X) (t * s)) fun Q hQ => by
      rw [map_mul, ht, ordAt_mul_of_ne_zero (mul_ne_zero hφ0 (inv_ne_zero hg)) hs0,
        ordAt_mul_of_ne_zero hφ0 (inv_ne_zero hg), ordAt_inv hg,
        ← hD Q (hQ.mem_open U.isOpen hpU)]
      have := hφ Q ⟨p, h, hQ⟩
      omega
  have hst : (X.toScheme.presheaf.stalkSpecializes h).hom σ = t * s :=
    injective_algebraMap_stalk E.1 ((algebraMap_stalkSpecializes h σ).trans hσ)
  have h1 : w.1 ((X.toScheme.residue E.1).hom
      ((X.toScheme.presheaf.stalkSpecializes h).hom σ)) ≤ 1 := hc.1 σ
  rw [hst, map_mul, map_mul, hw] at h1
  calc w.1 ((X.toScheme.residue E.1).hom t)
      = w.1 ((X.toScheme.residue E.1).hom t) * exp (-(e w)) * exp (e w) := by
        rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    _ ≤ 1 * exp (e w) := mul_le_mul_left h1 _
    _ = exp (e w) := one_mul _

/-- Let `E` be a curve of a surface, and let `D` be a divisor. Let `g`, `e` and the local equations be the data of an intersection number of `D` and `E`. Then the restriction map sends each section of `D` into the Riemann-Roch space `L(e)` of `E`. -/
theorem restrictSections_mem_rrSpace {E : Curve X} (hP : coheight E.1 = 1) {D : Divisor ℤ X}
    {g : FF X} (hg : g ≠ 0) (hDg : D ⟨E.1, hP⟩ + ordAt g ⟨E.1, hP⟩ = 0) {e : Place E → ℤ}
    (hloc : ∀ w : Place E, ∃ p : X.toScheme, ∃ h : E.1 ⤳ p, IsPlaceCentre w p h ∧
      ∃ U : X.toScheme.Opens, p ∈ U ∧ ∃ s : X.toScheme.presheaf.stalk E.1, IsUnit s ∧
        (∀ Q : PrimeDivisor X, Q.1 ∈ U → D Q + ordAt g Q = ordAt (algebraMap _ (FF X) s) Q) ∧
        w.1 (X.toScheme.residue E.1 |>.hom s) = exp (-(e w)))
    (φ : sections D) : restrictSections E.1 hP D hg hDg φ ∈ E.rrSpace e :=
  valueAt_mul_inv_mem_rrSpace hg hloc
    ((mem_sections_iff.mp φ.2).imp id fun h Q _ => h Q)
    (mul_inv_mem_stalkSubmodule hP hg hDg φ.2)

section AlgClosed

variable [IsAlgClosed k] [CharZero k]

/-- Let `k` be algebraically closed of characteristic zero. A rational curve has a place. -/
theorem Curve.IsRational.nonempty_place {E : Curve X} (hE : E.IsRational) : Nonempty (Place E) := by
  obtain ⟨hess, htr, t, ht⟩ := hE.essFiniteType_and_trdeg
  have := hess
  obtain ⟨w, hw1, hw2, -, -⟩ := Valuation.exists_lt_one_of_transcendental htr ht
  exact ⟨⟨w, hw1, hw2⟩⟩

/-- Let `X` be a surface over an algebraically closed field `k` of characteristic zero. Let `E` be a rational curve on `X`, and let `D` be a divisor with intersection number `d = D · E`. There is a `k`-linear map `ψ` from the sections of `D` to the function field of `E`. Its kernel is the space of sections of `D - E`, and its image has dimension at most `d + 1`. This is the restriction map `H⁰(𝒪(D)) → H⁰(𝒪_E(D))` of Hartshorne, Algebraic Geometry, proof of Theorem V.1.6, with Riemann's inequality on `E ≅ ℙ¹`. -/
theorem exists_restriction (hX : X.dim = 2) {E : Curve X} (hE : E.IsRational) {D : Divisor ℤ X}
    {d : ℤ} (hd : IsIntersectionNumber D E d) :
    ∃ ψ : sections D →ₗ[k] X.toScheme.residueField E.1,
      LinearMap.ker ψ =
          (sections (D - Finsupp.single (E.toPrimeDivisor hX) 1)).comap (sections D).subtype ∧
        Module.finrank k (LinearMap.range ψ) ≤ (d + 1).toNat := by
  have hP : coheight E.1 = 1 := (NormalVariety.coheight_eq_one_iff_height_eq_one hX).mpr E.2
  obtain ⟨g, hg, e, hfin, rfl, hloc⟩ := hd
  obtain ⟨w₀⟩ := hE.nonempty_place
  -- The function `g` has order `-D(E)` along `E`, because the local equation is a unit at `E`.
  have hDg : D ⟨E.1, hP⟩ + ordAt g ⟨E.1, hP⟩ = 0 := by
    obtain ⟨p, h, -, U, hpU, s, hs, hD, -⟩ := hloc w₀
    rw [hD ⟨E.1, hP⟩ (h.mem_open U.isOpen hpU)]
    exact ordAt_algebraMap_of_isUnit hP hs
  refine ⟨restrictSections E.1 hP D hg hDg, ker_restrictSections hP hg hDg, ?_⟩
  have hrange : LinearMap.range (restrictSections E.1 hP D hg hDg) ≤ E.rrSpace e := by
    intro y hy
    obtain ⟨φ, rfl⟩ := LinearMap.mem_range.mp hy
    exact restrictSections_mem_rrSpace hP hg hDg hloc φ
  obtain ⟨hfd, hle⟩ := hE.finrank_rrSpace_le hfin
  have := hfd
  rw [hE.finsum_mul_degree]
  exact (Submodule.finrank_mono hrange).trans hle

/-- Let `X` be a surface over an algebraically closed field `k` of characteristic zero. Let `E` be a rational curve on `X`, and let `D` be a divisor with intersection number `d = D · E`. Then `dim H⁰(D) / H⁰(D - E) ≤ d + 1`. This is Hartshorne, Algebraic Geometry, proof of Theorem V.1.6, with Riemann's inequality on `E ≅ ℙ¹`. -/
theorem finrank_sections_quotient_le (hX : X.dim = 2) {E : Curve X} (hE : E.IsRational)
    {D : Divisor ℤ X} {d : ℤ} (hd : IsIntersectionNumber D E d) :
    Module.finrank k (sections D ⧸
        (sections (D - Finsupp.single (E.toPrimeDivisor hX) 1)).comap (sections D).subtype) ≤
      (d + 1).toNat := by
  obtain ⟨ψ, hker, hle⟩ := exists_restriction hX hE hd
  rw [← hker, (LinearMap.quotKerEquivRange ψ).finrank_eq]
  exact hle

/-- Let `X` be a surface over an algebraically closed field `k` of characteristic zero. Let `E` be a rational curve on `X`, and let `D` be a divisor with intersection number `d = D · E`, such that `H⁰(D)` has finite dimension. Then `h⁰(D) ≤ h⁰(D - E) + d + 1`. -/
theorem h0_le_h0_sub_add (hX : X.dim = 2) {E : Curve X} (hE : E.IsRational) {D : Divisor ℤ X}
    {d : ℤ} (hd : IsIntersectionNumber D E d) [FiniteDimensional k (sections D)] :
    h0 D ≤ h0 (D - Finsupp.single (E.toPrimeDivisor hX) 1) + (d + 1).toNat := by
  obtain ⟨ψ, hker, hle⟩ := exists_restriction hX hE hd
  have hsum := LinearMap.finrank_range_add_finrank_ker ψ
  have hle' := sections_mono (sub_single_le D (E.toPrimeDivisor hX))
  rw [hker, (Submodule.comapSubtypeEquivOfLe hle').finrank_eq] at hsum
  unfold h0
  omega

/-- Let `X` be a surface over an algebraically closed field `k` of characteristic zero. Let `E` be a rational curve on `X`, and let `D` be a divisor with a negative intersection number `D · E`, such that `H⁰(D)` has finite dimension. Then each section of `D` vanishes along `E`: `h⁰(D - E) = h⁰(D)`. -/
theorem h0_sub_eq_of_neg (hX : X.dim = 2) {E : Curve X} (hE : E.IsRational) {D : Divisor ℤ X}
    {d : ℤ} (hd : IsIntersectionNumber D E d) (hd0 : d < 0) [FiniteDimensional k (sections D)] :
    h0 (D - Finsupp.single (E.toPrimeDivisor hX) 1) = h0 D := by
  have h1 := h0_le_h0_sub_add hX hE hd
  have h2 := h0_mono (sub_single_le D (E.toPrimeDivisor hX))
  omega

end AlgClosed

end MinimalModel
