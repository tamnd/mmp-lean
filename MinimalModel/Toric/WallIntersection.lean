/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.WallCurve
import MinimalModel.Toric.IntersectionNumber
import MinimalModel.Toric.CartierDivisor
import MinimalModel.Toric.ClassGroup
import MinimalModel.ForMathlib.FundamentalIdentity

/-!
# The intersection number of a divisor and the curve of a wall

The second part of step D3 of milestone S6. Let `σ` and `σ'` be two maximal cones of a fan `Σ` that
meet in a wall `τ = σ ∩ σ'`, let `u` be the generator of the ray of `σ'` that is not in `σ`, and let
`C = V(τ)` be the curve of the wall (`MinimalModel/Toric/WallCurve.lean`). Its function field is
`k(t)` for the image `t` of the character `χ^{m₀}` of a generator `m₀` of the lattice `τ^⊥ ∩ M`.

Let `D` be a torus-invariant Cartier divisor of the fan, with local data `m_σ` and `m_σ'`. Then
`m_σ - m_σ' = c m₀` for an integer `c`, and the intersection number `D · C` is `-c`
(`Fan.IsWallPair.isIntersectionNumber_wallCurve`). The wall degree of `D` is `q` times it, for the
positive integer `q = -⟨m₀, u⟩`, which depends only on the wall. For smooth cones `q = 1`, and this is
Cox, Little and Schenck, Proposition 6.4.4.

The proof follows the definition of `IsIntersectionNumber`. Move `D` by the divisor of `χ^{m_σ}`.

* A place `w` of `C` with `w t ≤ 1` has its centre in the chart `U_σ`: the valuation is at most one on
  each value of `k[S_σ]`, since the values are the polynomials in `t`
  (`Fan.exists_isPlaceCentre_chart`). On `U_σ` the moved divisor is `0`, with the local equation `1`.
* A place `w` with `w t > 1` has its centre in the chart `U_σ'`, by the same argument with `t⁻¹`, the
  image of `χ^{-m₀}`. On `U_σ'` the moved divisor is the divisor of `χ^{c m₀}`, with the local
  equation `t^c`, of order `-c log (w t)` at `w`.
* The sum of the orders `log (w t)` over the poles of `t` is `[k(t) : k(t)] = 1`
  (`Valuation.finsum_pole_eq_finrank`).

A general fact on schemes: a place of a curve that is at most one on the sections of an affine open
set `U` around the curve has a centre in `U` (`MinimalModel.exists_isPlaceCentre_of_isAffineOpen`).

## Main results

* `MinimalModel.Toric.Fan.IsWallPair.isIntersectionNumber_wallCurve`: the intersection number of a
  Cartier divisor `D` with the curve of a wall, and the wall degree of `D` is a fixed positive
  multiple of it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AddMonoidAlgebra Order WithZero

namespace MinimalModel

variable {k : Type u} [Field k] {X : NormalVariety k}

attribute [local instance] NormalVariety.residueFieldAlgebra

/-- **A place has a centre in an affine open set** around the curve on whose sections it is at most
one. The valuation is less than one on a prime ideal `P` of the sections, and the point of `U` with
the prime `P` is a centre. -/
theorem exists_isPlaceCentre_of_isAffineOpen {C : Curve X} (w : Place C) {U : X.toScheme.Opens}
    (hU : IsAffineOpen U) (hx : C.1 ∈ U)
    (hv : ∀ b, w.1 (X.toScheme.residue C.1 (X.toScheme.presheaf.germ U C.1 hx b)) ≤ 1) :
    ∃ p ∈ U, ∃ h : C.1 ⤳ p, IsPlaceCentre w p h := by
  let φ : Γ(X.toScheme, U) →+* X.toScheme.residueField C.1 :=
    (X.toScheme.residue C.1).hom.comp (X.toScheme.presheaf.germ U C.1 hx).hom
  have hφ1 : ∀ b, w.1 (φ b) ≤ 1 := hv
  let P : Ideal Γ(X.toScheme, U) :=
    { carrier := {b | w.1 (φ b) < 1}
      add_mem' := fun {a b} ha hb => by
        change w.1 (φ (a + b)) < 1
        rw [map_add]
        exact lt_of_le_of_lt (w.1.map_add _ _) (max_lt ha hb)
      zero_mem' := by
        change w.1 (φ 0) < 1
        rw [map_zero, map_zero]
        exact zero_lt_one
      smul_mem' := fun a b hb => by
        change w.1 (φ (a * b)) < 1
        rw [map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hφ1 a)) hb }
  have hmem : ∀ b, b ∈ P ↔ w.1 (φ b) < 1 := fun _ => Iff.rfl
  have hP : P.IsPrime := by
    refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
    · have h1 := (hmem 1).mp ((Ideal.eq_top_iff_one P).mp h)
      rw [map_one, map_one] at h1
      exact lt_irrefl _ h1
    · rw [hmem, map_mul, map_mul] at hab
      rw [hmem, hmem]
      by_contra hne
      rw [not_or, not_lt, not_lt] at hne
      rw [le_antisymm (hφ1 a) hne.1, le_antisymm (hφ1 b) hne.2, one_mul] at hab
      exact lt_irrefl _ hab
  let y : PrimeSpectrum Γ(X.toScheme, U) := ⟨P, hP⟩
  have hpU : hU.fromSpec y ∈ (U : Set X.toScheme) := by
    rw [← hU.range_fromSpec]
    exact Set.mem_range_self y
  have hle : (hU.primeIdealOf ⟨C.1, hx⟩).asIdeal ≤ P := by
    intro b hb
    let _ : Algebra Γ(X.toScheme, U) (X.toScheme.presheaf.stalk C.1) :=
      TopCat.Presheaf.algebra_section_stalk X.toScheme.presheaf ⟨C.1, hx⟩
    have : IsLocalization.AtPrime (X.toScheme.presheaf.stalk C.1)
        (hU.primeIdealOf ⟨C.1, hx⟩).asIdeal :=
      hU.isLocalization_stalk ⟨C.1, hx⟩
    have hm := (IsLocalization.AtPrime.to_map_mem_maximal_iff (X.toScheme.presheaf.stalk C.1)
      (hU.primeIdealOf ⟨C.1, hx⟩).asIdeal b).mpr hb
    have h0 : X.toScheme.residue C.1 (X.toScheme.presheaf.germ U C.1 hx b) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr hm
    rw [hmem]
    change w.1 (X.toScheme.residue C.1 (X.toScheme.presheaf.germ U C.1 hx b)) < 1
    rw [h0, map_zero]
    exact zero_lt_one
  have hspec : C.1 ⤳ hU.fromSpec y := by
    have h1 : hU.primeIdealOf ⟨C.1, hx⟩ ⤳ y := (PrimeSpectrum.le_iff_specializes _ _).mp hle
    have h2 := h1.map hU.fromSpec.continuous
    rwa [hU.fromSpec_primeIdealOf] at h2
  refine ⟨hU.fromSpec y, hpU, hspec, ?_⟩
  let _ : Algebra Γ(X.toScheme, U) (X.toScheme.presheaf.stalk (hU.fromSpec y)) :=
    TopCat.Presheaf.algebra_section_stalk X.toScheme.presheaf ⟨_, hpU⟩
  have hloc : IsLocalization.AtPrime (X.toScheme.presheaf.stalk (hU.fromSpec y)) y.asIdeal :=
    hU.isLocalization_stalk' y hpU
  let ψ := (X.toScheme.presheaf.stalkSpecializes hspec ≫ X.toScheme.residue C.1).hom
  have hψ : ∀ b, ψ (algebraMap Γ(X.toScheme, U) _ b) = φ b := fun b => by
    change X.toScheme.residue C.1 (X.toScheme.presheaf.stalkSpecializes hspec
      (X.toScheme.presheaf.germ U (hU.fromSpec y) hpU b)) = _
    rw [TopCat.Presheaf.germ_stalkSpecializes_apply]
    rfl
  have hfrac : ∀ s, ∃ a b, ¬ w.1 (φ b) < 1 ∧ w.1 (ψ s) = w.1 (φ a) ∧
      s * algebraMap Γ(X.toScheme, U) _ b = algebraMap Γ(X.toScheme, U) _ a := fun s => by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj y.asIdeal.primeCompl s
    have hb : ¬ w.1 (φ b) < 1 := b.2
    refine ⟨a, b, hb, ?_, hab⟩
    have h := congrArg (fun z => w.1 (ψ z)) hab
    simp only [map_mul, hψ] at h
    rwa [le_antisymm (hφ1 b) (not_lt.mp hb), mul_one] at h
  constructor
  · intro s
    obtain ⟨a, b, -, h, -⟩ := hfrac s
    change w.1 (ψ s) ≤ 1
    rw [h]
    exact hφ1 a
  · intro s hs
    obtain ⟨a, b, -, h, hab⟩ := hfrac s
    have ha : algebraMap Γ(X.toScheme, U) _ a ∈
        IsLocalRing.maximalIdeal (X.toScheme.presheaf.stalk (hU.fromSpec y)) := by
      rw [← hab]
      exact Ideal.mul_mem_right _ _ hs
    have ha' : a ∈ y.asIdeal :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ y.asIdeal a).mp ha
    change w.1 (ψ s) < 1
    rw [h]
    exact ha'

namespace Toric

variable {n : ℕ}

/-- Let `σ` span `N_ℝ`, and let the lattice points of `τ^⊥` be the multiples of a nonzero point `m₁`
of `S_σ`. Then the lattice points of `τ^⊥` in `S_σ` are the multiples `N • m₁` with `N ≥ 0`. -/
theorem exists_nat_of_isPerp {σ τ : PointedCone ℝ (NR n)}
    (hspan : Submodule.span ℝ (σ : Set (NR n)) = ⊤) {m₁ : Fin n → ℤ} (hm₁ : m₁ ∈ dualMonoid σ)
    (hne : m₁ ≠ 0) (hgen : ∀ m, IsPerp τ m → ∃ j : ℤ, m = j • m₁) :
    ∀ m ∈ dualMonoid σ, IsPerp τ m → ∃ N : ℕ, m = N • m₁ := by
  intro m hm hp
  obtain ⟨j, rfl⟩ := hgen m hp
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le (nonneg_of_zsmul_mem_dualMonoid hspan hm₁ hne hm)
  exact ⟨N, natCast_zsmul m₁ N⟩

namespace Fan

variable (k : Type u) [Field k] (F : Fan n) (hF : F.cones.Nonempty)

attribute [local instance] NormalVariety.residueFieldAlgebra

/-! ## Characters and charts -/

/-- The character of `0` is `1`. -/
private theorem character_zero_eq_one : F.character k hF 0 = 1 := by
  have h : (single ⟨0, mem_dualMonoid_bot 0⟩ 1 :
      AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))) = 1 := rfl
  rw [← F.torusFun_single k hF 0, h, map_one]

/-- The character of a multiple `c • m` is the power `(χ^m)^c`. -/
theorem character_zsmul (c : ℤ) (m : Fin n → ℤ) :
    F.character k hF (c • m) = F.character k hF m ^ c := by
  have hne := F.character_ne_zero k hF m
  have hneg : F.character k hF (-m) = (F.character k hF m)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← F.character_add k hF, neg_add_cancel, character_zero_eq_one]
  induction c with
  | zero => rw [zero_smul, character_zero_eq_one, zpow_zero]
  | succ i ih => rw [add_smul, one_smul, F.character_add k hF, ih, zpow_add_one₀ hne]
  | pred i ih =>
    rw [sub_smul, one_smul, sub_eq_add_neg, F.character_add k hF, ih, hneg, zpow_sub_one₀ hne]

/-- An element `χ^m` of `k[S_σ]`, as a rational function on `X_Σ` through the stalk at the point of
`U_σ` with the prime `I_τ`, is the character `χ^m`. -/
theorem algebraMap_chartStalkHom_single (σ : F.Cone) {τ : PointedCone ℝ (NR n)} (hτ : τ ≤ σ.1)
    (m : dualMonoid σ.1) :
    algebraMap ((F.toNormalVariety k hF).toScheme.presheaf.stalk (F.chartPoint k hF σ hτ))
      (FF (F.toNormalVariety k hF)) (F.chartStalkHom k hF σ hτ (single m 1)) =
      F.character k hF m := by
  rw [algebraMap_chartStalkHom, dualMonoidMap_single]
  rfl

/-- The point of `U_σ` with the prime `I_τ` is in the image of the chart `U_σ`. -/
theorem chartPoint_mem_opensRange (σ : F.Cone) {τ : PointedCone ℝ (NR n)} (hτ : τ ≤ σ.1) :
    F.chartPoint k hF σ hτ ∈ (F.toricChart k σ).opensRange :=
  ⟨orbitPoint k hτ, rfl⟩

/-- For cones `τ ≤ σ` of the fan, the point of `U_σ` with the prime `I_τ` is the point of `U_τ` with
the prime `I_τ`. -/
theorem chartPoint_eq_of_le {σ τ : F.Cone} (h : τ.1 ≤ σ.1) :
    F.chartPoint k hF σ h = F.chartPoint k hF τ le_rfl := by
  unfold chartPoint
  rw [← F.affineToricMap_toricChart k h, Scheme.Hom.comp_apply]
  refine congrArg (fun z => F.toricChart k σ z) (PrimeSpectrum.ext ?_)
  show orbitIdeal k h = (orbitIdeal k (le_refl τ.1)).comap (dualMonoidMap k h)
  rw [comap_orbitIdeal]

/-- The germ at the point of `U_σ` with the prime `I_τ` of a section of `X_Σ` over the image of the
chart `U_σ` is the image of an element of `k[S_σ]`. -/
theorem exists_germ_eq_chartStalkHom (σ : F.Cone) {τ : PointedCone ℝ (NR n)} (hτ : τ ≤ σ.1)
    (b : Γ((F.toNormalVariety k hF).toScheme, (F.toricChart k σ).opensRange)) :
    ∃ a, (F.toNormalVariety k hF).toScheme.presheaf.germ (F.toricChart k σ).opensRange
      (F.chartPoint k hF σ hτ) (F.chartPoint_mem_opensRange k hF σ hτ) b =
        F.chartStalkHom k hF σ hτ a := by
  let X := (F.toNormalVariety k hF).toScheme
  let Y := affineToric k σ.1
  let f : Y ⟶ X := F.toricChart k σ
  let y : Y := orbitPoint k hτ
  have : IsOpenImmersion f := F.isOpenImmersion_toricChart k σ
  have hle : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ f.opensRange := (Scheme.Hom.preimage_opensRange f).ge
  let b' : Γ(X, f.opensRange) := b
  let z := Y.presheaf.map (homOfLE hle).op (f.app f.opensRange b')
  have h1 : (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k (dualMonoid σ.1)))).inv
      ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k (dualMonoid σ.1)))).hom z) = z :=
    Iso.hom_inv_id_apply _ _
  have h2 : f.stalkMap y (X.presheaf.germ f.opensRange (f y)
      (Scheme.Hom.mem_opensRange.mpr ⟨y, rfl⟩) b') =
      Y.presheaf.germ ⊤ y _root_.trivial z := by
    rw [Scheme.Hom.germ_stalkMap_apply]
    exact (Y.presheaf.germ_res_apply (homOfLE hle) y _root_.trivial _).symm
  refine ⟨(Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k (dualMonoid σ.1)))).hom z, ?_⟩
  change _ = (stalkRingEquivOfIsOpenImmersion f y).symm (Y.presheaf.germ ⊤ y _root_.trivial
    ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k (dualMonoid σ.1)))).inv
      ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k (dualMonoid σ.1)))).hom z)))
  refine Eq.symm ((RingEquiv.symm_apply_eq _).mpr ?_)
  refine (congrArg _ h1).trans ?_
  exact h2.symm

/-- **The centre of a place in a chart.** Let `C` be the curve of `X_Σ` at the point of `U_σ` with
the prime `I_τ`, and let the lattice points of `τ^⊥` in `S_σ` be the multiples `N • m₁`. Let `w` be
a place of `C` with `w(χ^{m₁}) ≤ 1`. Then `w` has a centre in the chart `U_σ`: it is at most one on
each value of `k[S_σ]`. -/
theorem exists_isPlaceCentre_chart (σ : F.Cone) {τ : PointedCone ℝ (NR n)} (hτ : τ ≤ σ.1)
    {C : Curve (F.toNormalVariety k hF)} (e : F.chartPoint k hF σ hτ = C.1) (w : Place C)
    {m₁ : Fin n → ℤ} (hm₁ : m₁ ∈ dualMonoid σ.1)
    (hgen : ∀ m ∈ dualMonoid σ.1, IsPerp τ m → ∃ N : ℕ, m = N • m₁)
    {u : (F.toNormalVariety k hF).toScheme.presheaf.stalk C.1}
    (hu : algebraMap _ (FF (F.toNormalVariety k hF)) u = F.character k hF m₁)
    (hwu : w.1 ((F.toNormalVariety k hF).toScheme.residue C.1 u) ≤ 1) :
    ∃ p ∈ (F.toricChart k σ).opensRange, ∃ h : C.1 ⤳ p, IsPlaceCentre w p h := by
  obtain ⟨c, hc⟩ := C
  subst e
  have hu' : F.chartStalkHom k hF σ hτ (single ⟨m₁, hm₁⟩ 1) = u :=
    IsFractionRing.injective _ (FF (F.toNormalVariety k hF))
      ((F.algebraMap_chartStalkHom_single k hF σ hτ _).trans hu.symm)
  have hχ : w.1 (F.chartResidue k hF σ hτ (single ⟨m₁, hm₁⟩ 1)) ≤ 1 := by
    change w.1 ((F.toNormalVariety k hF).toScheme.residue _ (F.chartStalkHom k hF σ hτ _)) ≤ 1
    rw [hu']
    exact hwu
  have hle : ∀ a, w.1 (F.chartResidue k hF σ hτ a) ≤ 1 := by
    intro a
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero]; exact zero_le
    | add a b ha hb => rw [map_add]; exact (w.1.map_add _ _).trans (max_le ha hb)
    | single m c =>
      by_cases hm : IsPerp τ (m : Fin n → ℤ)
      · obtain ⟨N, hN⟩ := hgen m m.2 hm
        have hmN : m = N • (⟨m₁, hm₁⟩ : dualMonoid σ.1) :=
          Subtype.ext (by rw [AddSubmonoidClass.coe_nsmul]; exact hN)
        have hs : single m c = c • (single (⟨m₁, hm₁⟩ : dualMonoid σ.1) (1 : k)) ^ N := by
          rw [hmN, single_pow, one_pow, smul_single, smul_eq_mul, mul_one]
        rw [hs, Algebra.smul_def, map_mul, map_pow, F.chartResidue_algebraMap k hF σ hτ, map_mul,
          map_pow]
        refine mul_le_one' ?_ (pow_le_one₀ zero_le hχ)
        by_cases hc0 : c = 0
        · rw [hc0, map_zero, map_zero]
          exact zero_le
        · exact (w.2.1 c hc0).le
      · have h0 : single m c ∈ RingHom.ker (F.chartResidue k hF σ hτ) := by
          rw [F.ker_chartResidue k hF σ hτ]
          exact (single_mem_orbitIdeal_iff k hτ m c).mpr (Or.inr hm)
        rw [RingHom.mem_ker.mp h0, map_zero]
        exact zero_le
  have : IsOpenImmersion (F.toricChart k σ) := F.isOpenImmersion_toricChart k σ
  have : IsAffine (affineToric k σ.1) := inferInstanceAs (IsAffine (Spec _))
  exact exists_isPlaceCentre_of_isAffineOpen w (isAffineOpen_opensRange (F.toricChart k σ))
    (F.chartPoint_mem_opensRange k hF σ hτ) fun b => by
      obtain ⟨a, ha⟩ := F.exists_germ_eq_chartStalkHom k hF σ hτ b
      exact (congrArg (fun z => w.1 ((F.toNormalVariety k hF).toScheme.residue
        (F.chartPoint k hF σ hτ) z)) ha).trans_le (hle a)

/-! ## The intersection number -/

variable {F} {hF} {σ σ' : PointedCone ℝ (NR n)}

variable (hF) in
/-- **The intersection number of a Cartier divisor and the curve of a wall** (Cox, Little and
Schenck, Proposition 6.4.4). Let `σ` and `σ'` be two maximal cones that meet in a wall, with wall
data `W`. There is a positive integer `q` such that for each torus-invariant Cartier divisor `D` the
intersection number `d = D · V(σ ∩ σ')` exists and the wall degree of `D` is `q d`. Here
`q = -⟨m₀, u⟩` for a generator `m₀` of the lattice of the wall, and `q = 1` when `σ'` is smooth. -/
theorem IsWallPair.isIntersectionNumber_wallCurve [IsAlgClosed k] [CharZero k]
    (hw : F.IsWallPair σ σ') (W : F.WallData σ σ') :
    ∃ q : ℤ, 0 < q ∧ ∀ D : F.TDivisor ℤ, F.IsCartier D → ∃ d : ℤ,
      IsIntersectionNumber (F.toDivisor k hF D) (hw.wallCurve k hF ⟨W⟩) d ∧
        W.degree (TDivisor.toReal F D) = (q : ℝ) * d := by
  classical
  obtain ⟨m₀, hm₀σ, hm₀σ', hm₀p, hm₀u, hgen⟩ := hw.exists_wallCharacter W
  refine ⟨-(m₀ ⬝ᵥ F.generator W.ray), by omega, fun D hD => ?_⟩
  have hσ : σ ∈ F.cones := hw.isMaximalCone_left.mem
  have hσ' : σ' ∈ F.cones := hw.isMaximalCone_right.mem
  have hw' : F.IsWallPair σ' σ :=
    ⟨hw.2.1, hw.1, hw.2.2.1.symm, by rw [inf_comm]; exact hw.2.2.2⟩
  have hm₀ne : m₀ ≠ 0 := by
    rintro rfl
    simp at hm₀u
  obtain ⟨mσ, hmσ⟩ := hD σ hσ
  obtain ⟨mσ', hmσ'⟩ := hD σ' hσ'
  have hmσ₁ : ∀ ρ : F.Ray, ρ.1 ≤ σ → mσ ⬝ᵥ F.generator ρ = -D ρ := hmσ
  have hmσ₁' : ∀ ρ : F.Ray, ρ.1 ≤ σ' → mσ' ⬝ᵥ F.generator ρ = -D ρ := hmσ'
  -- `m_σ - m_σ'` is in the lattice of the wall, so it is a multiple `c m₀`.
  have hμ : IsPerp (σ ⊓ σ') (mσ - mσ') := fun v hv => by
    rw [F.eq_hull_generator (F.inf_mem hσ hσ')] at hv
    refine (pairing_eq_dotProduct _ v).symm.trans ((eq_of_mem_hull (m' := 0)
      (fun x hx => ?_) hv).trans (LinearMap.zero_apply v))
    obtain ⟨ρ, hρ, rfl⟩ := hx
    rw [pairing_toNR, LinearMap.zero_apply, sub_dotProduct, hmσ₁ ρ (hρ.trans inf_le_left),
      hmσ₁' ρ (hρ.trans inf_le_right), sub_self, Int.cast_zero]
  obtain ⟨c, hc⟩ := hgen _ hμ
  -- The curve `C`, and the function `t` on it.
  let X := F.toNormalVariety k hF
  let C := hw.wallCurve k hF ⟨W⟩
  have hC := hw.wallCurve_isRational k hF ⟨W⟩
  obtain ⟨hess, htr, -⟩ := hC.essFiniteType_and_trdeg
  obtain ⟨ht, hpoly⟩ := hw.transcendental_chartResidue k hF W hm₀σ hm₀p hm₀u hgen
  let s₀ : X.toScheme.presheaf.stalk C.1 :=
    F.chartStalkHom k hF hw.cone inf_le_left (single ⟨m₀, hm₀σ⟩ 1)
  let t : X.toScheme.residueField C.1 := X.toScheme.residue C.1 s₀
  have ht0 : t ≠ 0 := by
    intro h
    apply ht
    change IsAlgebraic k t
    rw [h]
    exact isAlgebraic_zero
  have hs₀ : IsUnit s₀ := (IsLocalRing.residue_ne_zero_iff_isUnit s₀).mp ht0
  have hs₀alg : algebraMap _ (FF X) s₀ = F.character k hF m₀ :=
    F.algebraMap_chartStalkHom_single k hF hw.cone inf_le_left _
  -- The orders of the local equations.
  let e : Place C → ℤ := fun w => if 1 < w.1 t then -c * log (w.1 t) else 0
  have he : ∀ w, e w = -c * (if 1 < w.1 t then log (w.1 t) else 0) := fun w => by
    simp only [e]
    split_ifs <;> simp
  refine ⟨-c, ⟨F.character k hF mσ, F.character_ne_zero k hF mσ, e, ?_, ?_, fun w => ?_⟩, ?_⟩
  · refine (hC.finite_support_log ht0).subset fun w hw h0 => hw ?_
    have h0' : log (w.1 t) = 0 := h0
    rw [he]
    simp [h0']
  · have hsum : ∑ᶠ w : Place C, e w =
        -c * ∑ᶠ w : Place C, (if 1 < w.1 t then log (w.1 t) else 0) := by
      rw [mul_finsum]
      exact finsum_congr he
    have h1 : ∑ᶠ w : Place C, (if 1 < w.1 t then log (w.1 t) else 0) = 1 := by
      have := hess
      have h := Valuation.finsum_pole_eq_finrank htr ht
      have h2 : Module.finrank (IntermediateField.adjoin k {t})
          (X.toScheme.residueField C.1) = 1 :=
        IntermediateField.finrank_eq_one_iff_eq_top.mpr (hw.adjoin_eq_top k hF hpoly)
      refine h.trans ?_
      exact (congrArg Nat.cast h2).trans Nat.cast_one
    rw [hC.finsum_mul_degree, hsum, h1, mul_one]
  · by_cases hlt : 1 < w.1 t
    · -- The centre is in the chart `U_σ'`.
      have hτ' : σ ⊓ σ' ≤ σ' := inf_le_right
      let τc : F.Cone := ⟨σ ⊓ σ', F.inf_mem hσ hσ'⟩
      have e' : F.chartPoint k hF hw'.cone hτ' = C.1 :=
        (F.chartPoint_eq_of_le k hF (σ := hw'.cone) (τ := τc) hτ').trans
          (F.chartPoint_eq_of_le k hF (σ := hw.cone) (τ := τc) inf_le_left).symm
      have hu : algebraMap _ (FF X) (↑(hs₀.unit ^ (-1 : ℤ)) : X.toScheme.presheaf.stalk C.1) =
          F.character k hF (-m₀) := by
        rw [map_val_units_zpow, IsUnit.unit_spec, hs₀alg, ← F.character_zsmul k hF,
          neg_one_zsmul]
      have hwu : w.1 (X.toScheme.residue C.1 ↑(hs₀.unit ^ (-1 : ℤ))) ≤ 1 := by
        rw [map_val_units_zpow, map_zpow₀, IsUnit.unit_spec, zpow_neg_one]
        exact inv_le_one_of_one_le₀ hlt.le
      have hgen' : ∀ m ∈ dualMonoid σ', IsPerp (σ ⊓ σ') m → ∃ N : ℕ, m = N • (-m₀) :=
        exists_nat_of_isPerp hw'.span_eq_top hm₀σ' (neg_ne_zero.mpr hm₀ne) fun m hm => by
          obtain ⟨j, rfl⟩ := hgen m hm
          exact ⟨-j, (neg_smul_neg j m₀).symm⟩
      obtain ⟨p, hpU, h, hcent⟩ :=
        F.exists_isPlaceCentre_chart k hF hw'.cone hτ' e' w hm₀σ' hgen' hu hwu
      refine ⟨p, h, hcent, (F.toricChart k hw'.cone).opensRange, hpU, ↑(hs₀.unit ^ c),
        Units.isUnit _, fun Q hQ => ?_, ?_⟩
      · have hdiv := (F.isDivOn_toDivisor_of_dotProduct_eq k hF D hw'.cone (-mσ') fun ρ hρ => by
          rw [neg_dotProduct, hmσ₁' ρ hρ, neg_neg]).2 Q hQ
        rw [hdiv, ← ordAt_mul (F.character_ne_zero k hF _) (F.character_ne_zero k hF _),
          ← F.character_add k hF, map_val_units_zpow, IsUnit.unit_spec, hs₀alg,
          ← F.character_zsmul k hF, ← hc, neg_add_eq_sub]
      · have hew : e w = -c * log (w.1 t) := by simp [e, hlt]
        rw [map_val_units_zpow, map_zpow₀, IsUnit.unit_spec, hew, neg_mul, neg_neg,
          ← smul_eq_mul, exp_zsmul, exp_log (zero_lt_one.trans hlt).ne']
    · -- The centre is in the chart `U_σ`.
      have hwu : w.1 (X.toScheme.residue C.1 s₀) ≤ 1 := not_lt.mp hlt
      obtain ⟨p, hpU, h, hcent⟩ := F.exists_isPlaceCentre_chart k hF hw.cone inf_le_left rfl w
        hm₀σ (exists_nat_of_isPerp hw.span_eq_top hm₀σ hm₀ne hgen) hs₀alg hwu
      refine ⟨p, h, hcent, (F.toricChart k hw.cone).opensRange, hpU, 1, isUnit_one,
        fun Q hQ => ?_, ?_⟩
      · have hdiv := (F.isDivOn_toDivisor_of_dotProduct_eq k hF D hw.cone (-mσ) fun ρ hρ => by
          rw [neg_dotProduct, hmσ₁ ρ hρ, neg_neg]).2 Q hQ
        rw [hdiv, ← ordAt_mul (F.character_ne_zero k hF _) (F.character_ne_zero k hF _),
          ← F.character_add k hF, neg_add_cancel, character_zero_eq_one, map_one]
      · have hew : e w = 0 := by simp [e, hlt]
        rw [hew, map_one, map_one, neg_zero, exp_zero]
  · -- The wall degree.
    have h1 : mσ ⬝ᵥ F.generator W.ray - mσ' ⬝ᵥ F.generator W.ray =
        c * (m₀ ⬝ᵥ F.generator W.ray) := by
      rw [← sub_dotProduct, hc, smul_dotProduct, smul_eq_mul]
    have h2 := hmσ₁' W.ray W.ray_le
    rw [W.degree_eq (m := pairing mσ) fun ρ hρ => by
      rw [pairing_toNR, TDivisor.toReal_apply, hmσ₁ ρ hρ, Int.cast_neg],
      TDivisor.toReal_apply, pairing_toNR]
    have h3 : D W.ray + mσ ⬝ᵥ F.generator W.ray = -(m₀ ⬝ᵥ F.generator W.ray) * -c := by
      linear_combination h1 + h2
    exact_mod_cast h3

end Fan

end Toric

end MinimalModel
