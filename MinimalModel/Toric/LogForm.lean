/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.ClassGroup
import MinimalModel.ForMathlib.DerivationFractionField

/-!
# The log form of a toric variety

The first part of step E1 of milestone S6. Let `X_Σ` be the toric variety of a fan `Σ` in `ℝⁿ`, and let `e₁, ..., eₙ` be the standard basis of the lattice `M = ℤⁿ`. This file makes the top form `ω = dχ^{e₁} / χ^{e₁} ∧ ... ∧ dχ^{eₙ} / χ^{eₙ}` of `X_Σ`. The next file `MinimalModel/Toric/Canonical.lean` shows that the divisor of `ω` is `-Σ D_ρ` (Cox, Little and Schenck, Theorem 8.2.3).

* For `u ∈ ℤⁿ`, the map `χ^m ↦ ⟨m, u⟩ χ^m` is a derivation of the ring `k[S_σ]` of each cone `σ` (`MinimalModel.Toric.weightDeriv`). It commutes with the maps `k[S_σ] → k[S_τ]` for `τ ≤ σ` (`MinimalModel.Toric.weightDeriv_dualMonoidMap`).
* The function field `k(X_Σ)` is the fraction field of the ring `k[M]` of the torus (`MinimalModel.Toric.Fan.isFractionRing_torusFun`). So the derivation of `k[M]` extends to a derivation `∂ᵤ` of `k(X_Σ)` with `∂ᵤ χ^m = ⟨m, u⟩ χ^m` (`MinimalModel.Toric.Fan.logDeriv_character`).
* A family `δ₁, ..., δₙ` of derivations of `k(X)` gives a linear map from the top forms of `X` to `k(X)`. It sends `da₁ ∧ ... ∧ daₙ` to the determinant of the matrix `δⱼ(aᵢ)` (`MinimalModel.formCoeff`). If each `δⱼ` keeps a subring `O`, then this map sends the forms that are regular over `O` into `O` (`MinimalModel.formCoeff_mem`).
* For lattice points `m₁, ..., mₙ`, the form `dχ^{m₁} / χ^{m₁} ∧ ... ∧ dχ^{mₙ} / χ^{mₙ}` goes to the determinant of the integer matrix `⟨mᵢ, uⱼ⟩` under the map of the derivations `∂_{u₁}, ..., ∂_{uₙ}` (`MinimalModel.Toric.Fan.formCoeff_logWedge`).
* The log form `ω` goes to `1` under the map of `∂_{e₁}, ..., ∂_{eₙ}` (`MinimalModel.Toric.Fan.logCoeff_smul_logForm`). So `ω ≠ 0` (`MinimalModel.Toric.Fan.logForm_ne_zero`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AddMonoidAlgebra

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The coefficient map of a family of derivations -/

section FormCoeff

variable {X : NormalVariety k}

/-- The linear map from the top forms of `X` to `k(X)` given by a family `δ₁, ..., δₙ` of derivations of `k(X)`, where `n = dim X`. It sends `da₁ ∧ ... ∧ daₙ` to the determinant of the matrix `δⱼ(aᵢ)`. -/
def formCoeff (δ : Fin X.dim → Derivation k (FF X) (FF X)) : TopForm X →ₗ[FF X] FF X :=
  exteriorPower.alternatingMapLinearEquiv
    (Matrix.detRowAlternating.compLinearMap
      (LinearMap.pi fun l => (δ l).liftKaehlerDifferential))

/-- The value of the coefficient map on a wedge product of one-forms. -/
theorem formCoeff_ιMulti (δ : Fin X.dim → Derivation k (FF X) (FF X))
    (w : Fin X.dim → KaehlerDifferential k (FF X)) :
    formCoeff δ (exteriorPower.ιMulti (FF X) X.dim w) =
      Matrix.det (Matrix.of fun r l => (δ l).liftKaehlerDifferential (w r)) := by
  rw [formCoeff, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- The coefficient map sends `da₁ ∧ ... ∧ daₙ` to the determinant of the matrix `δⱼ(aᵢ)`. -/
theorem formCoeff_ιMulti_D (δ : Fin X.dim → Derivation k (FF X) (FF X)) (a : Fin X.dim → FF X) :
    formCoeff δ (exteriorPower.ιMulti (FF X) X.dim fun i => KaehlerDifferential.D k (FF X) (a i)) =
      Matrix.det (Matrix.of fun r l => δ l (a r)) := by
  rw [formCoeff_ιMulti]
  simp only [Derivation.liftKaehlerDifferential_comp_D]

/-- Let each derivation `δⱼ` send a subring `O` of `k(X)` into `O`. Then the coefficient map sends the forms that are regular over `O` into `O`. -/
theorem formCoeff_mem (δ : Fin X.dim → Derivation k (FF X) (FF X)) {O : Subring (FF X)}
    (hδ : ∀ l, ∀ a ∈ O, δ l a ∈ O) {ω : TopForm X} (hω : ω ∈ formLattice O) :
    formCoeff δ ω ∈ O := by
  have hle : formLattice O ≤ O.toAddSubgroup.comap (formCoeff δ).toAddMonoidHom := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro ω ⟨c, hc, a, ha, rfl⟩
    change formCoeff δ (c • _) ∈ O
    rw [map_smul, formCoeff_ιMulti_D, smul_eq_mul, Matrix.det_apply]
    refine Subring.mul_mem _ hc (Subring.sum_mem _ fun σ _ => ?_)
    rw [Units.smul_def]
    exact zsmul_mem (Subring.prod_mem _ fun i _ => hδ _ _ (ha _)) _
  exact hle hω

end FormCoeff

namespace Toric

variable {n : ℕ}

/-! ## The weight derivations of `k[S_σ]` -/

section Weight

variable (k) in
/-- The `k`-linear map `χ^m ↦ ⟨m, u⟩ χ^m` of the ring `k[S_σ]` of a cone `σ`, for `u ∈ ℤⁿ`. -/
def weightLinear (σ : PointedCone ℝ (NR n)) (u : Fin n → ℤ) :
    AddMonoidAlgebra k (dualMonoid σ) →ₗ[k] AddMonoidAlgebra k (dualMonoid σ) :=
  (AddMonoidAlgebra.basis (dualMonoid σ) k).constr k fun m =>
    single m ((((m : Fin n → ℤ) ⬝ᵥ u : ℤ) : k))

theorem weightLinear_single (σ : PointedCone ℝ (NR n)) (u : Fin n → ℤ) (m : dualMonoid σ)
    (c : k) :
    weightLinear k σ u (single m c) = single m ((((m : Fin n → ℤ) ⬝ᵥ u : ℤ) : k) * c) := by
  have h : (single m c : AddMonoidAlgebra k (dualMonoid σ)) =
      c • AddMonoidAlgebra.basis (dualMonoid σ) k m := by
    rw [AddMonoidAlgebra.basis_apply, AddMonoidAlgebra.smul_single', mul_one]
  rw [h, map_smul, weightLinear, Module.Basis.constr_basis, AddMonoidAlgebra.smul_single',
    mul_comm c]

/-- The map `χ^m ↦ ⟨m, u⟩ χ^m` follows the Leibniz rule. -/
theorem weightLinear_mul (σ : PointedCone ℝ (NR n)) (u : Fin n → ℤ)
    (a b : AddMonoidAlgebra k (dualMonoid σ)) :
    weightLinear k σ u (a * b) = a * weightLinear k σ u b + b * weightLinear k σ u a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp only [zero_mul, map_zero, mul_zero, add_zero]
  | add a a' ha ha' =>
    simp only [add_mul, map_add, ha, ha']
    ring
  | single m c =>
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp only [mul_zero, map_zero, zero_mul, add_zero]
    | add b b' hb hb' =>
      simp only [mul_add, map_add, hb, hb']
      ring
    | single m' c' =>
      simp only [single_mul_single, weightLinear_single]
      rw [add_comm m' m, ← AddMonoidAlgebra.single_add, AddSubmonoid.coe_add, add_dotProduct,
        Int.cast_add]
      congr 1
      ring

variable (k) in
/-- **The weight derivation of `k[S_σ]`.** For `u ∈ ℤⁿ`, the map `χ^m ↦ ⟨m, u⟩ χ^m` is a derivation of `k[S_σ]` over `k`. It is the derivation of the action of the one-parameter subgroup `λ^u` of the torus on `U_σ` (Cox, Little and Schenck, Section 8.2). -/
def weightDeriv (σ : PointedCone ℝ (NR n)) (u : Fin n → ℤ) :
    Derivation k (AddMonoidAlgebra k (dualMonoid σ)) (AddMonoidAlgebra k (dualMonoid σ)) :=
  Derivation.mk' (weightLinear k σ u) fun a b => by
    rw [smul_eq_mul, smul_eq_mul]
    exact weightLinear_mul σ u a b

/-- The weight derivation sends `χ^m` to `⟨m, u⟩ χ^m`. -/
theorem weightDeriv_single (σ : PointedCone ℝ (NR n)) (u : Fin n → ℤ) (m : dualMonoid σ)
    (c : k) :
    weightDeriv k σ u (single m c) = single m ((((m : Fin n → ℤ) ⬝ᵥ u : ℤ) : k) * c) :=
  weightLinear_single σ u m c

/-- The weight derivations commute with the maps `k[S_σ] → k[S_τ]` for cones `τ ≤ σ`. -/
theorem weightDeriv_dualMonoidMap {σ τ : PointedCone ℝ (NR n)} (h : τ ≤ σ) (u : Fin n → ℤ)
    (a : AddMonoidAlgebra k (dualMonoid σ)) :
    weightDeriv k τ u (dualMonoidMap k h a) = dualMonoidMap k h (weightDeriv k σ u a) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single m c =>
    simp only [dualMonoidMap_single, weightDeriv_single, AddSubmonoid.coe_inclusion]

end Weight

/-! ## The derivations of the function field -/

namespace Fan

variable (k) (F : Fan n) (hF : F.cones.Nonempty)

/-- The function field `k(X_Σ)` is a `k[M]`-algebra, by the map `k[M] → k(X_Σ)` of the torus chart. -/
instance algebraTorusFun :
    Algebra (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))))
      (FF (F.toNormalVariety k hF)) :=
  (F.torusFun k hF).toAlgebra

theorem algebraMap_torusFun :
    algebraMap (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))))
      (FF (F.toNormalVariety k hF)) = F.torusFun k hF :=
  rfl

/-- **The function field of `X_Σ` is the fraction field of `k[M]`.** The torus chart `T_N = Spec k[M]` is an open immersion into `X_Σ`, so it gives an isomorphism of function fields. -/
instance isFractionRing_torusFun :
    IsFractionRing (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))))
      (FF (F.toNormalVariety k hF)) := by
  have := F.isIntegral_toricVariety k hF
  letI : Algebra (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))))
      (affineToric k (⊥ : PointedCone ℝ (NR n))).functionField := (torusFF k).toAlgebra
  have h : IsFractionRing (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))))
      (affineToric k (⊥ : PointedCone ℝ (NR n))).functionField := by
    have : IsDomain (CommRingCat.of
        (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))))) :=
      inferInstanceAs (IsDomain (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))))
    exact functionField_isFractionRing_of_affine
      (CommRingCat.of (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))))
  exact (IsLocalization.isLocalization_iff_of_ringEquiv
    (nonZeroDivisors (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))))
    (functionFieldEquivOfIsOpenImmersion (F.toricChart k (F.torusCone hF))).symm).mp h

/-- The map `k[M] → k(X_Σ)` is a map of `k`-algebras: the constant `c ∈ k` of `k[M]` goes to the constant `c` of `k(X_Σ)`. -/
theorem torusFun_algebraMap (c : k) :
    F.torusFun k hF (algebraMap k (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))) c) =
      algebraMap k (FF (F.toNormalVariety k hF)) c := by
  have := F.isIntegral_toricVariety k hF
  have h1 := functionFieldEquivOfIsOpenImmersion_germ_top (F.toricChart k (F.torusCone hF))
    ((F.toricVarietyHom k).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))
  have h2 : (F.toricChart k (F.torusCone hF)).appTop ((F.toricVarietyHom k).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) =
      (affineToricHom k (F.torusCone hF).1).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c) := by
    rw [← CommRingCat.comp_apply (F.toricVarietyHom k).appTop
      (F.toricChart k (F.torusCone hF)).appTop, ← Scheme.Hom.comp_appTop,
      toricChart_toricVarietyHom]
  have h3 : (Scheme.ΓSpecIso (CommRingCat.of
      (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))))).inv.hom
        (algebraMap k (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))) c) =
      (affineToricHom k (⊥ : PointedCone ℝ (NR n))).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c) :=
    congrArg (fun f => f.hom c) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
      (algebraMap k (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))))))
  change (functionFieldEquivOfIsOpenImmersion (F.toricChart k (F.torusCone hF))).symm
    (torusFF k (algebraMap k _ c)) = _
  rw [RingEquiv.symm_apply_eq]
  refine Eq.trans ?_ h1.symm
  exact (congrArg (fun s => ((affineToric k (⊥ : PointedCone ℝ (NR n))).presheaf.germ ⊤
    (genericPoint (affineToric k (⊥ : PointedCone ℝ (NR n)))) _root_.trivial).hom s) h3).trans
    (congrArg (fun s => ((affineToric k (⊥ : PointedCone ℝ (NR n))).presheaf.germ ⊤
      (genericPoint (affineToric k (⊥ : PointedCone ℝ (NR n)))) _root_.trivial).hom s) h2.symm)

instance isScalarTower_torusFun :
    IsScalarTower k (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))))
      (FF (F.toNormalVariety k hF)) :=
  IsScalarTower.of_algebraMap_eq fun c => (F.torusFun_algebraMap k hF c).symm

instance formallyEtale_torusFun :
    Algebra.FormallyEtale (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))))
      (FF (F.toNormalVariety k hF)) :=
  Algebra.FormallyEtale.of_isLocalization
    (nonZeroDivisors (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))))

/-- **The derivation `∂ᵤ` of `k(X_Σ)`** for `u ∈ ℤⁿ`. It is the weight derivation of `k[M]`, extended to the fraction field. -/
def logDeriv (u : Fin n → ℤ) :
    Derivation k (FF (F.toNormalVariety k hF)) (FF (F.toNormalVariety k hF)) :=
  (weightDeriv k (⊥ : PointedCone ℝ (NR n)) u).extendOfFormallyEtale

/-- On the image of `k[M]`, the derivation `∂ᵤ` is the weight derivation. -/
theorem logDeriv_torusFun (u : Fin n → ℤ)
    (a : AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))) :
    F.logDeriv k hF u (F.torusFun k hF a) =
      F.torusFun k hF (weightDeriv k (⊥ : PointedCone ℝ (NR n)) u a) :=
  Derivation.extendOfFormallyEtale_algebraMap _ a

/-- **The derivation `∂ᵤ` sends `χ^m` to `⟨m, u⟩ χ^m`.** So `∂ᵤ χ^m / χ^m = ⟨m, u⟩` is a constant. -/
theorem logDeriv_character (u m : Fin n → ℤ) :
    F.logDeriv k hF u (F.character k hF m) =
      ((m ⬝ᵥ u : ℤ) : FF (F.toNormalVariety k hF)) * F.character k hF m := by
  have h : weightDeriv k (⊥ : PointedCone ℝ (NR n)) u (single ⟨m, mem_dualMonoid_bot m⟩ 1) =
      ((m ⬝ᵥ u : ℤ) : k) • single ⟨m, mem_dualMonoid_bot m⟩ (1 : k) := by
    rw [AddMonoidAlgebra.smul_single', mul_one]
    exact (weightDeriv_single _ u _ 1).trans (congrArg _ (mul_one _))
  rw [← F.torusFun_single k hF m, logDeriv_torusFun, h, Algebra.smul_def, map_mul,
    torusFun_algebraMap, map_intCast]

/-! ## The log form -/

/-- The indices of the top forms of `X_Σ` are the elements of `Fin n`. -/
def formIndex : Fin (F.toNormalVariety k hF).dim ≃ Fin n :=
  finCongr (F.toNormalVariety_dim k hF)

/-- The top form `dχ^{m₁} / χ^{m₁} ∧ ... ∧ dχ^{mₙ} / χ^{mₙ}` of `X_Σ`, for a family `m` of lattice points. -/
def logWedge (m : Fin (F.toNormalVariety k hF).dim → Fin n → ℤ) : TopForm (F.toNormalVariety k hF) :=
  exteriorPower.ιMulti (FF (F.toNormalVariety k hF)) (F.toNormalVariety k hF).dim fun i =>
    (F.character k hF (m i))⁻¹ •
      KaehlerDifferential.D k (FF (F.toNormalVariety k hF)) (F.character k hF (m i))

/-- **The coefficient of a log form.** Under the coefficient map of the derivations `∂_{u₁}, ..., ∂_{uₙ}`, the form `dχ^{m₁} / χ^{m₁} ∧ ... ∧ dχ^{mₙ} / χ^{mₙ}` goes to the determinant of the integer matrix `⟨mᵢ, uⱼ⟩`. -/
theorem formCoeff_logWedge (u m : Fin (F.toNormalVariety k hF).dim → Fin n → ℤ) :
    formCoeff (fun l => F.logDeriv k hF (u l)) (F.logWedge k hF m) =
      ((Matrix.of fun r l => m r ⬝ᵥ u l).det : FF (F.toNormalVariety k hF)) := by
  rw [logWedge, formCoeff_ιMulti, Int.cast_det]
  congr 1
  ext r l
  simp only [Matrix.of_apply, Matrix.map_apply, map_smul,
    Derivation.liftKaehlerDifferential_comp_D, logDeriv_character, smul_eq_mul]
  rw [mul_left_comm, inv_mul_cancel₀ (F.character_ne_zero k hF _), mul_one]

/-- **The log form `ω = dχ^{e₁} / χ^{e₁} ∧ ... ∧ dχ^{eₙ} / χ^{eₙ}` of `X_Σ`**, for the standard basis `e₁, ..., eₙ` of `M = ℤⁿ` (Cox, Little and Schenck, Section 8.2). -/
def logForm : TopForm (F.toNormalVariety k hF) :=
  F.logWedge k hF fun i => Pi.single (F.formIndex k hF i) 1

/-- The linear map from the top forms of `X_Σ` to `k(X_Σ)` given by the derivations `∂_{e₁}, ..., ∂_{eₙ}`. It sends `g ω` to `g`. -/
def logCoeff : TopForm (F.toNormalVariety k hF) →ₗ[FF (F.toNormalVariety k hF)]
    FF (F.toNormalVariety k hF) :=
  formCoeff fun l => F.logDeriv k hF (Pi.single (F.formIndex k hF l) 1)

/-- The log form `ω` goes to `1` under the coefficient map of `∂_{e₁}, ..., ∂_{eₙ}`. -/
theorem logCoeff_logForm : F.logCoeff k hF (F.logForm k hF) = 1 := by
  have h1 : (Matrix.of fun r l : Fin (F.toNormalVariety k hF).dim =>
      (Pi.single (F.formIndex k hF r) 1 : Fin n → ℤ) ⬝ᵥ Pi.single (F.formIndex k hF l) 1) = 1 := by
    ext r l
    by_cases h : r = l
    · subst h
      simp [single_dotProduct]
    · simp [single_dotProduct, Pi.single_apply, Matrix.one_apply_ne h,
        (F.formIndex k hF).injective.ne h]
  have h2 := F.formCoeff_logWedge k hF (fun l => Pi.single (F.formIndex k hF l) 1)
    (fun i => Pi.single (F.formIndex k hF i) 1)
  simp only [h1, Matrix.det_one, Int.cast_one] at h2
  exact h2

/-- **The coefficient of `g ω` is `g`.** -/
theorem logCoeff_smul_logForm (g : FF (F.toNormalVariety k hF)) :
    F.logCoeff k hF (g • F.logForm k hF) = g := by
  rw [map_smul, logCoeff_logForm, smul_eq_mul, mul_one]

/-- **The log form is not zero.** -/
theorem logForm_ne_zero : F.logForm k hF ≠ 0 := fun h => by
  have := F.logCoeff_logForm k hF
  rw [h, map_zero] at this
  exact zero_ne_one this

end Fan

end Toric

end MinimalModel
