/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.PlaneChart
import MinimalModel.Fidelity.ProjectiveSpaceCanonical
import MinimalModel.Fidelity.ProjectiveSpacePlaces

/-!
# Charts `𝔸ⁿ ⟶ X` of a normal variety

A chart of a normal variety `X` over `k` is an open immersion `𝔸ⁿ ⟶ X` over `k` (`MinimalModel.SpaceChart`). This file gives the tools of the charts `𝔸² ⟶ X` of `MinimalModel/Fidelity/PlaneChart.lean` for charts of each dimension `n`. The small resolution of the projective quadric cone in `MinimalModel/Fidelity/FlopSpaceChart.lean` uses them with `n = 3`.

* Points: an element of `k(X)` is regular at the point `y` of the chart exactly when its image on the chart is regular at `y` (`MinimalModel.SpaceChart.mem_stalkSubring_hom_iff`). So `X` has the Hartogs property at each point of the chart (`MinimalModel.SpaceChart.isHartogsAt_hom`).
* Prime divisors: a chart keeps the order of rational functions (`MinimalModel.SpaceChart.ordAt_divisor`).
* Germs: let `x` specialize to the point `y` of the chart. Then a polynomial `f` of the chart has a germ at `x` (`MinimalModel.SpaceChart.germ`). Its image in the function field is the rational function `f` of the chart (`MinimalModel.SpaceChart.algebraMap_germ`).
* Places: let `C` be a curve in the range of a chart. The residue field at `C` is essentially of finite type over `k`, and its transcendence degree is at most one, because the point of `C` in the chart has height at most one. So, in characteristic zero, a nonzero function on `C` has finitely many zeros and poles (`MinimalModel.SpaceChart.finite_lt_one`, `MinimalModel.SpaceChart.finite_one_lt`).
* Axes: let `Γ` be the curve of `X` through the axis `Tᵢ = 0` for `i ≠ l` of the chart. The residue of `Tₗ` is a coordinate of `Γ`: it has a single zero, at a place of degree one (`MinimalModel.SpaceChart.exists_place_axis`).
* Forms: let `X` have dimension `n`. The Jacobian determinant of the partial derivatives of the chart gives a linear map from the top forms to `k(X)` that sends `g dT₀ ∧ ... ∧ dTₙ₋₁` to `g`. So the form `g dT₀ ∧ ... ∧ dTₙ₋₁` is regular at a point of the chart exactly when `g` is regular there (`MinimalModel.SpaceChart.smul_form_mem_formLattice_iff`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order MvPolynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k] {n : ℕ}

/-- A chart `𝔸ⁿ ⟶ X` of a normal variety `X` over `k`: an open immersion over `k`. -/
structure SpaceChart (n : ℕ) (X : NormalVariety k) where
  /-- The open immersion. -/
  hom : (affineSpace k n).toScheme ⟶ X.toScheme
  [isOpenImmersion : IsOpenImmersion hom]
  comp_str : hom ≫ X.str = (affineSpace k n).str

attribute [instance] SpaceChart.isOpenImmersion

namespace SpaceChart

variable {X : NormalVariety k} (φ : SpaceChart n X)

/-! ## Rational functions, points and prime divisors -/

section Divisors

/-- The isomorphism of the function field of `X` with the function field of the chart. -/
def equiv : FF X ≃+* FF (affineSpace k n) :=
  functionFieldEquivOfIsOpenImmersion φ.hom

/-- The isomorphism `φ.equiv` is `k`-linear. -/
theorem equiv_algebraMap (c : k) :
    φ.equiv (algebraMap k (FF X) c) = algebraMap k (FF (affineSpace k n)) c :=
  functionFieldEquivOfIsOpenImmersion_algebraMap_of_comp φ.hom φ.comp_str c

/-- The rational function on `X` given by a polynomial `f` of the chart. -/
def fn (f : SpaceRing k n) : FF X :=
  φ.equiv.symm (algebraMap (SpaceRing k n) (FF (affineSpace k n)) f)

/-- The map `φ.fn` is a ring homomorphism. -/
def fnHom : SpaceRing k n →+* FF X :=
  φ.equiv.symm.toRingHom.comp (algebraMap (SpaceRing k n) (FF (affineSpace k n)))

theorem fnHom_apply (f : SpaceRing k n) : φ.fnHom f = φ.fn f :=
  rfl

theorem equiv_fn (f : SpaceRing k n) :
    φ.equiv (φ.fn f) = algebraMap (SpaceRing k n) (FF (affineSpace k n)) f :=
  RingEquiv.apply_symm_apply _ _

theorem fn_C (c : k) : φ.fn (C c) = algebraMap k (FF X) c := by
  rw [fn, RingEquiv.symm_apply_eq, equiv_algebraMap,
    IsScalarTower.algebraMap_apply k (SpaceRing k n) (FF (affineSpace k n))]
  rfl

theorem fn_ne_zero {f : SpaceRing k n} (hf : f ≠ 0) : φ.fn f ≠ 0 := fun h =>
  AffSpace.algebraMap_ne_zero hf (φ.equiv.symm.injective (h.trans (map_zero _).symm))

/-- An element of `k(X)` is regular at the point `y` of the chart exactly when its image on the chart is regular at `y`. -/
theorem mem_stalkSubring_hom_iff (y : (affineSpace k n).toScheme) (g : FF X) :
    g ∈ stalkSubring (φ.hom y) ↔ φ.equiv g ∈ stalkSubring y := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨stalkRingEquivOfIsOpenImmersion φ.hom y s,
      (functionFieldEquivOfIsOpenImmersion_algebraMap φ.hom y s).symm⟩
  · rintro ⟨t, ht⟩
    refine ⟨(stalkRingEquivOfIsOpenImmersion φ.hom y).symm t, ?_⟩
    apply φ.equiv.injective
    refine (functionFieldEquivOfIsOpenImmersion_algebraMap φ.hom y _).trans ?_
    rw [RingEquiv.apply_symm_apply]
    exact ht

/-- The polynomials of the chart are regular at each point of the chart. -/
theorem fn_mem (f : SpaceRing k n) (y : (affineSpace k n).toScheme) :
    φ.fn f ∈ stalkSubring (φ.hom y) := by
  rw [mem_stalkSubring_hom_iff, equiv_fn]
  exact AffSpace.algebraMap_mem_stalkSubring y f

/-- The prime divisor of `X` given by a prime divisor `Q` of the chart. -/
def divisor (Q : PrimeDivisor (affineSpace k n)) : PrimeDivisor X :=
  ⟨φ.hom Q.1, (coheight_isOpenImmersion φ.hom Q.1).trans Q.2⟩

/-- The chart is injective on prime divisors. -/
theorem divisor_injective : Function.Injective φ.divisor := fun a b h => by
  have h' := congrArg Subtype.val h
  exact Subtype.ext (φ.hom.isOpenEmbedding.injective h')

/-- The order of a rational function along `φ.divisor Q` is its order along `Q` on the chart. -/
theorem ordAt_divisor (Q : PrimeDivisor (affineSpace k n)) (g : FF X) :
    ordAt g (φ.divisor Q) = ordAt (φ.equiv g) Q :=
  ordAt_isOpenImmersion (X := X) φ.hom rfl g

/-- The order of `φ.fn f` along `φ.divisor Q` is the order of `f` along `Q`. -/
theorem ordAt_fn_divisor (f : SpaceRing k n) (Q : PrimeDivisor (affineSpace k n)) :
    ordAt (φ.fn f) (φ.divisor Q) =
      ordAt (algebraMap (SpaceRing k n) (FF (affineSpace k n)) f) Q := by
  rw [ordAt_divisor, equiv_fn]

/-- A prime divisor of `X` in the range of the chart comes from a prime divisor of the chart. -/
theorem exists_eq_divisor {P : PrimeDivisor X} (h : P.1 ∈ Set.range φ.hom) :
    ∃ Q : PrimeDivisor (affineSpace k n), P = φ.divisor Q := by
  obtain ⟨y, hy⟩ := h
  have hQ : coheight y = 1 := by
    rw [← coheight_isOpenImmersion φ.hom y]
    exact (congrArg coheight hy).trans P.2
  exact ⟨⟨y, hQ⟩, Subtype.ext hy.symm⟩

/-- An element of `k(X)` is regular at the prime divisor `φ.divisor Q` exactly when its image on the chart is regular at `Q`. -/
theorem mem_stalkSubring_divisor_iff (Q : PrimeDivisor (affineSpace k n)) (g : FF X) :
    g ∈ stalkSubring (φ.divisor Q).1 ↔ φ.equiv g ∈ stalkSubring Q.1 :=
  φ.mem_stalkSubring_hom_iff Q.1 g

/-- The normal variety `X` has the Hartogs property at each point of the chart: a rational function with no pole along the prime divisors through the point is regular there. -/
theorem isHartogsAt_hom (y : (affineSpace k n).toScheme) : IsHartogsAt (φ.hom y) := by
  intro f hf h
  rw [mem_stalkSubring_hom_iff]
  refine AffSpace.isHartogsAt n y _ ((map_ne_zero _).mpr hf) fun Q hQ => ?_
  rw [← ordAt_divisor]
  exact h _ (hQ.map φ.hom.continuous)

end Divisors

/-! ## Germs of the polynomials of a chart -/

section Germs

/-- The germ at `x` of a polynomial `f` of the chart, for a point `x` that specializes to the point `y` of the chart. -/
def germ (y : (affineSpace k n).toScheme) {x : X.toScheme} (h : x ⤳ φ.hom y) :
    SpaceRing k n →+* X.toScheme.presheaf.stalk x :=
  (X.toScheme.presheaf.stalkSpecializes h).hom.comp
    ((stalkRingEquivOfIsOpenImmersion φ.hom y).symm.toRingHom.comp
      (algebraMap (SpaceRing k n) ((affineSpace k n).toScheme.presheaf.stalk y)))

/-- The germ of a polynomial `f` of the chart is the rational function `f` of the chart. -/
theorem algebraMap_germ (y : (affineSpace k n).toScheme) {x : X.toScheme} (h : x ⤳ φ.hom y)
    (f : SpaceRing k n) : algebraMap _ (FF X) (φ.germ y h f) = φ.fn f := by
  rw [fn, RingEquiv.eq_symm_apply]
  refine (congrArg φ.equiv (algebraMap_stalkSpecializes h _)).trans
    ((functionFieldEquivOfIsOpenImmersion_algebraMap φ.hom y _).trans ?_)
  change algebraMap _ _ ((stalkRingEquivOfIsOpenImmersion φ.hom y)
    ((stalkRingEquivOfIsOpenImmersion φ.hom y).symm (algebraMap (SpaceRing k n) _ f))) = _
  rw [RingEquiv.apply_symm_apply, ← IsScalarTower.algebraMap_apply]

/-- The germ of a polynomial that is not in the prime ideal of `y` is a unit. -/
theorem isUnit_germ (y : (affineSpace k n).toScheme) {x : X.toScheme} (h : x ⤳ φ.hom y)
    {f : SpaceRing k n} (hf : f ∉ (AffSpace.toPrime y).asIdeal) : IsUnit (φ.germ y h f) :=
  ((IsLocalization.map_units ((affineSpace k n).toScheme.presheaf.stalk y)
    (⟨f, hf⟩ : (AffSpace.toPrime y).asIdeal.primeCompl)).map
      (stalkRingEquivOfIsOpenImmersion φ.hom y).symm).map
    (X.toScheme.presheaf.stalkSpecializes h).hom

/-- The germ of a constant `c` is the germ of the global section `c`. -/
theorem germ_C (y : (affineSpace k n).toScheme) {x : X.toScheme} (h : x ⤳ φ.hom y) (c : k) :
    φ.germ y h (C c) = X.toScheme.presheaf.germ ⊤ x trivial (X.toΓ c) := by
  have : Nonempty (⊤ : X.toScheme.Opens) := ⟨⟨x, trivial⟩⟩
  refine PlaneChart.algebraMap_stalk_injective x ((φ.algebraMap_germ y h (C c)).trans
    (Eq.trans ?_ (Scheme.algebraMap_germ_eq_germToFunctionField (X := X.toScheme) (U := ⊤)
      (x := x) trivial _).symm))
  exact φ.fn_C c

/-- The residue of the germ of a constant `c` is `c`. -/
theorem residue_germ_C (y : (affineSpace k n).toScheme) {x : X.toScheme} (h : x ⤳ φ.hom y)
    (c : k) : X.toScheme.residue x (φ.germ y h (C c)) = X.toResidueField x c := by
  rw [germ_C]
  rfl

/-- At the point `y` itself, the germ is the image of `f` under the isomorphism of stalks. -/
theorem germ_self (y : (affineSpace k n).toScheme) (h : φ.hom y ⤳ φ.hom y) (f : SpaceRing k n) :
    φ.germ y h f = (stalkRingEquivOfIsOpenImmersion φ.hom y).symm
      (algebraMap (SpaceRing k n) ((affineSpace k n).toScheme.presheaf.stalk y) f) :=
  stalkSpecializes_self_apply h _

/-- Let `x` be the point `y` of the chart. The residue of the germ of `f` at `x` is zero exactly when `f` is in the prime ideal of `y`. -/
theorem residue_germ_eq_zero_iff (y : (affineSpace k n).toScheme) {x : X.toScheme}
    (hx : φ.hom y = x) (f : SpaceRing k n) :
    X.toScheme.residue x (φ.germ y (specializes_of_eq hx.symm) f) = 0 ↔
      f ∈ (AffSpace.toPrime y).asIdeal := by
  refine ⟨fun h0 => ?_, fun hf => ?_⟩
  · by_contra hf
    exact ((φ.isUnit_germ y _ hf).map (X.toScheme.residue x).hom).ne_zero h0
  · subst hx
    rw [germ_self]
    have hm : algebraMap (SpaceRing k n) ((affineSpace k n).toScheme.presheaf.stalk y) f ∈
        IsLocalRing.maximalIdeal _ :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (AffSpace.toPrime y).asIdeal f).mpr hf
    refine (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr
      fun hu => (IsLocalRing.mem_maximalIdeal _).mp hm ?_)
    have := hu.map (stalkRingEquivOfIsOpenImmersion φ.hom y)
    rwa [RingEquiv.apply_symm_apply] at this

/-- Let `x` be the point `y` of the chart. Each element of the residue field at `x` is a quotient of the residues of the germs of two polynomials. -/
theorem exists_residue_germ (y : (affineSpace k n).toScheme) {x : X.toScheme} (hx : φ.hom y = x)
    (z : X.toScheme.residueField x) :
    ∃ a b : SpaceRing k n, X.toScheme.residue x (φ.germ y (specializes_of_eq hx.symm) b) ≠ 0 ∧
      z * X.toScheme.residue x (φ.germ y (specializes_of_eq hx.symm) b) =
        X.toScheme.residue x (φ.germ y (specializes_of_eq hx.symm) a) := by
  subst hx
  let e := stalkRingEquivOfIsOpenImmersion φ.hom y
  obtain ⟨s, rfl⟩ := X.toScheme.residue_surjective (φ.hom y) z
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (AffSpace.toPrime y).asIdeal.primeCompl (e s)
  refine ⟨a, b, ?_, ?_⟩
  · rw [ne_eq, φ.residue_germ_eq_zero_iff y rfl]
    exact b.2
  · rw [germ_self, germ_self, ← map_mul]
    congr 1
    apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    exact hab

/-- The germ of `f` does not depend on the point `y` of the chart. -/
theorem germ_eq {y y' : (affineSpace k n).toScheme} {x : X.toScheme} (h : x ⤳ φ.hom y)
    (h' : x ⤳ φ.hom y') (f : SpaceRing k n) : φ.germ y h f = φ.germ y' h' f :=
  PlaneChart.algebraMap_stalk_injective x (by rw [algebraMap_germ, algebraMap_germ])

/-- Let `p` be a centre of the place `w`, and let `p` be the point `y` of the chart. Then `w` is at most one on the residue of the germ of each polynomial `f` of the chart. -/
theorem le_one_germ {C : Curve X} (w : Place C) {p : X.toScheme} {h : C.1 ⤳ p}
    (hc : IsPlaceCentre w p h) {y : (affineSpace k n).toScheme} (hy : φ.hom y = p)
    (h' : C.1 ⤳ φ.hom y) (f : SpaceRing k n) :
    w.1 (X.toScheme.residue C.1 (φ.germ y h' f)) ≤ 1 := by
  subst hy
  exact hc.1 ((stalkRingEquivOfIsOpenImmersion φ.hom y).symm (algebraMap _ _ f))

/-- Let `p` be a centre of the place `w`, and let `p` be the point `y` of the chart. Then `w` is less than one on the residue of the germ of each polynomial `f` in the prime ideal of `y`. -/
theorem lt_one_germ {C : Curve X} (w : Place C) {p : X.toScheme} {h : C.1 ⤳ p}
    (hc : IsPlaceCentre w p h) {y : (affineSpace k n).toScheme} (hy : φ.hom y = p)
    (h' : C.1 ⤳ φ.hom y) {f : SpaceRing k n} (hf : f ∈ (AffSpace.toPrime y).asIdeal) :
    w.1 (X.toScheme.residue C.1 (φ.germ y h' f)) < 1 := by
  subst hy
  refine hc.2 ((stalkRingEquivOfIsOpenImmersion φ.hom y).symm (algebraMap _ _ f)) ?_
  have hm : algebraMap (SpaceRing k n) ((affineSpace k n).toScheme.presheaf.stalk y) f ∈
      IsLocalRing.maximalIdeal _ :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (AffSpace.toPrime y).asIdeal f).mpr hf
  refine (IsLocalRing.mem_maximalIdeal _).mpr fun hu => (IsLocalRing.mem_maximalIdeal _).mp hm ?_
  have := hu.map (stalkRingEquivOfIsOpenImmersion φ.hom y)
  rwa [RingEquiv.apply_symm_apply] at this

end Germs

/-! ## The residue field at a curve -/

section Residue

/-- Let `x` be the point `y` of the chart. The kernel of the residues at `x` of the germs of the polynomials is the prime ideal of `y`. -/
theorem ker_residue_germ (y : (affineSpace k n).toScheme) {x : X.toScheme} (hx : φ.hom y = x) :
    RingHom.ker ((X.toScheme.residue x).hom.comp (φ.germ y (specializes_of_eq hx.symm))) =
      (AffSpace.toPrime y).asIdeal := by
  ext f
  rw [RingHom.mem_ker]
  exact φ.residue_germ_eq_zero_iff y hx f

/-- Let `C` be a curve of `X` in the range of the chart. The residue field at `C` is a quotient field of `k[T₀, ..., Tₙ₋₁]` modulo a prime `P`: there is a map `ρ` from `k[T₀, ..., Tₙ₋₁]` that extends the map from `k`, such that each element is a quotient `ρ a / ρ b`. The Krull dimension of `k[T₀, ..., Tₙ₋₁] ⧸ P` is at most one, where `P` is the kernel of `ρ`: it is the height of the point of `C` in the chart, and an open immersion does not lower the height. -/
theorem exists_ringHom_residueField (C : Curve X) (hC : C.1 ∈ Set.range φ.hom) :
    ∃ ρ : SpaceRing k n →+* X.toScheme.residueField C.1,
      (∀ a : k, ρ (MvPolynomial.C a) = X.toResidueField C.1 a) ∧
      (∀ z, ∃ a b, ρ b ≠ 0 ∧ z * ρ b = ρ a) ∧
      ringKrullDim (SpaceRing k n ⧸ RingHom.ker ρ) ≤ 1 := by
  obtain ⟨y, hy⟩ := hC
  let ρ : SpaceRing k n →+* X.toScheme.residueField C.1 :=
    (X.toScheme.residue C.1).hom.comp (φ.germ y (specializes_of_eq hy.symm))
  refine ⟨ρ, fun a => φ.residue_germ_C y _ a, fun z => φ.exists_residue_germ y hy z, ?_⟩
  rw [φ.ker_residue_germ y hy, AffSpace.ringKrullDim_quotient_toPrime]
  have h1 : height (φ.hom y) = 1 := by
    rw [hy]
    exact C.2
  have h := (height_le_height_of_isOpenImmersion φ.hom y).trans_eq h1
  exact_mod_cast h

/-- Let `C` be a curve of `X` in the range of the chart. The residue field at `C` is a `k`-algebra that is essentially of finite type, and its transcendence degree over `k` is at most one. -/
theorem essFiniteType_and_trdeg_residueField (C : Curve X) (hC : C.1 ∈ Set.range φ.hom) :
    letI := (X.toResidueField C.1).toAlgebra
    Algebra.EssFiniteType k (X.toScheme.residueField C.1) ∧
      Algebra.trdeg k (X.toScheme.residueField C.1) ≤ 1 := by
  let : Algebra k (X.toScheme.residueField C.1) := (X.toResidueField C.1).toAlgebra
  obtain ⟨ρ, hρ, hs, hdim⟩ := φ.exists_ringHom_residueField C hC
  let ρ' : SpaceRing k n →ₐ[k] X.toScheme.residueField C.1 :=
    { ρ with commutes' := fun a => hρ a }
  obtain ⟨m, hm, hm'⟩ := Algebra.exists_trdeg_eq_and_ringKrullDim_eq ρ' hs
  have h : ((m : ℕ∞) : WithBot ℕ∞) ≤ 1 := hm'.symm.trans_le hdim
  have h1 : m ≤ 1 := by exact_mod_cast h
  refine ⟨Algebra.essFiniteType_of_forall_eq_div ρ' hs, ?_⟩
  rw [hm]
  exact_mod_cast h1

/-- Let `k` have characteristic zero, and let `C` be a curve of `X` in the range of the chart. A nonzero function on `C` has finitely many zeros: there are finitely many places `w` with `w f < 1`. -/
theorem finite_lt_one [CharZero k] {C : Curve X} (hC : C.1 ∈ Set.range φ.hom)
    {f : X.toScheme.residueField C.1} (hf : f ≠ 0) : {w : Place C | w.1 f < 1}.Finite := by
  let : Algebra k (X.toScheme.residueField C.1) := (X.toResidueField C.1).toAlgebra
  obtain ⟨h1, h2⟩ := φ.essFiniteType_and_trdeg_residueField C hC
  exact ((Valuation.finite_lt_one_of_trdeg_le_one h2 hf).preimage
    Subtype.val_injective.injOn).subset fun w hw => ⟨w.2.1, w.2.2, hw⟩

/-- Let `k` have characteristic zero, and let `C` be a curve of `X` in the range of the chart. A nonzero function on `C` has finitely many poles: there are finitely many places `w` with `w f > 1`. -/
theorem finite_one_lt [CharZero k] {C : Curve X} (hC : C.1 ∈ Set.range φ.hom)
    {f : X.toScheme.residueField C.1} (hf : f ≠ 0) : {w : Place C | 1 < w.1 f}.Finite := by
  refine (φ.finite_lt_one hC (inv_ne_zero hf)).subset fun w hw => ?_
  change w.1 f⁻¹ < 1
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ hw

end Residue

/-! ## The axes of a chart -/

section Axis

variable (k n) in
/-- The map `k[T₀, ..., Tₙ₋₁] → k[T]` that sends `Tₗ` to `T` and each other `Tᵢ` to zero: the restriction to the axis `l` of the affine space. -/
def axisMap (l : Fin n) : SpaceRing k n →ₐ[k] Polynomial k :=
  MvPolynomial.aeval fun i => if i = l then Polynomial.X else 0

theorem axisMap_X (l i : Fin n) :
    axisMap k n l (MvPolynomial.X i) = if i = l then Polynomial.X else 0 :=
  MvPolynomial.aeval_X _ _

variable (k n) in
/-- The axis `l` of the affine space: the generic point of the line `Tᵢ = 0` for `i ≠ l`. Its prime is the kernel of `axisMap k n l`. -/
def axisPoint (l : Fin n) : (affineSpace k n).toScheme :=
  (⟨RingHom.ker (axisMap k n l), RingHom.ker_isPrime _⟩ : PrimeSpectrum (SpaceRing k n))

theorem toPrime_axisPoint (l : Fin n) :
    (AffSpace.toPrime (axisPoint k n l)).asIdeal = RingHom.ker (axisMap k n l) :=
  rfl

/-- Let `Γ` be the curve of `X` through the axis `l` of the chart, and let `u` be the residue at `Γ` of the coordinate `Tₗ`. Then `u` is a coordinate of `Γ`: there is a place `w₀` of `Γ` with `w₀ u = exp (-1)`, it has degree one, and it is the only place `w` of `Γ` with `w u < 1`. -/
theorem exists_place_axis {Γ : Curve X} {l : Fin n} (hΓ : Γ.1 = φ.hom (axisPoint k n l)) :
    ∃ w₀ : Place Γ, w₀.1 (X.toScheme.residue Γ.1
        (φ.germ _ (specializes_of_eq hΓ) (MvPolynomial.X l))) = WithZero.exp (-1 : ℤ) ∧
      w₀.degree = 1 ∧ ∀ w : Place Γ, w.1 (X.toScheme.residue Γ.1
        (φ.germ _ (specializes_of_eq hΓ) (MvPolynomial.X l))) < 1 → w = w₀ := by
  let κ := X.toScheme.residueField Γ.1
  let : Algebra k κ := (X.toResidueField Γ.1).toAlgebra
  let y : (affineSpace k n).toScheme := axisPoint k n l
  let hs : Γ.1 ⤳ φ.hom y := specializes_of_eq hΓ
  let ρ : SpaceRing k n →+* κ := (X.toScheme.residue Γ.1).hom.comp (φ.germ y hs)
  let u : κ := ρ (MvPolynomial.X l)
  let π : SpaceRing k n →ₐ[k] Polynomial k := axisMap k n l
  have hπl : π (MvPolynomial.X l) = Polynomial.X := by
    change axisMap k n l _ = _
    simp [axisMap_X]
  have hρ : ∀ f, ρ f = Polynomial.aeval u (π f) := fun f => by
    have h := MvPolynomial.ringHom_ext (f := ρ)
      (g := (Polynomial.aeval u).toRingHom.comp π.toRingHom) (fun c => ?_) (fun i => ?_)
    · exact congrArg (fun g : SpaceRing k n →+* κ => g f) h
    · change X.toScheme.residue Γ.1 (φ.germ y hs (MvPolynomial.C c)) =
        Polynomial.aeval u (π (MvPolynomial.C c))
      have hπC : π (MvPolynomial.C c) = algebraMap k (Polynomial k) c := MvPolynomial.aeval_C _ _
      rw [residue_germ_C, hπC, Polynomial.algebraMap_eq, Polynomial.aeval_C]
      rfl
    · by_cases hi : i = l
      · rw [hi]
        change u = Polynomial.aeval u (π (MvPolynomial.X l))
        rw [hπl, Polynomial.aeval_X]
      · change X.toScheme.residue Γ.1 (φ.germ y hs (MvPolynomial.X i)) =
          Polynomial.aeval u (π (MvPolynomial.X i))
        have h0 : π (MvPolynomial.X i) = 0 := by
          change axisMap k n l _ = _
          simp [axisMap_X, hi]
        rw [h0, map_zero]
        exact (φ.residue_germ_eq_zero_iff y hΓ.symm (MvPolynomial.X i)).mpr
          (show MvPolynomial.X i ∈ RingHom.ker π from RingHom.mem_ker.mpr h0)
  have hπq : ∀ q : Polynomial k,
      π (Polynomial.aeval (MvPolynomial.X l : SpaceRing k n) q) = q := fun q => by
    rw [← Polynomial.aeval_algHom_apply, hπl, Polynomial.aeval_X_left_apply]
  have htrans : ∀ q : Polynomial k, Polynomial.aeval u q = 0 → q = 0 := fun q hq => by
    rw [← hπq q, ← hρ] at hq
    have hm := (φ.residue_germ_eq_zero_iff y hΓ.symm _).mp hq
    rw [← hπq q]
    exact RingHom.mem_ker.mp (show _ ∈ RingHom.ker π from hm)
  have hgen : ∀ z : κ, ∃ p q : Polynomial k,
      Polynomial.aeval u q ≠ 0 ∧ z * Polynomial.aeval u q = Polynomial.aeval u p := fun z => by
    obtain ⟨a, b, hb, hab⟩ := φ.exists_residue_germ y hΓ.symm z
    refine ⟨π a, π b, ?_, ?_⟩
    · rw [← hρ]
      exact hb
    · rw [← hρ, ← hρ]
      exact hab
  have hu0 : u ≠ 0 := fun h => Polynomial.X_ne_zero (htrans Polynomial.X (by
    rw [Polynomial.aeval_X]
    exact h))
  obtain ⟨v, hv1, hv2⟩ := Valuation.exists_eq_exp_neg_one htrans hgen
  have hexp : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  let w₀ : Place Γ := ⟨v, hv1, u, hv2⟩
  refine ⟨w₀, hv2, Place.degree_eq_one w₀ fun a ha =>
    Valuation.exists_sub_algebraMap_lt_one v hgen hv1 (hv2 ▸ hexp) hu0 ⟨u, hv2⟩ ha, fun w hw => ?_⟩
  exact Subtype.ext (Valuation.eq_of_lt_one w.1 hgen v w.2.1 hv1 hw (hv2 ▸ hexp) hu0 w.2.2 ⟨u, hv2⟩)

end Axis

/-! ## Derivations and top forms -/

section Forms

/-- The derivation `∂ / ∂Tₗ` of the chart, carried to the function field of `X` by `φ.equiv`. -/
def deriv (l : Fin n) : Derivation k (FF X) (FF X) :=
  Derivation.mk'
    { toFun := fun a => φ.equiv.symm (spaceDeriv k n l (φ.equiv a))
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun c a => by
        have hc : φ.equiv.symm (algebraMap k (FF (affineSpace k n)) c) =
            algebraMap k (FF X) c := by
          rw [RingEquiv.symm_apply_eq, equiv_algebraMap]
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, equiv_algebraMap,
          ← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def, map_mul, hc,
          ← Algebra.smul_def] }
    fun a b => by
      change φ.equiv.symm (spaceDeriv k n l (φ.equiv (a * b))) =
        a * φ.equiv.symm (spaceDeriv k n l (φ.equiv b)) +
          b * φ.equiv.symm (spaceDeriv k n l (φ.equiv a))
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]

theorem deriv_apply (l : Fin n) (a : FF X) :
    φ.deriv l a = φ.equiv.symm (spaceDeriv k n l (φ.equiv a)) :=
  rfl

/-- The derivations of the chart keep the stalk at each point of the chart. -/
theorem deriv_mem (l : Fin n) (y : (affineSpace k n).toScheme) {a : FF X}
    (ha : a ∈ stalkSubring (φ.hom y)) : φ.deriv l a ∈ stalkSubring (φ.hom y) := by
  rw [mem_stalkSubring_hom_iff, deriv_apply, RingEquiv.apply_symm_apply]
  exact spaceDeriv_mem l y ((φ.mem_stalkSubring_hom_iff y a).mp ha)

/-- The coordinate `Tₗ` of the chart, as an element of `k(X)`. -/
def coord (l : Fin n) : FF X :=
  φ.fn (MvPolynomial.X l)

theorem deriv_coord (l m : Fin n) : φ.deriv l (φ.coord m) = if m = l then 1 else 0 := by
  rw [deriv_apply, coord, equiv_fn, spaceDeriv_algebraMap]
  split_ifs with h
  · rw [h, pderiv_X_self, map_one, map_one]
  · rw [pderiv_X_of_ne h, map_zero, map_zero]

/-- The coordinates of the chart are regular at each point of the chart. -/
theorem coord_mem (l : Fin n) (y : (affineSpace k n).toScheme) :
    φ.coord l ∈ stalkSubring (φ.hom y) :=
  φ.fn_mem _ y

variable {φ} (hd : X.dim = n)

variable (φ)

/-- The linear map from the top forms of `X` to `k(X)` given by the Jacobian determinant of the derivations of the chart. It sends `g dT₀ ∧ ... ∧ dTₙ₋₁` to `g`, where the `Tₗ` are the coordinates of the chart. -/
def formCoeff : TopForm X →ₗ[FF X] FF X :=
  exteriorPower.alternatingMapLinearEquiv
    ((Matrix.detRowAlternating.compLinearMap
      (LinearMap.pi fun l => (φ.deriv l).liftKaehlerDifferential)).domDomCongr (finCongr hd).symm)

theorem formCoeff_ιMulti (a : Fin X.dim → FF X) :
    φ.formCoeff hd (exteriorPower.ιMulti (FF X) X.dim
      (fun i => KaehlerDifferential.D k (FF X) (a i))) =
      Matrix.det (Matrix.of fun r l => φ.deriv l (a ((finCongr hd).symm r))) := by
  rw [formCoeff, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change Matrix.det (Matrix.of fun r l => (φ.deriv l).liftKaehlerDifferential
    (KaehlerDifferential.D k _ (a ((finCongr hd).symm r)))) = _
  simp only [Derivation.liftKaehlerDifferential_comp_D]

/-- The form `dT₀ ∧ ... ∧ dTₙ₋₁` of the chart. -/
def form : TopForm X :=
  exteriorPower.ιMulti (FF X) X.dim
    (fun i => KaehlerDifferential.D k (FF X) (φ.coord (finCongr hd i)))

theorem formCoeff_smul_form (g : FF X) : φ.formCoeff hd (g • φ.form hd) = g := by
  rw [map_smul, form, formCoeff_ιMulti]
  have h1 : (Matrix.of fun r l =>
      φ.deriv l (φ.coord (finCongr hd ((finCongr hd).symm r)))) = 1 := by
    ext r l
    rw [Matrix.of_apply, Equiv.apply_symm_apply, deriv_coord, Matrix.one_apply]
  rw [h1, Matrix.det_one, smul_eq_mul, mul_one]

theorem form_ne_zero : φ.form hd ≠ 0 := fun h => by
  have := φ.formCoeff_smul_form hd 1
  rw [one_smul, h, map_zero] at this
  exact zero_ne_one this

/-- The regular top forms at a point of the chart go to regular functions under `φ.formCoeff hd`. -/
theorem formCoeff_mem (y : (affineSpace k n).toScheme) {ω : TopForm X}
    (hω : ω ∈ formLattice (stalkSubring (φ.hom y))) :
    φ.formCoeff hd ω ∈ stalkSubring (φ.hom y) := by
  have hle : formLattice (stalkSubring (φ.hom y)) ≤
      (stalkSubring (φ.hom y)).toAddSubgroup.comap (φ.formCoeff hd).toAddMonoidHom := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro ω ⟨c, hc, a, ha, rfl⟩
    change φ.formCoeff hd (c • _) ∈ stalkSubring (φ.hom y)
    rw [map_smul, formCoeff_ιMulti, smul_eq_mul, Matrix.det_apply]
    refine Subring.mul_mem _ hc (Subring.sum_mem _ fun σ _ => ?_)
    rw [Units.smul_def]
    exact zsmul_mem (Subring.prod_mem _ fun i _ => φ.deriv_mem _ y (ha _)) _
  exact hle hω

/-- On the chart, the form `g dT₀ ∧ ... ∧ dTₙ₋₁` is regular at a point of the chart exactly when `g` is regular there. -/
theorem smul_form_mem_formLattice_iff (y : (affineSpace k n).toScheme) (g : FF X) :
    g • φ.form hd ∈ formLattice (stalkSubring (φ.hom y)) ↔ g ∈ stalkSubring (φ.hom y) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := φ.formCoeff_mem hd y h
    rwa [formCoeff_smul_form] at this
  · exact AddSubgroup.subset_closure ⟨g, h, fun i => φ.coord (finCongr hd i),
      fun i => φ.coord_mem _ y, rfl⟩

end Forms

end SpaceChart

end MinimalModel
