/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectivePlaneCanonical

/-!
# Charts `𝔸² ⟶ X` of a normal variety

A chart of a normal variety `X` over `k` is an open immersion `𝔸² ⟶ X` over `k` (`MinimalModel.PlaneChart`). This file gives the tools of the charts of `ℙ²` for each chart of each normal variety. The blow-up `F₁` of `ℙ²` at a point uses them.

* Prime divisors: a chart keeps the order of rational functions (`MinimalModel.PlaneChart.ordAt_divisor`).
* Germs: let `x` specialize to the point `y` of the chart. Then a polynomial `f` of the chart has a germ at `x` (`MinimalModel.PlaneChart.germ`). Its image in the function field is the rational function `f` of the chart (`MinimalModel.PlaneChart.algebraMap_germ`).
* Places: let `C` be a curve in the range of a chart. The residue field at `C` is essentially of finite type over `k`, and its transcendence degree is at most one. So, in characteristic zero, a nonzero function on `C` has finitely many zeros and poles (`MinimalModel.PlaneChart.finite_lt_one`, `MinimalModel.PlaneChart.finite_one_lt`).
* Forms: let `X` have dimension two. The partial derivatives of the chart give a linear map from the top forms to `k(X)` that sends `g dT₀ ∧ dT₁` to `g`. So the form `g dT₀ ∧ dT₁` is regular at a prime divisor of the chart exactly when `g` is regular there (`MinimalModel.PlaneChart.smul_form_mem_formLattice_iff`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order MvPolynomial

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-- A chart `𝔸² ⟶ X` of a normal variety `X` over `k`: an open immersion over `k`. -/
structure PlaneChart (X : NormalVariety k) where
  /-- The open immersion. -/
  hom : (affinePlane k).toScheme ⟶ X.toScheme
  [isOpenImmersion : IsOpenImmersion hom]
  comp_str : hom ≫ X.str = (affinePlane k).str

attribute [instance] PlaneChart.isOpenImmersion

namespace PlaneChart

variable {X : NormalVariety k} (φ : PlaneChart X)

/-! ## Prime divisors and rational functions -/

section Divisors

/-- The isomorphism of the function field of `X` with the function field of the chart. -/
def equiv : FF X ≃+* FF (affinePlane k) :=
  functionFieldEquivOfIsOpenImmersion φ.hom

/-- The isomorphism `φ.equiv` is `k`-linear. -/
theorem equiv_algebraMap (c : k) :
    φ.equiv (algebraMap k (FF X) c) = algebraMap k (FF (affinePlane k)) c :=
  functionFieldEquivOfIsOpenImmersion_algebraMap_of_comp φ.hom φ.comp_str c

/-- The rational function on `X` given by a polynomial `f` of the chart. -/
def fn (f : PlaneRing k) : FF X :=
  φ.equiv.symm (algebraMap (PlaneRing k) (FF (affinePlane k)) f)

/-- The map `φ.fn` is a ring homomorphism. -/
def fnHom : PlaneRing k →+* FF X :=
  φ.equiv.symm.toRingHom.comp (algebraMap (PlaneRing k) (FF (affinePlane k)))

theorem fnHom_apply (f : PlaneRing k) : φ.fnHom f = φ.fn f :=
  rfl

theorem equiv_fn (f : PlaneRing k) :
    φ.equiv (φ.fn f) = algebraMap (PlaneRing k) (FF (affinePlane k)) f :=
  RingEquiv.apply_symm_apply _ _

theorem fn_C (c : k) : φ.fn (C c) = algebraMap k (FF X) c := by
  rw [fn, RingEquiv.symm_apply_eq, equiv_algebraMap,
    IsScalarTower.algebraMap_apply k (PlaneRing k) (FF (affinePlane k))]
  rfl

theorem fn_ne_zero {f : PlaneRing k} (hf : f ≠ 0) : φ.fn f ≠ 0 := fun h =>
  algebraMap_plane_ne_zero hf (φ.equiv.symm.injective (h.trans (map_zero _).symm))

/-- The prime divisor of `X` given by a prime divisor `Q` of the chart. -/
def divisor (Q : PrimeDivisor (affinePlane k)) : PrimeDivisor X :=
  ⟨φ.hom Q.1, (coheight_isOpenImmersion φ.hom Q.1).trans Q.2⟩

/-- The chart is injective on prime divisors. -/
theorem divisor_injective : Function.Injective φ.divisor := fun a b h => by
  have h' := congrArg Subtype.val h
  exact Subtype.ext (φ.hom.isOpenEmbedding.injective h')

/-- The order of a rational function along `φ.divisor Q` is its order along `Q` on the chart. -/
theorem ordAt_divisor (Q : PrimeDivisor (affinePlane k)) (g : FF X) :
    ordAt g (φ.divisor Q) = ordAt (φ.equiv g) Q :=
  ordAt_isOpenImmersion (X := X) φ.hom rfl g

/-- The order of `φ.fn f` along `φ.divisor Q` is the order of `f` along `Q`. -/
theorem ordAt_fn_divisor (f : PlaneRing k) (Q : PrimeDivisor (affinePlane k)) :
    ordAt (φ.fn f) (φ.divisor Q) = ordAt (algebraMap (PlaneRing k) (FF (affinePlane k)) f) Q := by
  rw [ordAt_divisor, equiv_fn]

/-- A prime divisor of `X` in the range of the chart comes from a prime divisor of the chart. -/
theorem exists_eq_divisor {P : PrimeDivisor X} (h : P.1 ∈ Set.range φ.hom) :
    ∃ Q : PrimeDivisor (affinePlane k), P = φ.divisor Q := by
  obtain ⟨y, hy⟩ := h
  have hQ : coheight y = 1 := by
    rw [← coheight_isOpenImmersion φ.hom y]
    exact (congrArg coheight hy).trans P.2
  exact ⟨⟨y, hQ⟩, Subtype.ext hy.symm⟩

/-- An element of `k(X)` is regular at the prime divisor `φ.divisor Q` exactly when its image on the chart is regular at `Q`. -/
theorem mem_stalkSubring_divisor_iff (Q : PrimeDivisor (affinePlane k)) (g : FF X) :
    g ∈ stalkSubring (φ.divisor Q).1 ↔ φ.equiv g ∈ stalkSubring Q.1 := by
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact ⟨fun _ => Subring.zero_mem _, fun _ => Subring.zero_mem _⟩
  rw [mem_stalkSubring_iff _ hg, mem_stalkSubring_iff Q ((map_ne_zero _).mpr hg), ordAt_divisor]

end Divisors

/-! ## Germs of the polynomials of a chart -/

section Germs

/-- The germ at `x` of a polynomial `f` of the chart, for a point `x` that specializes to the point `y` of the chart. -/
def germ (y : (affinePlane k).toScheme) {x : X.toScheme} (h : x ⤳ φ.hom y) :
    PlaneRing k →+* X.toScheme.presheaf.stalk x :=
  (X.toScheme.presheaf.stalkSpecializes h).hom.comp
    ((stalkRingEquivOfIsOpenImmersion φ.hom y).symm.toRingHom.comp
      (algebraMap (PlaneRing k) ((affinePlane k).toScheme.presheaf.stalk y)))

/-- The map from a stalk of `X` to the function field is injective. -/
theorem algebraMap_stalk_injective (x : X.toScheme) :
    Function.Injective (algebraMap (X.toScheme.presheaf.stalk x) (FF X)) :=
  IsFractionRing.injective _ _

/-- The germ of a polynomial `f` of the chart is the rational function `f` of the chart. -/
theorem algebraMap_germ (y : (affinePlane k).toScheme) {x : X.toScheme} (h : x ⤳ φ.hom y)
    (f : PlaneRing k) : algebraMap _ (FF X) (φ.germ y h f) = φ.fn f := by
  rw [fn, RingEquiv.eq_symm_apply]
  refine (congrArg φ.equiv (algebraMap_stalkSpecializes h _)).trans
    ((functionFieldEquivOfIsOpenImmersion_algebraMap φ.hom y _).trans ?_)
  change algebraMap _ _ ((stalkRingEquivOfIsOpenImmersion φ.hom y)
    ((stalkRingEquivOfIsOpenImmersion φ.hom y).symm (algebraMap (PlaneRing k) _ f))) = _
  rw [RingEquiv.apply_symm_apply, ← IsScalarTower.algebraMap_apply]

/-- The germ of a polynomial that is not in the prime ideal of `y` is a unit. -/
theorem isUnit_germ (y : (affinePlane k).toScheme) {x : X.toScheme} (h : x ⤳ φ.hom y)
    {f : PlaneRing k} (hf : f ∉ (toPlanePrime y).asIdeal) : IsUnit (φ.germ y h f) :=
  ((IsLocalization.map_units ((affinePlane k).toScheme.presheaf.stalk y)
    (⟨f, hf⟩ : (toPlanePrime y).asIdeal.primeCompl)).map
      (stalkRingEquivOfIsOpenImmersion φ.hom y).symm).map
    (X.toScheme.presheaf.stalkSpecializes h).hom

/-- The germ of a constant `c` is the germ of the global section `c`. -/
theorem germ_C (y : (affinePlane k).toScheme) {x : X.toScheme} (h : x ⤳ φ.hom y) (c : k) :
    φ.germ y h (C c) = X.toScheme.presheaf.germ ⊤ x trivial (X.toΓ c) := by
  have : Nonempty (⊤ : X.toScheme.Opens) := ⟨⟨x, trivial⟩⟩
  refine algebraMap_stalk_injective x ((φ.algebraMap_germ y h (C c)).trans (Eq.trans ?_
    (Scheme.algebraMap_germ_eq_germToFunctionField (X := X.toScheme) (U := ⊤)
      (x := x) trivial _).symm))
  exact φ.fn_C c

/-- The residue of the germ of a constant `c` is `c`. -/
theorem residue_germ_C (y : (affinePlane k).toScheme) {x : X.toScheme} (h : x ⤳ φ.hom y) (c : k) :
    X.toScheme.residue x (φ.germ y h (C c)) = X.toResidueField x c := by
  rw [germ_C]
  rfl

/-- At the point `y` itself, the germ is the image of `f` under the isomorphism of stalks. -/
theorem germ_self (y : (affinePlane k).toScheme) (h : φ.hom y ⤳ φ.hom y) (f : PlaneRing k) :
    φ.germ y h f = (stalkRingEquivOfIsOpenImmersion φ.hom y).symm
      (algebraMap (PlaneRing k) ((affinePlane k).toScheme.presheaf.stalk y) f) :=
  stalkSpecializes_self_apply h _

/-- Let `x` be the point `y` of the chart. The residue of the germ of `f` at `x` is zero exactly when `f` is in the prime ideal of `y`. -/
theorem residue_germ_eq_zero_iff (y : (affinePlane k).toScheme) {x : X.toScheme}
    (hx : φ.hom y = x) (f : PlaneRing k) :
    X.toScheme.residue x (φ.germ y (specializes_of_eq hx.symm) f) = 0 ↔
      f ∈ (toPlanePrime y).asIdeal := by
  refine ⟨fun h0 => ?_, fun hf => ?_⟩
  · by_contra hf
    exact ((φ.isUnit_germ y _ hf).map (X.toScheme.residue x).hom).ne_zero h0
  · subst hx
    rw [germ_self]
    have hm : algebraMap (PlaneRing k) ((affinePlane k).toScheme.presheaf.stalk y) f ∈
        IsLocalRing.maximalIdeal _ :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (toPlanePrime y).asIdeal f).mpr hf
    refine (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr
      fun hu => (IsLocalRing.mem_maximalIdeal _).mp hm ?_)
    have := hu.map (stalkRingEquivOfIsOpenImmersion φ.hom y)
    rwa [RingEquiv.apply_symm_apply] at this

/-- Let `x` be the point `y` of the chart. Each element of the residue field at `x` is a quotient of the residues of the germs of two polynomials. -/
theorem exists_residue_germ (y : (affinePlane k).toScheme) {x : X.toScheme} (hx : φ.hom y = x)
    (z : X.toScheme.residueField x) :
    ∃ a b : PlaneRing k, X.toScheme.residue x (φ.germ y (specializes_of_eq hx.symm) b) ≠ 0 ∧
      z * X.toScheme.residue x (φ.germ y (specializes_of_eq hx.symm) b) =
        X.toScheme.residue x (φ.germ y (specializes_of_eq hx.symm) a) := by
  subst hx
  let e := stalkRingEquivOfIsOpenImmersion φ.hom y
  obtain ⟨s, rfl⟩ := X.toScheme.residue_surjective (φ.hom y) z
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (toPlanePrime y).asIdeal.primeCompl (e s)
  refine ⟨a, b, ?_, ?_⟩
  · rw [ne_eq, φ.residue_germ_eq_zero_iff y rfl]
    exact b.2
  · rw [germ_self, germ_self, ← map_mul]
    congr 1
    apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    exact hab

/-- The germ of `f` does not depend on the point `y` of the chart. -/
theorem germ_eq {y y' : (affinePlane k).toScheme} {x : X.toScheme} (h : x ⤳ φ.hom y)
    (h' : x ⤳ φ.hom y') (f : PlaneRing k) : φ.germ y h f = φ.germ y' h' f :=
  algebraMap_stalk_injective x (by rw [algebraMap_germ, algebraMap_germ])

/-- Let `p` be a centre of the place `w`, and let `p` be the point `y` of the chart. Then `w` is at most one on the residue of the germ of each polynomial `f` of the chart. -/
theorem le_one_germ {C : Curve X} (w : Place C) {p : X.toScheme} {h : C.1 ⤳ p}
    (hc : IsPlaceCentre w p h) {y : (affinePlane k).toScheme} (hy : φ.hom y = p)
    (h' : C.1 ⤳ φ.hom y) (f : PlaneRing k) :
    w.1 (X.toScheme.residue C.1 (φ.germ y h' f)) ≤ 1 := by
  subst hy
  exact hc.1 ((stalkRingEquivOfIsOpenImmersion φ.hom y).symm (algebraMap _ _ f))

/-- Let `p` be a centre of the place `w`, and let `p` be the point `y` of the chart. Then `w` is less than one on the residue of the germ of each polynomial `f` in the prime ideal of `y`. -/
theorem lt_one_germ {C : Curve X} (w : Place C) {p : X.toScheme} {h : C.1 ⤳ p}
    (hc : IsPlaceCentre w p h) {y : (affinePlane k).toScheme} (hy : φ.hom y = p)
    (h' : C.1 ⤳ φ.hom y) {f : PlaneRing k} (hf : f ∈ (toPlanePrime y).asIdeal) :
    w.1 (X.toScheme.residue C.1 (φ.germ y h' f)) < 1 := by
  subst hy
  refine hc.2 ((stalkRingEquivOfIsOpenImmersion φ.hom y).symm (algebraMap _ _ f)) ?_
  have hm : algebraMap (PlaneRing k) ((affinePlane k).toScheme.presheaf.stalk y) f ∈
      IsLocalRing.maximalIdeal _ :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (toPlanePrime y).asIdeal f).mpr hf
  refine (IsLocalRing.mem_maximalIdeal _).mpr fun hu => (IsLocalRing.mem_maximalIdeal _).mp hm ?_
  have := hu.map (stalkRingEquivOfIsOpenImmersion φ.hom y)
  rwa [RingEquiv.apply_symm_apply] at this

end Germs

/-! ## The residue field at a curve -/

section Residue

/-- Let the generic point of `X` have height two, and let `C` be a curve of `X` in the range of the chart. The residue field at `C` is a quotient field of `k[T₀, T₁]` modulo a nonzero prime: there is a map `ρ` from `k[T₀, T₁]` that extends the map from `k`, such that each element is a quotient `ρ a / ρ b`, and `ρ` sends a nonzero polynomial to zero. -/
theorem exists_ringHom_residueField (h2 : height (genericPoint X.toScheme) = 2) (C : Curve X)
    (hC : C.1 ∈ Set.range φ.hom) :
    ∃ ρ : PlaneRing k →+* X.toScheme.residueField C.1,
      (∀ a : k, ρ (MvPolynomial.C a) = X.toResidueField C.1 a) ∧
      (∀ z, ∃ a b, ρ b ≠ 0 ∧ z * ρ b = ρ a) ∧ ∃ g, g ≠ 0 ∧ ρ g = 0 := by
  obtain ⟨y, hy⟩ := hC
  let ρ : PlaneRing k →+* X.toScheme.residueField C.1 :=
    (X.toScheme.residue C.1).hom.comp (φ.germ y (specializes_of_eq hy.symm))
  refine ⟨ρ, fun a => φ.residue_germ_C y _ a, fun z => φ.exists_residue_germ y hy z, ?_⟩
  have hne : (toPlanePrime y).asIdeal ≠ ⊥ := by
    intro hbot
    have hgen : IsGenericPoint y (⊤ : Set (affinePlane k).toScheme) := by
      rw [isGenericPoint_iff_specializes]
      intro z
      simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
      change toPlanePrime y ⤳ toPlanePrime z
      rw [← PrimeSpectrum.le_iff_specializes]
      change (toPlanePrime y).asIdeal ≤ (toPlanePrime z).asIdeal
      rw [hbot]
      exact bot_le
    have h1 : y = genericPoint (affinePlane k).toScheme := hgen.eq (genericPoint_spec _)
    have h3 : φ.hom y = genericPoint X.toScheme := h1 ▸ genericPoint_eq_of_isOpenImmersion φ.hom
    have h4 : height (genericPoint X.toScheme) = 1 := by
      rw [← h3, hy]
      exact C.2
    rw [h2] at h4
    exact absurd h4 (by decide)
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨g, hg0, (φ.residue_germ_eq_zero_iff y hy g).mpr hg⟩

/-- Let the generic point of `X` have height two, and let `C` be a curve of `X` in the range of the chart. The residue field at `C` is a `k`-algebra that is essentially of finite type, and its transcendence degree over `k` is at most one. -/
theorem essFiniteType_and_trdeg_residueField (h2 : height (genericPoint X.toScheme) = 2)
    (C : Curve X) (hC : C.1 ∈ Set.range φ.hom) :
    letI := (X.toResidueField C.1).toAlgebra
    Algebra.EssFiniteType k (X.toScheme.residueField C.1) ∧
      Algebra.trdeg k (X.toScheme.residueField C.1) ≤ 1 := by
  let : Algebra k (X.toScheme.residueField C.1) := (X.toResidueField C.1).toAlgebra
  obtain ⟨ρ, hρ, hs, g, hg, hρg⟩ := φ.exists_ringHom_residueField h2 C hC
  let ρ' : PlaneRing k →ₐ[k] X.toScheme.residueField C.1 :=
    { ρ with commutes' := fun a => hρ a }
  exact essFiniteType_and_trdeg_le_one ρ' hs hg hρg

/-- Let `k` have characteristic zero, let the generic point of `X` have height two, and let `C` be a curve of `X` in the range of the chart. A nonzero function on `C` has finitely many zeros: there are finitely many places `w` with `w f < 1`. -/
theorem finite_lt_one [CharZero k] (h2 : height (genericPoint X.toScheme) = 2) {C : Curve X}
    (hC : C.1 ∈ Set.range φ.hom) {f : X.toScheme.residueField C.1} (hf : f ≠ 0) :
    {w : Place C | w.1 f < 1}.Finite := by
  let : Algebra k (X.toScheme.residueField C.1) := (X.toResidueField C.1).toAlgebra
  obtain ⟨h1, h2⟩ := φ.essFiniteType_and_trdeg_residueField h2 C hC
  exact ((Valuation.finite_lt_one_of_trdeg_le_one h2 hf).preimage
    Subtype.val_injective.injOn).subset fun w hw => ⟨w.2.1, w.2.2, hw⟩

/-- Let `k` have characteristic zero, let the generic point of `X` have height two, and let `C` be a curve of `X` in the range of the chart. A nonzero function on `C` has finitely many poles: there are finitely many places `w` with `w f > 1`. -/
theorem finite_one_lt [CharZero k] (h2 : height (genericPoint X.toScheme) = 2) {C : Curve X}
    (hC : C.1 ∈ Set.range φ.hom) {f : X.toScheme.residueField C.1} (hf : f ≠ 0) :
    {w : Place C | 1 < w.1 f}.Finite := by
  refine (φ.finite_lt_one h2 hC (inv_ne_zero hf)).subset fun w hw => ?_
  change w.1 f⁻¹ < 1
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ hw

end Residue

/-! ## The coordinate lines of a chart -/

section Line

/-- Let the generic point of `X` have height two. The line `Tₗ = 0` of the chart is a curve: its generic point has height one. -/
theorem height_divisor_coord (h2 : height (genericPoint X.toScheme) = 2) (l : Fin 2) :
    height (φ.divisor (coordDivisor k l)).1 = 1 := by
  let L : X.toScheme := (φ.divisor (coordDivisor k l)).1
  have hlt : L < genericPoint X.toScheme := by
    refine lt_of_le_not_ge (genericPoint_specializes L) fun h => ?_
    have heq : L = genericPoint X.toScheme :=
      (Specializes.antisymm (x := L) h (genericPoint_specializes L)).eq
    have h1 := (φ.divisor (coordDivisor k l)).2
    change coheight L = 1 at h1
    rw [heq, coheight_genericPoint] at h1
    exact zero_ne_one h1
  have h2' : height L < 2 := by
    rw [← h2]
    refine height_strictMono hlt (lt_of_le_of_lt (height_mono hlt.le) ?_)
    rw [h2]
    exact ENat.natCast_lt_top 2
  let y₀ : (affinePlane k).toScheme :=
    (⟨RingHom.ker (constantCoeff (R := k) (σ := Fin 2)), RingHom.ker_isPrime _⟩ :
      PrimeSpectrum (PlaneRing k))
  have hmem : ∀ i, (MvPolynomial.X i : PlaneRing k) ∈ (toPlanePrime y₀).asIdeal := fun i => by
    change MvPolynomial.X i ∈ RingHom.ker constantCoeff
    rw [RingHom.mem_ker, constantCoeff_X]
  have hle : (toPlanePrime (coordDivisor k l).1).asIdeal ≤ (toPlanePrime y₀).asIdeal := by
    change Ideal.span {MvPolynomial.X l} ≤ _
    rw [Ideal.span_singleton_le_iff_mem]
    exact hmem l
  have hsp : L ⤳ φ.hom y₀ := ((PrimeSpectrum.le_iff_specializes
    (toPlanePrime (coordDivisor k l).1) (toPlanePrime y₀)).mp hle).map φ.hom.continuous
  have hne : φ.hom y₀ ≠ L := fun h => by
    have hy := φ.hom.isOpenEmbedding.injective h
    have h0 := hmem 0
    have h1 := hmem 1
    rw [hy] at h0 h1
    change MvPolynomial.X 0 ∈ Ideal.span {MvPolynomial.X l} at h0
    change MvPolynomial.X 1 ∈ Ideal.span {MvPolynomial.X l} at h1
    rw [Ideal.mem_span_singleton, X_dvd_X] at h0 h1
    exact absurd (h0.symm.trans h1) (by decide)
  have hlt0 : φ.hom y₀ < L := lt_of_le_not_ge hsp fun h => hne (Specializes.antisymm h hsp).eq
  have h0 : 0 < height L := height_pos.mpr (not_isMin_iff.mpr ⟨_, hlt0⟩)
  change height L = 1
  generalize height L = n at h0 h2'
  induction n using ENat.recTopCoe with
  | top => exact absurd h2' (by decide)
  | coe n =>
    norm_cast at h0 h2' ⊢
    omega

/-- Let `C` be the line `Tₗ = 0` of the chart, and let `u` be the residue at `C` of the other coordinate `Tₗ'`. Then `u` is a coordinate of `C`: there is a place `w₀` of `C` with `w₀ u = exp (-1)`, it has degree one, and it is the only place `w` of `C` with `w u < 1`. -/
theorem exists_place_coord {Γ : Curve X} {l l' : Fin 2} (hl : l' ≠ l)
    (hΓ : Γ.1 = φ.hom (coordDivisor k l).1) :
    ∃ w₀ : Place Γ, w₀.1 (X.toScheme.residue Γ.1
        (φ.germ _ (specializes_of_eq hΓ) (MvPolynomial.X l'))) = WithZero.exp (-1 : ℤ) ∧
      w₀.degree = 1 ∧ ∀ w : Place Γ, w.1 (X.toScheme.residue Γ.1
        (φ.germ _ (specializes_of_eq hΓ) (MvPolynomial.X l'))) < 1 → w = w₀ := by
  let κ := X.toScheme.residueField Γ.1
  let : Algebra k κ := (X.toResidueField Γ.1).toAlgebra
  let y : (affinePlane k).toScheme := (coordDivisor k l).1
  let hs : Γ.1 ⤳ φ.hom y := specializes_of_eq hΓ
  let ρ : PlaneRing k →+* κ := (X.toScheme.residue Γ.1).hom.comp (φ.germ y hs)
  let u : κ := ρ (MvPolynomial.X l')
  let π : PlaneRing k →ₐ[k] Polynomial k :=
    MvPolynomial.aeval fun i => if i = l then 0 else Polynomial.X
  have hπl : π (MvPolynomial.X l) = 0 := by simp [π]
  have hπl' : π (MvPolynomial.X l') = Polynomial.X := by simp [π, hl]
  have hfin : ∀ a b c : Fin 2, a ≠ c → b ≠ c → a = b := by decide
  have hρ : ∀ f, ρ f = Polynomial.aeval u (π f) := fun f => by
    have h := MvPolynomial.ringHom_ext (f := ρ)
      (g := (Polynomial.aeval u).toRingHom.comp π.toRingHom) (fun c => ?_) (fun i => ?_)
    · exact congrArg (fun g : PlaneRing k →+* κ => g f) h
    · change X.toScheme.residue Γ.1 (φ.germ y hs (MvPolynomial.C c)) =
        Polynomial.aeval u (π (MvPolynomial.C c))
      rw [residue_germ_C, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.aeval_C]
      rfl
    · by_cases hi : i = l
      · subst hi
        change X.toScheme.residue Γ.1 (φ.germ y hs (MvPolynomial.X i)) =
          Polynomial.aeval u (π (MvPolynomial.X i))
        rw [hπl, map_zero]
        exact (φ.residue_germ_eq_zero_iff y hΓ.symm (MvPolynomial.X i)).mpr (Ideal.subset_span rfl)
      · obtain rfl := hfin i l' l hi hl
        change u = Polynomial.aeval u (π (MvPolynomial.X i))
        rw [hπl', Polynomial.aeval_X]
  have htrans : ∀ q : Polynomial k, Polynomial.aeval u q = 0 → q = 0 := fun q hq => by
    have hπq : π (Polynomial.aeval (MvPolynomial.X l' : PlaneRing k) q) = q := by
      rw [← Polynomial.aeval_algHom_apply, hπl', Polynomial.aeval_X_left_apply]
    rw [← hπq, ← hρ] at hq
    have hm := (φ.residue_germ_eq_zero_iff y hΓ.symm _).mp hq
    change _ ∈ Ideal.span {MvPolynomial.X l} at hm
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hm
    rw [← hπq, hr, map_mul, hπl, zero_mul]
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

end Line

/-! ## Derivations and top forms -/

section Forms

/-- The derivation `∂ / ∂Tₗ` of the chart, carried to the function field of `X` by `φ.equiv`. -/
def deriv (l : Fin 2) : Derivation k (FF X) (FF X) :=
  Derivation.mk'
    { toFun := fun a => φ.equiv.symm (planeDeriv k l (φ.equiv a))
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun c a => by
        have hc : φ.equiv.symm (algebraMap k (FF (affinePlane k)) c) = algebraMap k (FF X) c := by
          rw [RingEquiv.symm_apply_eq, equiv_algebraMap]
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, equiv_algebraMap,
          ← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def, map_mul, hc,
          ← Algebra.smul_def] }
    fun a b => by
      change φ.equiv.symm (planeDeriv k l (φ.equiv (a * b))) =
        a * φ.equiv.symm (planeDeriv k l (φ.equiv b)) + b * φ.equiv.symm (planeDeriv k l (φ.equiv a))
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]

theorem deriv_apply (l : Fin 2) (a : FF X) :
    φ.deriv l a = φ.equiv.symm (planeDeriv k l (φ.equiv a)) :=
  rfl

/-- The derivations of the chart keep the stalk at each prime divisor of the chart. -/
theorem deriv_mem (l : Fin 2) (Q : PrimeDivisor (affinePlane k)) {a : FF X}
    (ha : a ∈ stalkSubring (φ.divisor Q).1) : φ.deriv l a ∈ stalkSubring (φ.divisor Q).1 := by
  rw [mem_stalkSubring_divisor_iff, deriv_apply, RingEquiv.apply_symm_apply]
  exact planeDeriv_mem l Q.1 ((φ.mem_stalkSubring_divisor_iff Q a).mp ha)

/-- The coordinate `Tₗ` of the chart, as an element of `k(X)`. -/
def coord (l : Fin 2) : FF X :=
  φ.fn (MvPolynomial.X l)

theorem deriv_coord_self (l : Fin 2) : φ.deriv l (φ.coord l) = 1 := by
  rw [deriv_apply, coord, equiv_fn, planeDeriv_algebraMap, pderiv_X_self, map_one, map_one]

theorem deriv_coord_of_ne {l m : Fin 2} (h : l ≠ m) : φ.deriv l (φ.coord m) = 0 := by
  rw [deriv_apply, coord, equiv_fn, planeDeriv_algebraMap, pderiv_X_of_ne h.symm, map_zero,
    map_zero]

/-- The coordinates of the chart are regular at each prime divisor of the chart. -/
theorem coord_mem (l : Fin 2) (Q : PrimeDivisor (affinePlane k)) :
    φ.coord l ∈ stalkSubring (φ.divisor Q).1 := by
  rw [mem_stalkSubring_divisor_iff, coord, equiv_fn]
  exact ⟨algebraMap (PlaneRing k) _ (MvPolynomial.X l), (IsScalarTower.algebraMap_apply _ _ _ _).symm⟩

variable {φ} (hd : X.dim = 2)

variable (k) in
/-- The top form `da ∧ db` of a normal variety `X` of dimension two. -/
def surfaceWedge (a b : FF X) : TopForm X :=
  exteriorPower.ιMulti (FF X) X.dim
    (fun i => KaehlerDifferential.D k (FF X) (![a, b] (finCongr hd i)))

variable (k) in
/-- The top forms `ω₁ ∧ ω₂` of a normal variety `X` of dimension two, as an alternating map of two `1`-forms. -/
def surfaceWedgeMap : KaehlerDifferential k (FF X) [⋀^Fin 2]→ₗ[FF X] TopForm X :=
  (exteriorPower.ιMulti (FF X) X.dim).domDomCongr (finCongr hd)

theorem surfaceWedge_eq (a b : FF X) :
    surfaceWedge k hd a b = surfaceWedgeMap k hd
      ![KaehlerDifferential.D k (FF X) a, KaehlerDifferential.D k (FF X) b] := by
  rw [surfaceWedge]
  change _ = exteriorPower.ιMulti _ _ (_ ∘ finCongr hd)
  congr 1
  funext i
  change KaehlerDifferential.D k _ (![a, b] (finCongr hd i)) = ![_, _] (finCongr hd i)
  generalize finCongr hd i = m
  fin_cases m <;> rfl

variable (φ)

/-- The linear map from the top forms of `X` to `k(X)` given by the Jacobian determinant of the derivations of the chart. It sends `g dT₀ ∧ dT₁` to `g`, where `T₀` and `T₁` are the coordinates of the chart. -/
def formCoeff : TopForm X →ₗ[FF X] FF X :=
  exteriorPower.alternatingMapLinearEquiv
    ((Matrix.detRowAlternating.compLinearMap
      (LinearMap.pi fun l => (φ.deriv l).liftKaehlerDifferential)).domDomCongr (finCongr hd).symm)

theorem formCoeff_ιMulti (a : Fin X.dim → FF X) :
    φ.formCoeff hd (exteriorPower.ιMulti (FF X) X.dim
      (fun i => KaehlerDifferential.D k (FF X) (a i))) =
      φ.deriv 0 (a ((finCongr hd).symm 0)) * φ.deriv 1 (a ((finCongr hd).symm 1)) -
        φ.deriv 1 (a ((finCongr hd).symm 0)) * φ.deriv 0 (a ((finCongr hd).symm 1)) := by
  rw [formCoeff, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change Matrix.det (Matrix.of fun r l => (φ.deriv l).liftKaehlerDifferential
    (KaehlerDifferential.D k _ (a ((finCongr hd).symm r)))) = _
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Derivation.liftKaehlerDifferential_comp_D]

/-- The form `dT₀ ∧ dT₁` of the chart. -/
def form : TopForm X :=
  surfaceWedge k hd (φ.coord 0) (φ.coord 1)

theorem formCoeff_smul_form (g : FF X) : φ.formCoeff hd (g • φ.form hd) = g := by
  rw [map_smul, form, surfaceWedge, formCoeff_ιMulti, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    deriv_coord_self, φ.deriv_coord_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    φ.deriv_coord_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
  rw [smul_eq_mul]
  ring

theorem form_ne_zero : φ.form hd ≠ 0 := fun h => by
  have := φ.formCoeff_smul_form hd 1
  rw [one_smul, h, map_zero] at this
  exact zero_ne_one this

/-- The regular top forms at `φ.divisor Q` go to regular functions under `φ.formCoeff hd`. -/
theorem formCoeff_mem (Q : PrimeDivisor (affinePlane k)) {ω : TopForm X}
    (hω : ω ∈ formLattice (stalkSubring (φ.divisor Q).1)) :
    φ.formCoeff hd ω ∈ stalkSubring (φ.divisor Q).1 := by
  have hle : formLattice (stalkSubring (φ.divisor Q).1) ≤
      (stalkSubring (φ.divisor Q).1).toAddSubgroup.comap (φ.formCoeff hd).toAddMonoidHom := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro ω ⟨c, hc, a, ha, rfl⟩
    change φ.formCoeff hd (c • _) ∈ stalkSubring (φ.divisor Q).1
    rw [map_smul, formCoeff_ιMulti, smul_eq_mul]
    have hd' : ∀ l r, φ.deriv l (a ((finCongr hd).symm r)) ∈ stalkSubring (φ.divisor Q).1 :=
      fun l r => φ.deriv_mem l Q (ha _)
    exact Subring.mul_mem _ hc (Subring.sub_mem _ (Subring.mul_mem _ (hd' 0 0) (hd' 1 1))
      (Subring.mul_mem _ (hd' 1 0) (hd' 0 1)))
  exact hle hω

/-- On the chart, the form `g dT₀ ∧ dT₁` is regular at a prime divisor exactly when `g` is regular there. -/
theorem smul_form_mem_formLattice_iff (Q : PrimeDivisor (affinePlane k)) (g : FF X) :
    g • φ.form hd ∈ formLattice (stalkSubring (φ.divisor Q).1) ↔
      g ∈ stalkSubring (φ.divisor Q).1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := φ.formCoeff_mem hd Q h
    rwa [formCoeff_smul_form] at this
  · refine AddSubgroup.subset_closure ⟨g, h, fun i => ![φ.coord 0, φ.coord 1] (finCongr hd i),
      fun i => ?_, rfl⟩
    show ![φ.coord 0, φ.coord 1] (finCongr hd i) ∈ _
    generalize finCongr hd i = m
    fin_cases m
    · exact φ.coord_mem 0 Q
    · exact φ.coord_mem 1 Q

end Forms

end PlaneChart

end MinimalModel
