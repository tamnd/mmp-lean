/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.ContractionPicard

/-!
# The canonical divisor and the pair on the target of a contraction

Let `f : X → Y` contract the prime divisor `E` of the surface `X` to a point `p` of `Y` (`MinimalModel.Surface.IsCurveContraction`). This file moves the canonical divisor and the pairs of `X` to `Y`:

* an isomorphism `τ : K ≃ L` of `k`-algebras gives an additive isomorphism of the top exterior powers of the Kähler differentials (`MinimalModel.formEquiv`). It sends `g • da₁ ∧ ... ∧ daₙ` to `τ g • d(τ a₁) ∧ ... ∧ d(τ aₙ)`, so it maps the lattice of the forms regular on a subring `O` onto the lattice of the forms regular on `τ O` (`MinimalModel.map_formEquiv_closure`);
* the isomorphism `k(Y) ≃ k(X)` of `f` is an isomorphism of `k`-algebras (`MinimalModel.Surface.IsCurveContraction.fieldAlgEquiv`). It maps the local ring of `Y` at a prime divisor `P` onto the local ring of `X` at the strict transform of `P`;
* so the pushforward of a canonical divisor of `X` is a canonical divisor of `Y`, the divisor of the top form that corresponds to the top form of `X` (`MinimalModel.Surface.IsCurveContraction.canonicalDivisor`). A pair `(X, Δ)` gives the pair `(Y, f_* Δ)` when each Weil divisor of `Y` is Cartier (`MinimalModel.Surface.IsCurveContraction.pushPair`), and a pair model on `Y` with the intersection numbers of `MinimalModel.Surface.IsCurveContraction.intersectionData` (`MinimalModel.Surface.IsCurveContraction.pairModel`). Each prime divisor of `Y` is the same divisor as its strict transform, with the same coefficient in the boundary (`MinimalModel.Surface.IsCurveContraction.exists_sameDivisor`);
* with H6, when each Weil divisor of `X` is Cartier and `E · E ≠ 0`, each divisor `D` of `X` is `f^* f_* D + (D · E / E · E) E` (`MinimalModel.Surface.IsCurveContraction.toReal_eq_pullbackR_add`). When `E · E = -1` and `K_X · E = -1`, this is `K_X = f^* K_Y + E` (`MinimalModel.Surface.IsCurveContraction.canonical_eq_pullback_add`).

The source is Hartshorne, Algebraic Geometry, Proposition V.3.3 (for the blow-up of a point, the inverse of the contraction).

This is step C4 of milestone S5.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## Transport of top forms along an isomorphism of fields -/

section Transport

variable {K L : Type u} [Field K] [Field L] [Algebra k K] [Algebra k L] (τ : K ≃ₐ[k] L)

/-- The additive map `Ω_{K/k} → Ω_{L/k}` of the modules of Kähler differentials given by an isomorphism `τ : K ≃ L` of `k`-algebras. -/
def kaehlerMap : Ω[K⁄k] →+ Ω[L⁄k] :=
  letI : Algebra K L := (τ : K →+* L).toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun a => (τ.commutes a).symm
  (KaehlerDifferential.map k k K L).toAddMonoidHom

/-- The map `kaehlerMap τ` sends `d a` to `d (τ a)`. -/
theorem kaehlerMap_D (a : K) :
    kaehlerMap τ (KaehlerDifferential.D k K a) = KaehlerDifferential.D k L (τ a) := by
  let : Algebra K L := (τ : K →+* L).toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun a => (τ.commutes a).symm
  exact KaehlerDifferential.map_D k k K L a

/-- The map `kaehlerMap τ` is semilinear along `τ`. -/
theorem kaehlerMap_smul (c : K) (x : Ω[K⁄k]) : kaehlerMap τ (c • x) = τ c • kaehlerMap τ x := by
  let : Algebra K L := (τ : K →+* L).toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun a => (τ.commutes a).symm
  change KaehlerDifferential.map k k K L (c • x) = algebraMap K L c • KaehlerDifferential.map k k K L x
  rw [LinearMap.map_smul, algebraMap_smul]

/-- The map `kaehlerMap τ.symm` is the inverse of `kaehlerMap τ`. -/
theorem kaehlerMap_symm_kaehlerMap (x : Ω[K⁄k]) : kaehlerMap τ.symm (kaehlerMap τ x) = x := by
  have hx : x ∈ Submodule.span K (Set.range (KaehlerDifferential.D k K)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    rw [kaehlerMap_D, kaehlerMap_D, AlgEquiv.symm_apply_apply]
  | zero => rw [map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | smul c y _ hy => rw [kaehlerMap_smul, kaehlerMap_smul, hy, AlgEquiv.symm_apply_apply]

/-- The additive map `⋀ⁿ Ω_{K/k} → ⋀ⁿ Ω_{L/k}` given by `τ`. It sends `g • da₁ ∧ ... ∧ daₙ` to `τ g • d(τ a₁) ∧ ... ∧ d(τ aₙ)`. -/
def formMap (n : ℕ) : ⋀[K]^n Ω[K⁄k] →+ ⋀[L]^n Ω[L⁄k] :=
  letI : Module K (⋀[L]^n Ω[L⁄k]) := Module.compHom _ (τ : K →+* L)
  (exteriorPower.alternatingMapLinearEquiv
    ({ toFun := fun v => exteriorPower.ιMulti L n (kaehlerMap τ ∘ v)
       map_update_add' := fun v i x y => by
         simp only [Function.comp_update, map_add, AlternatingMap.map_update_add]
       map_update_smul' := fun v i c x => by
         change _ = (τ c • _ : ⋀[L]^n Ω[L⁄k])
         simp only [Function.comp_update]
         rw [kaehlerMap_smul, AlternatingMap.map_update_smul]
       map_eq_zero_of_eq' := fun v i j h hij =>
         (exteriorPower.ιMulti L n).map_eq_zero_of_eq _ (congrArg (kaehlerMap τ) h) hij } :
      AlternatingMap K Ω[K⁄k] (⋀[L]^n Ω[L⁄k]) (Fin n))).toAddMonoidHom

/-- The map `formMap τ n` on the wedge products. -/
theorem formMap_ιMulti (n : ℕ) (v : Fin n → Ω[K⁄k]) :
    formMap τ n (exteriorPower.ιMulti K n v) = exteriorPower.ιMulti L n (kaehlerMap τ ∘ v) := by
  let : Module K (⋀[L]^n Ω[L⁄k]) := Module.compHom _ (τ : K →+* L)
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v

/-- The map `formMap τ n` is semilinear along `τ`. -/
theorem formMap_smul (n : ℕ) (g : K) (x : ⋀[K]^n Ω[K⁄k]) :
    formMap τ n (g • x) = τ g • formMap τ n x := by
  let : Module K (⋀[L]^n Ω[L⁄k]) := Module.compHom _ (τ : K →+* L)
  exact LinearMap.map_smul (exteriorPower.alternatingMapLinearEquiv _) g x

/-- The map `formMap τ.symm n` is the inverse of `formMap τ n`. -/
theorem formMap_symm_formMap (n : ℕ) (x : ⋀[K]^n Ω[K⁄k]) :
    formMap τ.symm n (formMap τ n x) = x := by
  have hx : x ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K n (M := Ω[K⁄k]))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    rw [formMap_ιMulti, formMap_ιMulti]
    congr 1
    funext i
    exact kaehlerMap_symm_kaehlerMap τ (v i)
  | zero => rw [map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | smul c y _ hy => rw [formMap_smul, formMap_smul, hy, AlgEquiv.symm_apply_apply]

/-- The additive isomorphism `⋀ⁿ Ω_{K/k} ≃ ⋀ᵐ Ω_{L/k}` given by `τ`, for `n = m`. -/
def formEquiv {n m : ℕ} (h : n = m) : ⋀[K]^n Ω[K⁄k] ≃+ ⋀[L]^m Ω[L⁄k] := by
  subst h
  exact
    { toFun := formMap τ n
      invFun := formMap τ.symm n
      left_inv := formMap_symm_formMap τ n
      right_inv := fun y => by simpa using formMap_symm_formMap τ.symm n y
      map_add' := map_add _ }

/-- The isomorphism `formEquiv τ h` is semilinear along `τ`. -/
theorem formEquiv_smul {n m : ℕ} (h : n = m) (g : K) (x : ⋀[K]^n Ω[K⁄k]) :
    formEquiv τ h (g • x) = τ g • formEquiv τ h x := by
  subst h
  exact formMap_smul τ n g x

/-- The isomorphism `formEquiv τ h` maps the forms `g • da₁ ∧ ... ∧ daₙ` with `g` and the `aᵢ` in a subring `O` of `K` onto the same forms for the image of `O` in `L`. -/
theorem map_formEquiv_closure {n m : ℕ} (h : n = m) (O : Subring K) :
    (AddSubgroup.closure {ω | ∃ g ∈ O, ∃ a : Fin n → K, (∀ i, a i ∈ O) ∧
      ω = g • exteriorPower.ιMulti K n (fun i => KaehlerDifferential.D k K (a i))}).map
      (formEquiv τ h).toAddMonoidHom =
    AddSubgroup.closure {ω | ∃ g ∈ O.map (τ : K →+* L), ∃ a : Fin m → L,
      (∀ i, a i ∈ O.map (τ : K →+* L)) ∧
      ω = g • exteriorPower.ιMulti L m (fun i => KaehlerDifferential.D k L (a i))} := by
  subst h
  rw [AddMonoidHom.map_closure]
  congr 1
  ext ω
  constructor
  · rintro ⟨_, ⟨g, hg, a, ha, rfl⟩, rfl⟩
    refine ⟨τ g, Subring.mem_map.mpr ⟨g, hg, rfl⟩, τ ∘ a, fun i => Subring.mem_map.mpr ⟨a i, ha i, rfl⟩, ?_⟩
    change formMap τ n _ = _
    rw [formMap_smul, formMap_ιMulti]
    congr 2
    funext i
    exact kaehlerMap_D τ (a i)
  · rintro ⟨g', hg', a', ha', rfl⟩
    obtain ⟨g, hg, rfl⟩ := Subring.mem_map.mp hg'
    choose a ha hτa using fun i => Subring.mem_map.mp (ha' i)
    refine ⟨g • exteriorPower.ιMulti K n (fun i => KaehlerDifferential.D k K (a i)),
      ⟨g, hg, a, ha, rfl⟩, ?_⟩
    change formMap τ n _ = _
    rw [formMap_smul, formMap_ιMulti]
    congr 2
    funext i
    rw [Function.comp_apply, kaehlerMap_D, ← hτa i]
    rfl

end Transport

namespace Surface

namespace IsCurveContraction

variable {X Y : NormalVariety k} {f : X.toScheme ⟶ Y.toScheme} {E : PrimeDivisor X}
  {p : Y.toScheme} (hf : IsCurveContraction f E p)

include hf

/-! ## The function fields as `k`-algebras -/

/-- The isomorphism `fieldEquiv` of the function fields is the identity on the constants. -/
theorem fieldEquiv_algebraMap_const (c : k) :
    hf.fieldEquiv (algebraMap k (FF Y) c) = algebraMap k (FF X) c := by
  have h1 := Scheme.algebraMap_germ_eq_germToFunctionField (X := Y.toScheme) (U := ⊤)
    (x := f.base (genericPoint X.toScheme)) trivial (Y.toΓ c)
  have h2 := Scheme.algebraMap_germ_eq_germToFunctionField (X := X.toScheme) (U := ⊤)
    (x := genericPoint X.toScheme) trivial (X.toΓ c)
  change hf.fieldEquiv (Y.toScheme.germToFunctionField ⊤ (Y.toΓ c)) =
    X.toScheme.germToFunctionField ⊤ (X.toΓ c)
  have h3 := Scheme.Hom.germ_stalkMap_apply f ⊤ (genericPoint X.toScheme) trivial (Y.toΓ c)
  rw [← h1, ← h2, hf.fieldEquiv_algebraMap (genericPoint X.toScheme), hf.toΓ_apply, h3]
  rfl

/-- The isomorphism `k(Y) ≃ k(X)` of `k`-algebras given by the contraction `f`. -/
def fieldAlgEquiv : FF Y ≃ₐ[k] FF X :=
  AlgEquiv.ofRingEquiv hf.fieldEquiv_algebraMap_const

/-- The isomorphism `fieldAlgEquiv` is `fieldEquiv`. -/
@[simp]
theorem fieldAlgEquiv_apply (φ : FF Y) : hf.fieldAlgEquiv φ = hf.fieldEquiv φ :=
  rfl

/-- Let `x` be a point over `V`. Then `fieldAlgEquiv` maps the local ring of `Y` at `f x` onto the local ring of `X` at `x`. -/
theorem map_stalkSubring (x : X.toScheme) (hx : x ∈ f ⁻¹ᵁ hf.V) :
    (stalkSubring (f.base x)).map (hf.fieldAlgEquiv : FF Y →+* FF X) = stalkSubring x := by
  ext φ
  rw [Subring.mem_map]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    obtain ⟨a, rfl⟩ := RingHom.mem_range.mp hψ
    exact RingHom.mem_range.mpr ⟨f.stalkMap x a, (hf.fieldEquiv_algebraMap x a).symm⟩
  · intro h
    obtain ⟨b, rfl⟩ := RingHom.mem_range.mp h
    refine ⟨algebraMap _ (FF Y) ((hf.stalkEquiv x hx).symm b), RingHom.mem_range_self _ _, ?_⟩
    change hf.fieldEquiv _ = _
    rw [hf.fieldEquiv_algebraMap x]
    exact congrArg (algebraMap _ (FF X)) ((hf.stalkEquiv x hx).apply_symm_apply b)

/-- The isomorphism `fieldAlgEquiv` maps the local ring of `Y` at a prime divisor `P` onto the local ring of `X` at the strict transform of `P`. -/
theorem map_stalkSubring_strictPrime (P : PrimeDivisor Y) :
    (stalkSubring P.1).map (hf.fieldAlgEquiv : FF Y →+* FF X) =
      stalkSubring (hf.strictPrime P).1 := by
  have h := hf.map_stalkSubring (hf.strictPrime P).1 (hf.mem_preimage_V (hf.strictPrime_ne P))
  rwa [hf.map_strictPrime] at h

/-- Each prime divisor `Q` of `Y` is the same divisor as its strict transform, through `fieldAlgEquiv`. -/
theorem sameDivisor_strictPrime (Q : PrimeDivisor Y) :
    SameDivisor hf.fieldAlgEquiv (hf.strictPrime Q) Q := fun φ _ => by
  conv_rhs => rw [← hf.fieldAlgEquiv.apply_symm_apply φ]
  exact (hf.ordAt_fieldEquiv_strictPrime Q _).symm

/-! ## The canonical divisor -/

/-- The additive isomorphism of the rational top forms of `Y` and of `X` given by `fieldAlgEquiv`. -/
def topFormEquiv : TopForm Y ≃+ TopForm X :=
  formEquiv hf.fieldAlgEquiv (hf.dim_Y.trans hf.dim_X.symm)

/-- The isomorphism `topFormEquiv` is semilinear along `fieldAlgEquiv`. -/
theorem topFormEquiv_smul (g : FF Y) (ω : TopForm Y) :
    hf.topFormEquiv (g • ω) = hf.fieldAlgEquiv g • hf.topFormEquiv ω :=
  formEquiv_smul hf.fieldAlgEquiv _ g ω

/-- The isomorphism `topFormEquiv` maps the forms regular on a subring `O` of `k(Y)` onto the forms regular on its image in `k(X)`. -/
theorem map_formLattice (O : Subring (FF Y)) :
    (formLattice O).map hf.topFormEquiv.toAddMonoidHom =
      formLattice (O.map (hf.fieldAlgEquiv : FF Y →+* FF X)) :=
  map_formEquiv_closure hf.fieldAlgEquiv _ O

/-- The pushforward of divisors maps the divisor of a top form `ω` of `X` to the divisor of the corresponding top form of `Y`. -/
theorem isDivOfForm_push {D : Divisor ℤ X} {ω : TopForm X} (h : IsDivOfForm D ω) :
    IsDivOfForm (hf.push D) (hf.topFormEquiv.symm ω) := by
  refine ⟨(map_ne_zero_iff _ hf.topFormEquiv.symm.injective).mpr h.1, fun P g hg => ?_⟩
  have h' := h.2 (hf.strictPrime P) (hf.fieldAlgEquiv g) ((map_ne_zero _).mpr hg)
  have e : ordAt (hf.fieldAlgEquiv g) (hf.strictPrime P) = ordAt g P :=
    hf.ordAt_fieldEquiv_strictPrime P g
  rw [e, ← hf.push_apply] at h'
  rw [← AddSubgroup.mem_map_iff_mem (f := hf.topFormEquiv.toAddMonoidHom)
    hf.topFormEquiv.injective, hf.map_formLattice, hf.map_stalkSubring_strictPrime,
    AddEquiv.coe_toAddMonoidHom, hf.topFormEquiv_smul, AddEquiv.apply_symm_apply]
  exact h'

/-- The canonical divisor `K_Y = f_* K_X` of `Y`: the divisor of the top form of `Y` that corresponds to the top form of `K_X`. -/
def canonicalDivisor (K : CanonicalDivisor X) : CanonicalDivisor Y :=
  ⟨hf.push K.K, hf.topFormEquiv.symm K.ω, hf.isDivOfForm_push K.isDiv⟩

/-- The coefficient of `K_Y` along a prime divisor `P` of `Y` is the coefficient of `K_X` along the strict transform of `P`. -/
theorem canonicalDivisor_apply (K : CanonicalDivisor X) (P : PrimeDivisor Y) :
    (hf.canonicalDivisor K).K P = K.K (hf.strictPrime P) :=
  hf.push_apply _ _

/-! ## The pair on the target -/

/-- The pushforward of an effective divisor is effective. -/
theorem push_nonneg {D : Divisor ℝ X} (h : 0 ≤ D) : 0 ≤ hf.push D :=
  Finsupp.le_def.mpr fun Q => by
    rw [hf.push_apply]
    exact Finsupp.le_def.mp h _

/-- The pair `(Y, f_* Δ)` given by a pair `(X, Δ)`, when each Weil divisor of `Y` is Cartier. Its canonical divisor is `f_* K_X`. -/
def pushPair (P : Pair X) (hYC : ∀ D : Divisor ℤ Y, IsCartier D) : Pair Y where
  K := hf.canonicalDivisor P.K
  Δ := hf.push P.Δ
  nonneg := hf.push_nonneg P.nonneg
  rCartier := isRCartier_of_forall_isCartier_single (fun Q => hYC (Finsupp.single Q 1)) _

/-- The pair model on `Y` given by a pair on `X` and intersection numbers on `X`, when `Y` is projective and each Weil divisor of `Y` is Cartier. -/
def pairModel (P : Pair X) (I : IntersectionData X) (hYC : ∀ D : Divisor ℤ Y, IsCartier D)
    (hY : IsProjective Y) : PairModel k where
  X := Y
  P := hf.pushPair P hYC
  I := hf.intersectionData I hYC
  projective := hY

/-- Each prime divisor `Q` of `Y` is the same divisor as a prime divisor of `X`, its strict transform, with the same coefficient in the boundary. This is the first condition on a minimal model in `IsMinimalModel`. -/
theorem exists_sameDivisor (P : Pair X) (hYC : ∀ D : Divisor ℤ Y, IsCartier D)
    (Q : PrimeDivisor Y) :
    ∃ Q' : PrimeDivisor X, SameDivisor hf.fieldAlgEquiv Q' Q ∧ (hf.pushPair P hYC).Δ Q = P.Δ Q' :=
  ⟨hf.strictPrime Q, hf.sameDivisor_strictPrime Q, hf.push_apply _ _⟩

/-! ## The canonical divisor and the pullback -/

/-- The pushforward of `ℝ`-divisors extends the pushforward of Weil divisors. -/
theorem push_toReal (D : Divisor ℤ X) :
    hf.push D.toReal = (hf.push D).toReal :=
  Finsupp.ext fun P => by rw [hf.push_apply, Divisor.toReal_apply, Divisor.toReal_apply, hf.push_apply]

variable [IsAlgClosed k] (hH : IntersectionNumberBasics k) (hX : IsProjective X)
  (hS : X.IsSmooth) (I : IntersectionData X)

include hH hX hS

/-- With H6, when each Weil divisor of `X` is Cartier and `E · E ≠ 0`, each divisor `D` of `X` is the pullback of its pushforward plus `(D · E / E · E) E`. -/
theorem toReal_eq_pullbackR_add (hYC : ∀ D : Divisor ℤ Y, IsCartier D) (hXC : ∀ D : Divisor ℤ X, IsCartier D)
    (hE2 : I.dot (Finsupp.single E 1) hf.exceptionalCurve ≠ 0) (D : Divisor ℤ X) :
    D.toReal = hf.pullbackR (hf.push D).toReal +
      (I.dot D.toReal hf.exceptionalCurve / I.dot (Finsupp.single E 1) hf.exceptionalCurve) •
        Finsupp.single E 1 := by
  have hR := isRCartier_of_forall_isCartier_single fun P => hXC (Finsupp.single P 1)
  have hdec := hf.eq_pullbackR_pushR_add D.toReal
  rw [hf.push_toReal] at hdec
  have h2 : I.dot D.toReal hf.exceptionalCurve =
      (D.toReal E - hf.pullbackR (hf.push D).toReal E) *
        I.dot (Finsupp.single E 1) hf.exceptionalCurve := by
    conv_lhs => rw [hdec]
    rw [I.dot_add _ _ (hf.isRCartier_pullbackR hYC _) ((hR _).smul _), I.dot_smul _ _ (hR _),
      hf.dot_pullbackR_exceptionalCurve hH hX hS I hYC, zero_add]
  rw [h2, mul_div_cancel_right₀ _ hE2]
  exact hdec

/-- With H6, when each Weil divisor of `X` and of `Y` is Cartier, `E · E = -1` and `K_X · E = -1`, the canonical divisor of `X` is the pullback of the canonical divisor `K_Y = f_* K_X` of `Y` plus `E`. -/
theorem canonical_eq_pullback_add (hYC : ∀ D : Divisor ℤ Y, IsCartier D) (hXC : ∀ D : Divisor ℤ X, IsCartier D)
    (hE : I.dot (Finsupp.single E 1) hf.exceptionalCurve = -1) (K : CanonicalDivisor X)
    (hK : I.dot K.K.toReal hf.exceptionalCurve = -1) :
    K.K = hf.pullback (hf.canonicalDivisor K).K + Finsupp.single E 1 := by
  classical
  show K.K = hf.pullback (hf.push K.K) + _
  have h := hf.toReal_eq_pullbackR_add hH hX hS I hYC hXC (by rw [hE]; norm_num) K.K
  rw [hK, hE, div_self (by norm_num : (-1 : ℝ) ≠ 0), one_smul, hf.pullbackR_toReal hYC] at h
  ext Q
  have hQ := congrArg (fun G : Divisor ℝ X => G Q) h
  simp only [Finsupp.add_apply, Divisor.toReal_apply, Finsupp.single_apply] at hQ
  rw [Finsupp.add_apply, Finsupp.single_apply]
  split_ifs at hQ ⊢ <;> exact_mod_cast hQ

end IsCurveContraction

end Surface

end MinimalModel
