/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.MonomialCentre
import MinimalModel.Toric.Places
import MinimalModel.Toric.ConeTheorem
import MinimalModel.Surface.Points

/-!
# The curve of a wall

The first part of step D3 of milestone S6. Let `σ` and `σ'` be two maximal cones of a fan `Σ` that
meet in a wall `τ = σ ∩ σ'`, and let `u` be the generator of the ray of `σ'` that is not in `σ`.
The orbit closure `V(τ)` is a curve of the toric variety `X_Σ`, and it is rational (Cox, Little and
Schenck, Proposition 3.2.7 and Lemma 6.4.2).

* The lattice part: the lattice points of `τ^⊥` are the multiples of one point `m₀`, with
  `m₀ ∈ S_σ`, `-m₀ ∈ S_σ'` and `⟨m₀, u⟩ < 0` (`Fan.IsWallPair.exists_wallCharacter`). A multiple
  `j • m₀` lies in `S_σ` only for `j ≥ 0` (`Fan.nonneg_of_zsmul_mem_dualMonoid`).
* The residue fields at the orbit points: for cones `τ ≤ σ`, the map `k[S_σ] → κ(x)` to the residue
  field at the point `x` of `U_σ` with the prime `I_τ` extends the map from `k`
  (`Fan.chartResidue_algebraMap`), its kernel is `I_τ` (`Fan.ker_chartResidue`), and each element of
  `κ(x)` is a quotient of two values (`Fan.exists_mul_chartResidue`).
* The curve: the point `x` of `U_σ` with the prime `I_τ` of the wall. The image `t` of `χ^{m₀}` in
  `κ(x)` is transcendental over `k`, and each value of `k[S_σ]` is a polynomial in `t`
  (`Fan.IsWallPair.exists_transcendental`). So `κ(x) = k(t)`, the transcendence degree is one, and
  `x` has height one (`Fan.IsWallPair.height_wallPoint`).

## Main results

* `MinimalModel.Toric.Fan.IsWallPair.wallCurve`: the curve `V(σ ∩ σ')` of a wall.
* `MinimalModel.Toric.Fan.IsWallPair.wallCurve_isRational`: it is a rational curve.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AddMonoidAlgebra Order Polynomial

namespace MinimalModel.Toric

variable {n : ℕ}

/-! ## The lattice of a wall -/

/-- A lattice point that pairs to zero with a cone that spans `N_ℝ` is zero. -/
theorem eq_zero_of_forall_pairing {σ : PointedCone ℝ (NR n)}
    (hspan : Submodule.span ℝ (σ : Set (NR n)) = ⊤) {m : Fin n → ℤ}
    (h : ∀ v ∈ σ, pairing m v = 0) : m = 0 := by
  have hle : Submodule.span ℝ (σ : Set (NR n)) ≤ LinearMap.ker (pairing m) :=
    Submodule.span_le.mpr fun v hv => LinearMap.mem_ker.mpr (h v hv)
  rw [hspan] at hle
  funext i
  have hi := LinearMap.mem_ker.mp (hle (Submodule.mem_top : (Pi.single i 1 : NR n) ∈ ⊤))
  simpa [pairing_apply, Pi.single_apply] using hi

/-- Let `σ` be a cone that spans `N_ℝ`, and let `m₀ ≠ 0` be a point of `S_σ`. A multiple `j • m₀`
lies in `S_σ` only for `j ≥ 0`. -/
theorem nonneg_of_zsmul_mem_dualMonoid {σ : PointedCone ℝ (NR n)}
    (hspan : Submodule.span ℝ (σ : Set (NR n)) = ⊤) {m₀ : Fin n → ℤ} (hm₀ : m₀ ∈ dualMonoid σ)
    (hne : m₀ ≠ 0) {j : ℤ} (hj : j • m₀ ∈ dualMonoid σ) : 0 ≤ j := by
  by_contra hneg
  have hj' : (j : ℝ) < 0 := by exact_mod_cast not_le.mp hneg
  refine hne (eq_zero_of_forall_pairing hspan fun v hv => ?_)
  have h1 : 0 ≤ pairing m₀ v := hm₀ v hv
  have h2 : 0 ≤ pairing (j • m₀) v := hj v hv
  rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul] at h2
  refine le_antisymm ?_ h1
  nlinarith

/-- The sum of two points of `τ^⊥` is in `τ^⊥`. -/
theorem IsPerp.add {τ : PointedCone ℝ (NR n)} {m m' : Fin n → ℤ} (h : IsPerp τ m)
    (h' : IsPerp τ m') : IsPerp τ (m + m') := fun v hv => by
  rw [toNR_add, add_dotProduct, h v hv, h' v hv, add_zero]

/-- A multiple of a point of `τ^⊥` is in `τ^⊥`. -/
theorem IsPerp.zsmul {τ : PointedCone ℝ (NR n)} {m : Fin n → ℤ} (h : IsPerp τ m) (j : ℤ) :
    IsPerp τ (j • m) := fun v hv => by
  rw [toNR_smul, smul_dotProduct, h v hv, smul_zero]

/-- The negative of a point of `τ^⊥` is in `τ^⊥`. -/
theorem IsPerp.neg {τ : PointedCone ℝ (NR n)} {m : Fin n → ℤ} (h : IsPerp τ m) :
    IsPerp τ (-m) := by
  simpa using h.zsmul (-1)

/-- The difference of two points of `τ^⊥` is in `τ^⊥`. -/
theorem IsPerp.sub {τ : PointedCone ℝ (NR n)} {m m' : Fin n → ℤ} (h : IsPerp τ m)
    (h' : IsPerp τ m') : IsPerp τ (m - m') := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

namespace Fan

variable {F : Fan n} {σ σ' : PointedCone ℝ (NR n)}

/-- A lattice point of `(σ ∩ σ')^⊥` that pairs to zero with the generator `u` of the ray of `σ'`
that is not in `σ` is zero: it pairs to zero with each generator of `σ'`, and `σ'` spans `N_ℝ`. -/
theorem WallData.eq_zero_of_isPerp (hw : F.IsWallPair σ σ') (W : F.WallData σ σ')
    {m : Fin n → ℤ} (hm : IsPerp (σ ⊓ σ') m) (h0 : m ⬝ᵥ F.generator W.ray = 0) : m = 0 := by
  have hw' : F.IsWallPair σ' σ :=
    ⟨hw.2.1, hw.1, hw.2.2.1.symm, by rw [inf_comm]; exact hw.2.2.2⟩
  refine eq_zero_of_forall_pairing hw'.span_eq_top fun v hv => ?_
  rw [F.eq_hull_generator hw.isMaximalCone_right.mem] at hv
  refine (eq_of_mem_hull (m := pairing m) (m' := 0) (fun x hx => ?_) hv).trans
    (LinearMap.zero_apply v)
  obtain ⟨ρ, hρ, rfl⟩ := hx
  rw [LinearMap.zero_apply]
  rcases W.eq_or_le ρ hρ with rfl | hle
  · rw [pairing_toNR, h0, Int.cast_zero]
  · exact hm _ ⟨hle (F.toNR_generator_mem ρ), hρ (F.toNR_generator_mem ρ)⟩

/-- **The lattice of a wall.** Let `σ` and `σ'` be two maximal cones that meet in a wall, and let
`u` be the generator of the ray of `σ'` that is not in `σ`. Then there is a lattice point `m₀` with
`m₀ ∈ S_σ`, `-m₀ ∈ S_σ'` and `⟨m₀, u⟩ < 0`, such that the lattice points of `(σ ∩ σ')^⊥` are the
multiples of `m₀`. -/
theorem IsWallPair.exists_wallCharacter (hw : F.IsWallPair σ σ') (W : F.WallData σ σ') :
    ∃ m₀ : Fin n → ℤ, m₀ ∈ dualMonoid σ ∧ -m₀ ∈ dualMonoid σ' ∧ IsPerp (σ ⊓ σ') m₀ ∧
      m₀ ⬝ᵥ F.generator W.ray < 0 ∧ ∀ m, IsPerp (σ ⊓ σ') m → ∃ j : ℤ, m = j • m₀ := by
  set u := F.generator W.ray with hu
  obtain ⟨m₁, hm₁, hgen⟩ : ∃ m₁, IsPerp (σ ⊓ σ') m₁ ∧
      ∀ m, IsPerp (σ ⊓ σ') m → ∃ j : ℤ, m = j • m₁ := by
    let H : AddSubgroup ℤ :=
      { carrier := {d | ∃ m, IsPerp (σ ⊓ σ') m ∧ m ⬝ᵥ u = d}
        add_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a + b, ha.add hb, add_dotProduct a b u⟩
        zero_mem' := ⟨0, isPerp_zero _, zero_dotProduct u⟩
        neg_mem' := by
          rintro _ ⟨a, ha, rfl⟩
          exact ⟨-a, ha.neg, neg_dotProduct a u⟩ }
    obtain ⟨g, hg⟩ := H.isAddCyclic.exists_generator
    obtain ⟨m₁, hm₁, hg1⟩ := g.2
    refine ⟨m₁, hm₁, fun m hm => ?_⟩
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨m ⬝ᵥ u, m, hm, rfl⟩)
    have hj' : j * (g : ℤ) = m ⬝ᵥ u := by
      have h := congrArg Subtype.val hj
      simpa using h
    refine ⟨j, sub_eq_zero.mp (W.eq_zero_of_isPerp hw (hm.sub (hm₁.zsmul j)) ?_)⟩
    rw [sub_dotProduct, smul_dotProduct, hg1, smul_eq_mul, hj', sub_self]
  obtain ⟨ms, hms, hms', hiff, hiff'⟩ :=
    F.exists_separating hw.isMaximalCone_left.mem hw.isMaximalCone_right.mem
  have hmsp : IsPerp (σ ⊓ σ') ms := fun v hv => ((hiff v).mp hv).2
  have hu' : toNR u ∈ σ' := W.ray_le (F.toNR_generator_mem W.ray)
  have hneg : ms ⬝ᵥ u < 0 := by
    have h1 : 0 ≤ toNR (-ms) ⬝ᵥ toNR u := hms' _ hu'
    rw [toNR_dotProduct_toNR, neg_dotProduct, Int.cast_neg, neg_nonneg] at h1
    have h1' : ms ⬝ᵥ u ≤ 0 := by exact_mod_cast h1
    refine lt_of_le_of_ne h1' fun h0 => W.ray_not_le ?_
    have hmem : toNR u ∈ σ ⊓ σ' :=
      (hiff' _).mpr ⟨hu', by rw [pairing_toNR, h0, Int.cast_zero]⟩
    rw [← F.latticeCone_generator W.ray]
    exact latticeCone_singleton_le.mpr hmem.1
  obtain ⟨m₀, hm₀, hm₀u, hgen₀⟩ : ∃ m₀, IsPerp (σ ⊓ σ') m₀ ∧ m₀ ⬝ᵥ u < 0 ∧
      ∀ m, IsPerp (σ ⊓ σ') m → ∃ j : ℤ, m = j • m₀ := by
    obtain ⟨j₁, hj₁⟩ := hgen ms hmsp
    have hne : m₁ ⬝ᵥ u ≠ 0 := by
      intro h
      rw [hj₁, smul_dotProduct, h, smul_zero] at hneg
      exact lt_irrefl _ hneg
    rcases hne.lt_or_gt with h | h
    · exact ⟨m₁, hm₁, h, hgen⟩
    · refine ⟨-m₁, hm₁.neg, by rw [neg_dotProduct]; exact neg_neg_of_pos h, fun m hm => ?_⟩
      obtain ⟨j, rfl⟩ := hgen m hm
      exact ⟨-j, (neg_smul_neg j m₁).symm⟩
  obtain ⟨j₀, hj₀⟩ := hgen₀ ms hmsp
  have hj₀pos : (0 : ℝ) < j₀ := by
    rw [hj₀, smul_dotProduct, smul_eq_mul] at hneg
    have : 0 < j₀ := by nlinarith
    exact_mod_cast this
  refine ⟨m₀, fun v hv => ?_, fun v hv => ?_, hm₀, hm₀u, hgen₀⟩
  · have h : 0 ≤ pairing (j₀ • m₀) v := by
      rw [← hj₀]
      exact hms v hv
    rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul] at h
    exact (mul_nonneg_iff_of_pos_left hj₀pos).mp h
  · have h : 0 ≤ pairing (-(j₀ • m₀)) v := by
      rw [← hj₀]
      exact hms' v hv
    show 0 ≤ pairing (-m₀) v
    rw [map_neg, LinearMap.neg_apply] at h ⊢
    rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul] at h
    nlinarith

/-! ## The residue fields at the orbit points -/

variable (k : Type u) [Field k] (F) (hF : F.cones.Nonempty)

/-- The map from `k[S_σ]` to the residue field of `X_Σ` at the point of `U_σ` with the prime
`I_τ`. -/
def chartResidue (σ : F.Cone) {τ : PointedCone ℝ (NR n)} (hτ : τ ≤ σ.1) :
    AddMonoidAlgebra k (dualMonoid σ.1) →+*
      (F.toNormalVariety k hF).toScheme.residueField (F.chartPoint k hF σ hτ) :=
  ((F.toNormalVariety k hF).toScheme.residue _).hom.comp (F.chartStalkHom k hF σ hτ)

/-- The map `k[S_σ] → κ(x)` extends the map from `k`. -/
theorem chartResidue_algebraMap (σ : F.Cone) {τ : PointedCone ℝ (NR n)} (hτ : τ ≤ σ.1) (c : k) :
    F.chartResidue k hF σ hτ (algebraMap k _ c) =
      (F.toNormalVariety k hF).toResidueField (F.chartPoint k hF σ hτ) c := by
  let A := AddMonoidAlgebra k (dualMonoid σ.1)
  let X := (F.toNormalVariety k hF).toScheme
  let Y := affineToric k σ.1
  let f : Y ⟶ X := F.toricChart k σ
  let y : Y := orbitPoint k hτ
  have : IsOpenImmersion f := F.isOpenImmersion_toricChart k σ
  have hmor : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (F.toNormalVariety k hF).str.appTop ≫
      f.appTop = CommRingCat.ofHom (algebraMap k A) ≫
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv := by
    rw [← Scheme.Hom.comp_appTop]
    change (Scheme.ΓSpecIso _).inv ≫ (F.toricChart k σ ≫ F.toricVarietyHom k).appTop = _
    rw [toricChart_toricVarietyHom]
    exact (Scheme.ΓSpecIso_inv_naturality _).symm
  change X.residue (f y) ((stalkRingEquivOfIsOpenImmersion f y).symm
      (Y.presheaf.germ ⊤ y _root_.trivial
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom (algebraMap k A c)))) =
    X.residue (f y) (X.presheaf.germ ⊤ (f y) _root_.trivial ((F.toNormalVariety k hF).toΓ c))
  congr 1
  rw [RingEquiv.symm_apply_eq]
  change Y.presheaf.germ ⊤ y _root_.trivial ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
      (algebraMap k A c)) =
    f.stalkMap y (X.presheaf.germ ⊤ (f y) _root_.trivial ((F.toNormalVariety k hF).toΓ c))
  refine Eq.trans ?_ (Scheme.Hom.germ_stalkMap_apply f ⊤ y _root_.trivial _).symm
  exact (congrArg (Y.presheaf.germ ⊤ y _root_.trivial) (congrArg (fun g => g.hom c) hmor)).symm

/-- The kernel of the map `k[S_σ] → κ(x)` is the orbit ideal `I_τ`. -/
theorem ker_chartResidue (σ : F.Cone) {τ : PointedCone ℝ (NR n)} (hτ : τ ≤ σ.1) :
    RingHom.ker (F.chartResidue k hF σ hτ) = orbitIdeal k hτ := by
  let _ := (F.chartStalkHom k hF σ hτ).toAlgebra
  have := F.isLocalization_chartStalkHom k hF σ hτ
  ext g
  rw [RingHom.mem_ker]
  have key : ∀ s, (F.toNormalVariety k hF).toScheme.residue (F.chartPoint k hF σ hτ) s = 0 ↔
      s ∈ IsLocalRing.maximalIdeal _ := fun s => IsLocalRing.residue_eq_zero_iff s
  change (F.toNormalVariety k hF).toScheme.residue _ (algebraMap _ _ g) = 0 ↔ _
  rw [key, IsLocalization.AtPrime.to_map_mem_maximal_iff _ (orbitIdeal k hτ) g]

/-- Each element of `κ(x)` is a quotient `ρ a / ρ b` of two values of the map
`ρ : k[S_σ] → κ(x)`. -/
theorem exists_mul_chartResidue (σ : F.Cone) {τ : PointedCone ℝ (NR n)} (hτ : τ ≤ σ.1)
    (z : (F.toNormalVariety k hF).toScheme.residueField (F.chartPoint k hF σ hτ)) :
    ∃ a b, F.chartResidue k hF σ hτ b ≠ 0 ∧
      z * F.chartResidue k hF σ hτ b = F.chartResidue k hF σ hτ a := by
  let _ := (F.chartStalkHom k hF σ hτ).toAlgebra
  have := F.isLocalization_chartStalkHom k hF σ hτ
  let X := (F.toNormalVariety k hF).toScheme
  obtain ⟨s, rfl⟩ := X.residue_surjective (F.chartPoint k hF σ hτ) z
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (orbitIdeal k hτ).primeCompl s
  refine ⟨a, b, ?_, ?_⟩
  · exact ((IsLocalization.map_units _ b).map (X.residue _).hom).ne_zero
  · change X.residue _ s * X.residue _ (algebraMap _ _ (b : AddMonoidAlgebra k (dualMonoid σ.1))) =
      X.residue _ (algebraMap _ _ a)
    rw [← map_mul]
    exact congrArg _ hab

/-! ## The curve of a wall -/

variable {F} {hF}

/-- The first cone of a wall pair, as a cone of the fan. -/
abbrev IsWallPair.cone (hw : F.IsWallPair σ σ') : F.Cone := ⟨σ, hw.isMaximalCone_left.mem⟩

variable (hF) in
/-- The point of `X_Σ` of the wall `σ ∩ σ'` of a wall pair: the point of the chart `U_σ` with the
prime `I_{σ ∩ σ'}`. It is the generic point of the orbit closure `V(σ ∩ σ')`. -/
abbrev IsWallPair.wallPoint (hw : F.IsWallPair σ σ') : (F.toNormalVariety k hF).toScheme :=
  F.chartPoint k hF hw.cone (inf_le_left : σ ⊓ σ' ≤ σ)

variable (hF) in
/-- **The residue field at the wall point is `k(t)`**, for the image `t` of the character `χ^{m₀}`
of a generator `m₀` of the lattice of the wall: `t` is transcendental over `k`, and each value of
`k[S_σ]` is a polynomial in `t`. -/
theorem IsWallPair.transcendental_chartResidue (hw : F.IsWallPair σ σ') (W : F.WallData σ σ')
    {m₀ : Fin n → ℤ} (hm₀σ : m₀ ∈ dualMonoid σ) (hm₀p : IsPerp (σ ⊓ σ') m₀)
    (hm₀u : m₀ ⬝ᵥ F.generator W.ray < 0) (hgen : ∀ m, IsPerp (σ ⊓ σ') m → ∃ j : ℤ, m = j • m₀) :
    letI := ((F.toNormalVariety k hF).toResidueField (hw.wallPoint k hF)).toAlgebra
    Transcendental k (F.chartResidue k hF hw.cone (inf_le_left : σ ⊓ σ' ≤ σ)
        (single (⟨m₀, hm₀σ⟩ : dualMonoid σ) 1)) ∧
      ∀ a, ∃ p : k[X], F.chartResidue k hF hw.cone (inf_le_left : σ ⊓ σ' ≤ σ) a =
        aeval (F.chartResidue k hF hw.cone (inf_le_left : σ ⊓ σ' ≤ σ)
          (single (⟨m₀, hm₀σ⟩ : dualMonoid σ) 1)) p := by
  let _ := ((F.toNormalVariety k hF).toResidueField (hw.wallPoint k hF)).toAlgebra
  have hτ : σ ⊓ σ' ≤ σ := inf_le_left
  let A := AddMonoidAlgebra k (dualMonoid σ)
  let ρA : A →ₐ[k] (F.toNormalVariety k hF).toScheme.residueField (hw.wallPoint k hF) :=
    { F.chartResidue k hF hw.cone hτ with
      commutes' := F.chartResidue_algebraMap k hF hw.cone hτ }
  let e₀ : dualMonoid σ := ⟨m₀, hm₀σ⟩
  let χ : A := single e₀ 1
  have hm₀ne : m₀ ≠ 0 := by
    rintro rfl
    simp at hm₀u
  change Transcendental k (ρA χ) ∧ ∀ a, ∃ p : k[X], ρA a = aeval (ρA χ) p
  refine ⟨?_, fun a => ?_⟩
  · let ψ : k[X] →ₐ[k] A := aeval χ
    have hf : Function.Injective (multiplesHom (dualMonoid σ) e₀) := fun a b hab => by
      have h := congrArg (fun x : dualMonoid σ => (x : Fin n → ℤ) ⬝ᵥ F.generator W.ray) hab
      simp only [multiplesHom_apply, AddSubmonoidClass.coe_nsmul] at h
      rw [smul_dotProduct, smul_dotProduct, nsmul_eq_mul, nsmul_eq_mul] at h
      have h' : (a : ℤ) * (m₀ ⬝ᵥ F.generator W.ray) = (b : ℤ) * (m₀ ⬝ᵥ F.generator W.ray) := h
      exact_mod_cast mul_right_cancel₀ hm₀u.ne h'
    have hψeq : ψ = (mapDomainAlgHom k k (multiplesHom (dualMonoid σ) e₀)).comp
        (toFinsuppIsoAlg k).toAlgHom := by
      refine Polynomial.algHom_ext ?_
      simp [ψ, χ]
    have hinj : Function.Injective ψ := fun p q h => by
      rw [hψeq] at h
      exact (toFinsuppIsoAlg k).injective (mapDomain_injective hf h)
    have hfix : (orbitProj k hτ).comp ψ = ψ := by
      refine Polynomial.algHom_ext ?_
      simp only [AlgHom.comp_apply, ψ, aeval_X, χ]
      simp [orbitProj_single, e₀, hm₀p]
    rintro ⟨p, hp, h0⟩
    refine hp (hinj ?_)
    have h1 : ψ p ∈ RingHom.ker (F.chartResidue k hF hw.cone hτ) := by
      rw [RingHom.mem_ker]
      change ρA (aeval χ p) = 0
      rw [← Polynomial.aeval_algHom_apply]
      exact h0
    rw [F.ker_chartResidue k hF hw.cone hτ, orbitIdeal, RingHom.mem_ker] at h1
    rw [map_zero, ← h1]
    exact (congrArg (fun g => g p) hfix).symm
  · induction a using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
    | add a b ha hb =>
      obtain ⟨p, hp⟩ := ha
      obtain ⟨q, hq⟩ := hb
      exact ⟨p + q, by rw [map_add, map_add, hp, hq]⟩
    | single m c =>
      by_cases hm : IsPerp (σ ⊓ σ') (m : Fin n → ℤ)
      · obtain ⟨j, hj⟩ := hgen m hm
        have hj0 : 0 ≤ j := nonneg_of_zsmul_mem_dualMonoid hw.span_eq_top hm₀σ hm₀ne
          (by rw [← hj]; exact m.2)
        obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
        have hmN : m = N • e₀ := Subtype.ext (by rw [hj, AddSubmonoidClass.coe_nsmul, natCast_zsmul])
        have hs : single m c = c • χ ^ N := by
          rw [hmN, single_pow, one_pow, smul_single, smul_eq_mul, mul_one]
        refine ⟨c • X ^ N, ?_⟩
        rw [hs, map_smul, map_pow, map_smul, map_pow, aeval_X]
      · have h0 : single m c ∈ orbitIdeal k hτ :=
          (single_mem_orbitIdeal_iff k hτ m c).mpr (Or.inr hm)
        rw [← F.ker_chartResidue k hF hw.cone hτ, RingHom.mem_ker] at h0
        exact ⟨0, by change F.chartResidue k hF hw.cone hτ _ = _; rw [h0, map_zero]⟩

variable (hF) in
/-- **The residue field at the wall point is `k(t)`** for an element `t` that is transcendental
over `k`, and each value of `k[S_σ]` is a polynomial in `t`. -/
theorem IsWallPair.exists_transcendental (hw : F.IsWallPair σ σ')
    (hW : Nonempty (F.WallData σ σ')) :
    letI := ((F.toNormalVariety k hF).toResidueField (hw.wallPoint k hF)).toAlgebra
    ∃ t, Transcendental k t ∧ ∀ a, ∃ p : k[X],
      F.chartResidue k hF hw.cone (inf_le_left : σ ⊓ σ' ≤ σ) a = aeval t p := by
  obtain ⟨W⟩ := hW
  obtain ⟨m₀, hm₀σ, -, hm₀p, hm₀u, hgen⟩ := hw.exists_wallCharacter W
  exact ⟨_, hw.transcendental_chartResidue k hF W hm₀σ hm₀p hm₀u hgen⟩

variable (hF) in
/-- If each value of `k[S_σ]` at the wall point is a polynomial in `t`, then `t` generates the
residue field over `k`: each element is a quotient of two values. -/
theorem IsWallPair.adjoin_eq_top (hw : F.IsWallPair σ σ') :
    letI := ((F.toNormalVariety k hF).toResidueField (hw.wallPoint k hF)).toAlgebra
    ∀ {t}, (∀ a, ∃ p : k[X],
      F.chartResidue k hF hw.cone (inf_le_left : σ ⊓ σ' ≤ σ) a = aeval t p) →
      IntermediateField.adjoin k {t} = ⊤ := by
  let _ := ((F.toNormalVariety k hF).toResidueField (hw.wallPoint k hF)).toAlgebra
  intro t hp
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, b, hb, hab⟩ := F.exists_mul_chartResidue k hF hw.cone inf_le_left z
  obtain ⟨p, hpa⟩ := hp a
  obtain ⟨q, hqb⟩ := hp b
  rw [hpa, hqb] at hab
  rw [hqb] at hb
  have hz : z = aeval t p / aeval t q := eq_div_of_mul_eq hb hab
  have hmem : ∀ r : k[X], aeval t r ∈ IntermediateField.adjoin k {t} := fun r =>
    IntermediateField.algebra_adjoin_le_adjoin k {t} (aeval_mem_adjoin_singleton k t)
  rw [hz]
  exact div_mem (hmem p) (hmem q)

variable (hF) in
/-- **The wall point has height one**: its residue field `k(t)` has transcendence degree one over
`k`, so the orbit ideal `I_{σ ∩ σ'}` has coheight one in `k[S_σ]`, and the height of the point in
`X_Σ` is its height in the chart `U_σ`, since both have dimension `n`. -/
theorem IsWallPair.height_wallPoint (hw : F.IsWallPair σ σ') (hW : Nonempty (F.WallData σ σ')) :
    height (hw.wallPoint k hF) = 1 := by
  let _ := ((F.toNormalVariety k hF).toResidueField (hw.wallPoint k hF)).toAlgebra
  obtain ⟨t, ht, hp⟩ := hw.exists_transcendental k hF hW
  have hτ : σ ⊓ σ' ≤ σ := inf_le_left
  have hσ : σ ∈ F.cones := hw.isMaximalCone_left.mem
  let A := AddMonoidAlgebra k (dualMonoid σ)
  let K := (F.toNormalVariety k hF).toScheme.residueField (hw.wallPoint k hF)
  have := (F.rational σ hσ).finiteType_dualMonoid k
  let ρA : A →ₐ[k] K :=
    { F.chartResidue k hF hw.cone hτ with
      commutes' := F.chartResidue_algebraMap k hF hw.cone hτ }
  have hmem : ∀ r : k[X], aeval t r ∈ Algebra.adjoin k (Set.range fun _ : Unit => t) := by
    intro r
    rw [Set.range_const]
    exact aeval_mem_adjoin_singleton k t
  have hb : IsTranscendenceBasis k (fun _ : Unit => t) := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_unique_type_iff.mpr ht, ⟨fun z => ?_⟩⟩
    obtain ⟨a, b, hb, hab⟩ := F.exists_mul_chartResidue k hF hw.cone hτ z
    obtain ⟨p, hpa⟩ := hp a
    obtain ⟨q, hqb⟩ := hp b
    rw [hpa, hqb] at hab
    rw [hqb] at hb
    have h1 := isAlgebraic_algebraMap (A := K)
      (⟨aeval t q, hmem q⟩ : Algebra.adjoin k (Set.range fun _ : Unit => t))
    have h2 := isAlgebraic_algebraMap (A := K)
      (⟨aeval t p, hmem p⟩ : Algebra.adjoin k (Set.range fun _ : Unit => t))
    refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hb) h1 ?_
    rw [mul_comm]
    exact hab ▸ h2
  have htr : Algebra.trdeg k K = 1 := by
    simpa using hb.lift_cardinalMk_eq_trdeg.symm
  obtain ⟨s, hs, hdim⟩ := Algebra.exists_trdeg_eq_and_ringKrullDim_eq ρA
    (F.exists_mul_chartResidue k hF hw.cone hτ)
  have hs1 : s = 1 := by
    rw [htr] at hs
    exact_mod_cast hs.symm
  rw [show RingHom.ker ρA = orbitIdeal k hτ from F.ker_chartResidue k hF hw.cone hτ, hs1] at hdim
  let y : affineToric k σ := orbitPoint k hτ
  have hy : height y = 1 := by
    have h := (ringKrullDim_quotient_affineToric k σ y).symm.trans hdim
    exact_mod_cast h
  have h1 : height y + coheight y = n := by
    have h := height_add_coheight_spec k (CommRingCat.of A) y
    rw [show ringKrullDim (CommRingCat.of A) = n from
      ringKrullDim_dualMonoid k (F.rational σ hσ) (F.stronglyConvex σ hσ)] at h
    exact_mod_cast h
  have h2 := (F.toNormalVariety k hF).height_add_coheight (hw.wallPoint k hF)
  rw [toNormalVariety_dim] at h2
  have h3 : coheight (hw.wallPoint k hF) = coheight y :=
    coheight_isOpenImmersion (F.toricChart k hw.cone) y
  rw [h3] at h2
  rw [hy] at h1
  have hc : coheight y ≠ ⊤ := fun h => by
    rw [h] at h1
    simp at h1
  exact WithTop.add_right_cancel hc (h2.trans h1.symm)

variable (hF) in
/-- **The curve `V(σ ∩ σ')` of a wall** of a fan: the wall point, which has height one. -/
def IsWallPair.wallCurve (hw : F.IsWallPair σ σ') (hW : Nonempty (F.WallData σ σ')) :
    Curve (F.toNormalVariety k hF) :=
  ⟨hw.wallPoint k hF, hw.height_wallPoint k hF hW⟩

variable (hF) in
/-- **The curve of a wall is rational**: its residue field is `k(t)` for a transcendental
element `t`. -/
theorem IsWallPair.wallCurve_isRational (hw : F.IsWallPair σ σ')
    (hW : Nonempty (F.WallData σ σ')) : (hw.wallCurve k hF hW).IsRational := by
  obtain ⟨t, ht, hp⟩ := hw.exists_transcendental k hF hW
  exact ⟨t, ht, hw.adjoin_eq_top k hF hp⟩

end Fan

end MinimalModel.Toric
