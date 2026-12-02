/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.FlopSections
import MinimalModel.Fidelity.FlopSpaceDivisors
import MinimalModel.Fidelity.BlowDownStep
import MinimalModel.Fidelity.SmoothLc
import MinimalModel.Fidelity.AffinePlaneDivisors
import MinimalModel.Fidelity.AffineLine

/-!
# The relative ampleness for the two contractions of the flop

This file shows that the two contractions `f, g : X ⟶ Z` of the small resolution `X` of the projective quadric cone are projective morphisms, and it gives the relatively ample divisors of the flop of the check F4 for S20.

* A local criterion (`MinimalModel.IsRelAmple.of_cover`). Let `f : X ⟶ Z` be a morphism of varieties, and let `X` have the Hartogs property at each point. If `D` is ample on the preimage of each open set of a cover of `Z`, then `D` is ample relative to `f`. The proof multiplies a section of `m D` over `f⁻¹ V'` by a high power of the pull back `ψ` of a function on `Z`: the poles of the section lie in finitely many prime divisors, and `ψ` vanishes on each prime divisor off its nonvanishing locus.
* The torus divisor `G = T(-3, 0, 0, 2, 1) = T s₀ - 3 D₀` (`MinimalModel.flopAmple`) is ample relative to the contraction `f` (`MinimalModel.isRelAmple_flopAmple`). Over a base vertex chart, `f` is an isomorphism onto an affine chart of `X`, where each divisor is principal. Over the apex chart, the preimage is `U₄ ∪ U₅` (`MinimalModel.mem_flopContraction_preimage_apex`), the divisor `D₀` does not meet it, and `G` agrees there with the ample divisor `T s₀`.
* The swap `τ` of `Z` is an isomorphism, so `G` and `T s₀` are also ample relative to the other contraction `g = f ≫ τ` (`MinimalModel.IsRelAmple.comp_isIso`).
* Both contractions are projective (`MinimalModel.isProjectiveHom_flopContraction`, `MinimalModel.isProjectiveHom_flopContraction'`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## A local criterion for relative ampleness -/

section Local

variable {X : NormalVariety k}

/-- A point that specializes to a prime divisor is the prime divisor or the generic point. -/
theorem PrimeDivisor.eq_of_specializes_of_ne {P : PrimeDivisor X} {η : X.toScheme}
    (h : η ⤳ P.1) (hη : η ≠ genericPoint X.toScheme) : η = P.1 := by
  have hle : P.1 ≤ η := h
  by_contra hne
  have hlt : P.1 < η := lt_of_le_not_ge hle fun h' =>
    hne (h.antisymm (Scheme.le_iff_specializes.mp h')).eq
  have hfin : coheight η < ⊤ :=
    lt_of_le_of_lt (coheight_anti hle) (by rw [P.2]; exact ENat.natCast_lt_top 1)
  have h1 := coheight_strictAnti hlt hfin
  rw [P.2] at h1
  have hmax : IsMax η := coheight_eq_zero.mp (ENat.lt_one_iff_eq_zero.mp h1)
  have hg : η ≤ genericPoint X.toScheme := (genericPoint_spec X.toScheme).specializes trivial
  exact hη ((Scheme.le_iff_specializes.mp (hmax hg)).antisymm (Scheme.le_iff_specializes.mp hg)).eq

/-- Only finitely many prime divisors lie off an open set that contains the generic point. -/
theorem finite_primeDivisor_notMem {W : X.toScheme.Opens} (hW : genericPoint X.toScheme ∈ W) :
    {P : PrimeDivisor X | P.1 ∉ W}.Finite := by
  have : AlgebraicGeometry.IsNoetherian X.toScheme :=
    { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }
  obtain ⟨S, hSf, hSc, hSi, hS⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible W.isOpen.isClosed_compl
  have hG : (⋃ t ∈ S, {y : X.toScheme | IsGenericPoint y t}).Finite :=
    hSf.biUnion fun t _ => Set.Subsingleton.finite fun y hy y' hy' => IsGenericPoint.eq hy hy'
  refine (hG.preimage Subtype.val_injective.injOn).subset fun P hP => ?_
  have hmem : P.1 ∈ ⋃₀ S := by
    rw [← hS]
    exact hP
  obtain ⟨t, ht, hPt⟩ := Set.mem_sUnion.mp hmem
  have hgen := (hSi t ht).isGenericPoint_genericPoint (hSc t ht)
  have hsp : (hSi t ht).genericPoint ⤳ P.1 := hgen.specializes hPt
  have hηW : (hSi t ht).genericPoint ∉ W := by
    have h1 : (hSi t ht).genericPoint ∈ (W : Set X.toScheme)ᶜ := by
      rw [hS]
      exact Set.mem_sUnion.mpr ⟨t, ht, hgen.mem⟩
    exact h1
  have hne : (hSi t ht).genericPoint ≠ genericPoint X.toScheme := fun h => by
    rw [h] at hηW
    exact hηW hW
  have heq := PrimeDivisor.eq_of_specializes_of_ne hsp hne
  show P.1 ∈ ⋃ t ∈ S, {y : X.toScheme | IsGenericPoint y t}
  exact Set.mem_biUnion ht (show IsGenericPoint P.1 t by rw [← heq]; exact hgen)

/-- The image of a unit of the stalk at a prime divisor has order zero there. -/
theorem ordAt_algebraMap_eq_zero_of_isUnit (P : PrimeDivisor X)
    {a : X.toScheme.presheaf.stalk P.1} (ha : IsUnit a) :
    ordAt (algebraMap (X.toScheme.presheaf.stalk P.1) (FF X) a) P = 0 := by
  obtain ⟨u, rfl⟩ := ha
  have h1 : algebraMap _ (FF X) (u : X.toScheme.presheaf.stalk P.1) *
      algebraMap _ (FF X) (↑u⁻¹ : X.toScheme.presheaf.stalk P.1) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have h0 := left_ne_zero_of_mul_eq_one h1
  have h0' := right_ne_zero_of_mul_eq_one h1
  have e := ordAt_mul h0 h0' P
  rw [h1, ordAt_one] at e
  have a1 := (mem_stalkSubring_iff P h0).mp (RingHom.mem_range.mpr ⟨_, rfl⟩)
  have a2 := (mem_stalkSubring_iff P h0').mp (RingHom.mem_range.mpr ⟨_, rfl⟩)
  omega

/-- A divisor that is principal on an affine open set `W` is ample on `W`. -/
theorem isAmpleOn_of_isAffineOpen {D : Divisor ℤ X} {W : X.toScheme.Opens} (hW : IsAffineOpen W)
    (hD : IsCartier D) (hφ : ∃ φ, IsDivOn (-D) φ W) : IsAmpleOn D W := by
  obtain ⟨φ, hφ⟩ := hφ
  refine ⟨hD, fun x hx => ⟨1, one_pos, φ, 0, ?_, fun P _ => by simp, ⟨hx, fun P _ => by simp⟩,
    W, hW, ?_⟩⟩
  · rwa [Nat.cast_one, one_smul, zero_sub]
  · ext y
    exact ⟨fun hy => ⟨hy, fun P _ => by simp⟩, fun hy => hy.1⟩

/-- Let `X` have the Hartogs property at each point, and let `D` be ample on the preimage of each open set of a cover of `Z`. Then `D` is ample relative to `f`. -/
theorem IsRelAmple.of_cover {Z : NormalVariety k} (f : X.toScheme ⟶ Z.toScheme)
    (hX : ∀ x : X.toScheme, IsHartogsAt x) {D : Divisor ℤ X} (hD : IsCartier D)
    (h : ∀ z : Z.toScheme, ∃ V' : Z.toScheme.Opens, z ∈ V' ∧ IsAmpleOn D (f ⁻¹ᵁ V')) :
    IsRelAmple D f := by
  classical
  refine ⟨hD, fun V hV => ⟨hD, fun x hx => ?_⟩⟩
  obtain ⟨V', hzV', hV'⟩ := h (f x)
  obtain ⟨m, hm, φ, E₀, hdiv, hE₀, hxE₀, U₀, hU₀, hU₀E⟩ :=
    hV'.2 x (show x ∈ f ⁻¹ᵁ V' from hzV')
  obtain ⟨g, hgle, hxg⟩ := hV.exists_basicOpen_le (V := V ⊓ V')
    ⟨f x, TopologicalSpace.Opens.mem_inf.mpr ⟨(show f x ∈ V from hx), hzV'⟩⟩
    (show f x ∈ V from hx)
  obtain ⟨s, hW'⟩ : ∃ s : Γ(X.toScheme, f ⁻¹ᵁ V),
      f ⁻¹ᵁ Z.toScheme.basicOpen g = X.toScheme.basicOpen s :=
    ⟨_, Scheme.preimage_basicOpen f g⟩
  have hxW : x ∈ X.toScheme.basicOpen s := by
    rw [← hW']
    exact hxg
  have hWV : ∀ y, y ∈ X.toScheme.basicOpen s → y ∈ f ⁻¹ᵁ V := fun y hy =>
    X.toScheme.basicOpen_le s hy
  have hWV' : ∀ y, y ∈ X.toScheme.basicOpen s → y ∈ f ⁻¹ᵁ V' := fun y hy => by
    rw [← hW'] at hy
    exact (TopologicalSpace.Opens.mem_inf.mp (hgle (show f y ∈ Z.toScheme.basicOpen g from hy))).2
  have : Nonempty (f ⁻¹ᵁ V) := ⟨⟨x, hx⟩⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : FF X, ∀ y (hy : y ∈ f ⁻¹ᵁ V),
      algebraMap (X.toScheme.presheaf.stalk y) (FF X)
        (X.toScheme.presheaf.germ (f ⁻¹ᵁ V) y hy s) = ψ :=
    ⟨_, fun y hy => Scheme.algebraMap_germ_eq_germToFunctionField _ hy s⟩
  have hux : IsUnit (X.toScheme.presheaf.germ (f ⁻¹ᵁ V) x hx s) :=
    (Scheme.mem_basicOpen X.toScheme s x hx).mp hxW
  have hψ0 : ψ ≠ 0 := by
    rw [← hψ x hx]
    exact (hux.map (algebraMap (X.toScheme.presheaf.stalk x) (FF X))).ne_zero
  have hnn : ∀ P : PrimeDivisor X, P.1 ∈ f ⁻¹ᵁ V → 0 ≤ ordAt ψ P := fun P hP =>
    (mem_stalkSubring_iff P hψ0).mp (RingHom.mem_range.mpr ⟨_, hψ P.1 hP⟩)
  have hzero : ∀ P : PrimeDivisor X, P.1 ∈ X.toScheme.basicOpen s → ordAt ψ P = 0 :=
    fun P hP => by
      rw [← hψ P.1 (hWV _ hP)]
      exact ordAt_algebraMap_eq_zero_of_isUnit P
        ((Scheme.mem_basicOpen X.toScheme s P.1 (hWV _ hP)).mp hP)
  have hH : ∀ y (hy : y ∈ f ⁻¹ᵁ V), (∀ Q : PrimeDivisor X, Q.1 ⤳ y → ordAt ψ Q = 0) →
      y ∈ X.toScheme.basicOpen s := by
    intro y hy hQ
    obtain ⟨b, hb⟩ := hX y ψ⁻¹ (inv_ne_zero hψ0) fun Q hQy => le_of_eq (by
      rw [← zpow_neg_one, ordAt_zpow hψ0 (-1) Q, hQ Q hQy, mul_zero])
    rw [Scheme.mem_basicOpen X.toScheme s y hy]
    exact IsUnit.of_mul_eq_one b (IsFractionRing.injective (X.toScheme.presheaf.stalk y) (FF X)
      (by rw [map_mul, map_one, hψ y hy, hb, mul_inv_cancel₀ hψ0]))
  have hbad : ∀ P : PrimeDivisor X, P.1 ∈ f ⁻¹ᵁ V → P.1 ∉ X.toScheme.basicOpen s →
      1 ≤ ordAt ψ P := fun P hP hP' => by
    have h0 := hnn P hP
    by_contra hlt
    have hz : ordAt ψ P = 0 := by omega
    exact hP' (hH P.1 hP fun Q hQ => by rw [PrimeDivisor.eq_of_specializes hQ]; exact hz)
  have hηW : genericPoint X.toScheme ∈ X.toScheme.basicOpen s :=
    ((genericPoint_spec X.toScheme).mem_open_set_iff (X.toScheme.basicOpen s).isOpen).mpr
      ⟨x, trivial, hxW⟩
  have hfin := finite_primeDivisor_notMem hηW
  obtain ⟨T, hT⟩ : ∃ T : PrimeDivisor X → ℕ, ∀ P,
      |ordAt φ P| + |(m : ℤ) * D P| ≤ (T P : ℤ) :=
    ⟨fun P => (|ordAt φ P| + |(m : ℤ) * D P|).toNat, fun P => Int.self_le_toNat _⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ P : PrimeDivisor X, P.1 ∉ X.toScheme.basicOpen s →
      |ordAt φ P| + |(m : ℤ) * D P| + 1 ≤ (N : ℤ) := by
    refine ⟨∑ Q ∈ hfin.toFinset, T Q + 1, fun P hP => ?_⟩
    have h1 : T P ≤ ∑ Q ∈ hfin.toFinset, T Q :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hfin.mem_toFinset.mpr hP)
    have h2 : ((T P : ℕ) : ℤ) ≤ ((∑ Q ∈ hfin.toFinset, T Q : ℕ) : ℤ) := Nat.cast_le.mpr h1
    have h3 := hT P
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hψN : ψ ^ (N : ℤ) ≠ 0 := zpow_ne_zero _ hψ0
  have hφ' : ∀ P, ordAt (φ * ψ ^ (N : ℤ)) P = ordAt φ P + N * ordAt ψ P := fun P => by
    rw [ordAt_mul hdiv.1 hψN, ordAt_zpow hψ0]
  have hval : ∀ P : PrimeDivisor X, P.1 ∈ X.toScheme.basicOpen s →
      ordAt (φ * ψ ^ (N : ℤ)) P + (m : ℤ) * D P = E₀ P := fun P hP => by
    have e := hdiv.2 P (hWV' _ hP)
    rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at e
    rw [hφ', hzero P hP]
    linarith
  have hpos : ∀ P : PrimeDivisor X, P.1 ∈ f ⁻¹ᵁ V → P.1 ∉ X.toScheme.basicOpen s →
      1 ≤ ordAt (φ * ψ ^ (N : ℤ)) P + (m : ℤ) * D P := fun P hP hP' => by
    have h1 := hN P hP'
    have h2 := hbad P hP hP'
    have h3 := neg_abs_le (ordAt φ P)
    have h4 := neg_abs_le ((m : ℤ) * D P)
    have h5 : (N : ℤ) ≤ N * ordAt ψ P := le_mul_of_one_le_right (Nat.cast_nonneg N) h2
    rw [hφ']
    linarith
  obtain ⟨E', hE'⟩ : ∃ E' : Divisor ℤ X, ∀ P, E' P =
      if P.1 ∈ f ⁻¹ᵁ V then ordAt (φ * ψ ^ (N : ℤ)) P + (m : ℤ) * D P else 0 := by
    refine ⟨Finsupp.ofSupportFinite (fun P => if P.1 ∈ f ⁻¹ᵁ V then
      ordAt (φ * ψ ^ (N : ℤ)) P + (m : ℤ) * D P else 0) ?_, fun P => rfl⟩
    refine (hfin.union E₀.support.finite_toSet).subset fun P hP => ?_
    by_cases hW : P.1 ∈ X.toScheme.basicOpen s
    · refine Set.mem_union_right _ (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr ?_))
      have hP' := hP
      simp only [Function.mem_support, ne_eq] at hP'
      rw [if_pos (hWV _ hW), hval P hW] at hP'
      exact hP'
    · exact Set.mem_union_left _ hW
  have hdivE' : IsDivOn (E' - (m : ℤ) • D) (φ * ψ ^ (N : ℤ)) (f ⁻¹ᵁ V) :=
    ⟨mul_ne_zero hdiv.1 hψN, fun P hP => by
      rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hE',
        if_pos (show P.1 ∈ f ⁻¹ᵁ V from hP)]
      ring⟩
  have hE'nn : ∀ P : PrimeDivisor X, P.1 ∈ f ⁻¹ᵁ V → 0 ≤ E' P := fun P hP => by
    rw [hE', if_pos hP]
    by_cases hW : P.1 ∈ X.toScheme.basicOpen s
    · rw [hval P hW]
      exact hE₀ P (hWV' _ hW)
    · linarith [hpos P hP hW]
  have hnv : ∀ y, y ∈ nonvanishing E' (f ⁻¹ᵁ V) ↔
      y ∈ (U₀ : Set X.toScheme) ∧ y ∈ X.toScheme.basicOpen s := by
    intro y
    constructor
    · rintro ⟨hy, hyE⟩
      have hys : y ∈ X.toScheme.basicOpen s := hH y hy fun Q hQ => by
        have hQV : Q.1 ∈ f ⁻¹ᵁ V := hQ.mem_open (f ⁻¹ᵁ V).isOpen hy
        by_cases hQs : Q.1 ∈ X.toScheme.basicOpen s
        · exact hzero Q hQs
        · have h1 := hpos Q hQV hQs
          have h2 := hyE Q hQ
          rw [hE', if_pos hQV] at h2
          linarith
      refine ⟨?_, hys⟩
      rw [hU₀E]
      refine ⟨hWV' y hys, fun P hP => ?_⟩
      have hPs : P.1 ∈ X.toScheme.basicOpen s := hP.mem_open (X.toScheme.basicOpen s).isOpen hys
      have h2 := hyE P hP
      rw [hE', if_pos (hWV _ hPs), hval P hPs] at h2
      exact h2
    · rintro ⟨hyU, hys⟩
      rw [hU₀E] at hyU
      refine ⟨hWV y hys, fun P hP => ?_⟩
      have hPs : P.1 ∈ X.toScheme.basicOpen s := hP.mem_open (X.toScheme.basicOpen s).isOpen hys
      rw [hE', if_pos (hWV _ hPs), hval P hPs]
      exact hyU.2 P hP
  have hUaff : IsAffineOpen (U₀ ⊓ X.toScheme.basicOpen s) := by
    have : IsAffine U₀ := hU₀
    have : IsAffineHom (U₀.ι ≫ f) := IsAffineHom.of_comp _ Z.str
    have h := ((hV.basicOpen g).preimage (U₀.ι ≫ f)).image_of_isOpenImmersion U₀.ι
    rwa [Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, hW'] at h
  refine ⟨m, hm, φ * ψ ^ (N : ℤ), E', hdivE', hE'nn,
    (hnv x).mpr ⟨(Set.ext_iff.mp hU₀E x).mpr hxE₀, hxW⟩, U₀ ⊓ X.toScheme.basicOpen s, hUaff, ?_⟩
  ext y
  exact (hnv y).symm

/-- A divisor that is ample relative to `f` is ample relative to `f ≫ e` for an isomorphism `e`. -/
theorem IsRelAmple.comp_isIso {Z Z' : Scheme.{u}} {D : Divisor ℤ X} {f : X.toScheme ⟶ Z}
    (hD : IsRelAmple D f) (e : Z ⟶ Z') [IsIso e] : IsRelAmple D (f ≫ e) :=
  ⟨hD.1, fun V hV => by
    rw [Scheme.Hom.comp_preimage]
    exact hD.2 _ (hV.preimage e)⟩

end Local

/-! ## The flop -/

section Flop

/-- The preimage of the apex chart of `Z` under the contraction is `U₄ ∪ U₅`. -/
theorem mem_flopContraction_preimage_apex (x : FlopX k) :
    x ∈ flopContraction k ⁻¹ᵁ flopBaseOpen k 4 ↔
      x ∈ flopOpen k (flopVertex 4) ∨ x ∈ flopOpen k (flopVertex 5) := by
  have he : ∀ e : Fin 2, flopShiftGen e 4 = flopVertex 4 ∨ flopShiftGen e 4 = flopVertex 5 := by
    decide
  have key : ∀ c : Fin 6, flopShiftGen (flopContrShift c) 4 = flopVertex c →
      x ∈ flopOpen k (flopVertex c) → x ∈ flopContraction k ⁻¹ᵁ flopBaseOpen k 4 := by
    intro c hc hxc
    obtain ⟨y, rfl⟩ := (mem_range_awayι_flopContrS c x).mpr hxc
    exact (flopContraction_awayι_mem_iff c (single_flopBaseGen_mem k 4) y).mpr (by
      rw [flopContrHom_single, flopShift_flopBaseGen_eq, hc]
      exact hxc)
  constructor
  · intro hx
    obtain ⟨c', hc'⟩ := exists_mem_flopOpen x
    obtain ⟨y, rfl⟩ := (mem_range_awayι_flopContrS c' x).mpr hc'
    have h := (flopContraction_awayι_mem_iff c' (single_flopBaseGen_mem k 4) y).mp hx
    rw [flopContrHom_single, flopShift_flopBaseGen_eq] at h
    rcases he (flopContrShift c') with h' | h' <;> rw [h'] at h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (hx | hx)
    · exact key 4 (by decide) hx
    · exact key 5 (by decide) hx

variable (k) in
/-- The torus divisor `G = T(-3, 0, 0, 2, 1) = T s₀ - 3 D₀`. It is ample relative to the contraction `f`, but not ample on `X`. -/
def flopAmple : Divisor ℤ (flopSpace k) :=
  flopTorus k ![-3, 0, 0, 2, 1]

/-- `G = T s₀ - 3 D₀`. -/
theorem flopAmple_apply_zero (P : PrimeDivisor (flopSpace k)) :
    flopAmple k P = flopTorus k (fun x => (flopGenVec 0 x : ℤ)) P -
      3 * Finsupp.single (flopTorusPrime k 0) 1 P := by
  simp only [flopAmple, flopTorus_apply, Fin.sum_univ_five]
  simp [flopGenVec] <;> ring

/-- `G = T s₀ - 3 T g₄ + 3 D₃`, where `g₄ = (1, 0, 0, 1, 0)`. -/
theorem flopAmple_apply_four (P : PrimeDivisor (flopSpace k)) :
    flopAmple k P = flopTorus k (fun x => (flopGenVec 0 x : ℤ)) P -
      3 * flopTorus k (fun x => (flopGenVec 4 x : ℤ)) P +
        3 * Finsupp.single (flopTorusPrime k 3) 1 P := by
  simp only [flopAmple, flopTorus_apply, Fin.sum_univ_five]
  simp [flopGenVec] <;> ring

/-- `G = T s₀ - 3 T g₅ + 3 D₁`, where `g₅ = (1, 1, 0, 0, 0)`. -/
theorem flopAmple_apply_five (P : PrimeDivisor (flopSpace k)) :
    flopAmple k P = flopTorus k (fun x => (flopGenVec 0 x : ℤ)) P -
      3 * flopTorus k (fun x => (flopGenVec 5 x : ℤ)) P +
        3 * Finsupp.single (flopTorusPrime k 1) 1 P := by
  simp only [flopAmple, flopTorus_apply, Fin.sum_univ_five]
  simp [flopGenVec] <;> ring

/-- Let `G = T s₀ - 3 T gₐ + 3 D_b`, and let `D_b` not meet the chart `U_v`. Then `-G` is the divisor of `(x^gₐ / x^gᵥ)³ (x^s₀ / x^gᵥ)⁻¹` on `U_v`. -/
theorem isDivOn_neg_flopAmple_of {v a : Fin 8} {b : Fin 5}
    (hG : ∀ P : PrimeDivisor (flopSpace k), flopAmple k P =
      flopTorus k (fun x => (flopGenVec 0 x : ℤ)) P -
        3 * flopTorus k (fun x => (flopGenVec a x : ℤ)) P +
          3 * Finsupp.single (flopTorusPrime k b) 1 P)
    (hb : flopGenVec v b ≠ 0) :
    ∃ φ, IsDivOn (-flopAmple k) φ (flopOpen k v : Set (FlopX k)) := by
  have h := ((isDivOn_flopRatio (k := k) a v).zpow 3).mul
    ((isDivOn_flopRatio (k := k) 0 v).zpow (-1))
  refine ⟨_, h.1, fun P hP => ?_⟩
  rw [← h.2 P trivial]
  have h0 := flopTorus_gen_eq_zero v hP
  have hbP : Finsupp.single (flopTorusPrime k b) (1 : ℤ) P = 0 := by
    refine Finsupp.single_eq_of_ne' fun h' => hb ((flopTorusPrime_mem_iff (k := k) v b).mp ?_)
    rw [h']
    exact hP
  simp only [Finsupp.neg_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply,
    smul_eq_mul, hG P]
  linarith

/-- Over a base vertex chart of `Z`, the divisor `G` is ample. -/
theorem isAmpleOn_flopAmple_base (c : Fin 4) :
    IsAmpleOn (flopAmple k) (flopContraction k ⁻¹ᵁ flopBaseOpen k c.castSucc) := by
  have h : IsAmpleOn (flopAmple k) (flopOpen k (flopVertex (flopLift c))) := by
    refine isAmpleOn_of_isAffineOpen (isAffineOpen_flopOpen _) (isCartier_flopSpace _) ?_
    fin_cases c
    · exact isDivOn_neg_flopAmple_of (a := 4) (b := 3) flopAmple_apply_four (by decide)
    · exact isDivOn_neg_flopAmple_of (a := 5) (b := 1) flopAmple_apply_five (by decide)
    · exact isDivOn_neg_flopAmple_of (a := 4) (b := 3) flopAmple_apply_four (by decide)
    · exact isDivOn_neg_flopAmple_of (a := 5) (b := 1) flopAmple_apply_five (by decide)
  exact (congrArg (IsAmpleOn (flopAmple k)) (flopContraction_preimage_flopBaseOpen c)).mpr h

/-- Over the apex chart of `Z`, the divisor `G` is ample: the divisor `D₀` does not meet the preimage `U₄ ∪ U₅`, so `G` agrees there with `T s₀`, and near a point of `U_c` the section `x^s_c / x^s₀` has the nonvanishing locus `U_c`. -/
theorem isAmpleOn_flopAmple_apex :
    IsAmpleOn (flopAmple k) (flopContraction k ⁻¹ᵁ flopBaseOpen k 4) := by
  refine ⟨isCartier_flopSpace _, fun x hx => ?_⟩
  have hD0 : ∀ P : PrimeDivisor (flopSpace k), P.1 ∈ flopContraction k ⁻¹ᵁ flopBaseOpen k 4 →
      Finsupp.single (flopTorusPrime k 0) (1 : ℤ) P = 0 := fun P hP =>
    Finsupp.single_eq_of_ne' fun h => by
      rw [← h] at hP
      rcases (mem_flopContraction_preimage_apex (flopTorusPrime k 0).1).mp hP with h' | h' <;>
        exact absurd ((flopTorusPrime_mem_iff (k := k) _ 0).mp h') (by decide)
  obtain ⟨c, hc, hxc⟩ : ∃ c : Fin 6, (c = 4 ∨ c = 5) ∧ x ∈ flopOpen k (flopVertex c) := by
    rcases (mem_flopContraction_preimage_apex x).mp hx with h | h
    · exact ⟨4, Or.inl rfl, h⟩
    · exact ⟨5, Or.inr rfl, h⟩
  have hcW : ∀ y, y ∈ flopOpen k (flopVertex c) →
      y ∈ flopContraction k ⁻¹ᵁ flopBaseOpen k 4 := fun y hy =>
    (mem_flopContraction_preimage_apex y).mpr (by
      rcases hc with rfl | rfl
      · exact Or.inl hy
      · exact Or.inr hy)
  have hN : ∀ y, y ∈ nonvanishing (flopTorus k (fun x => (flopGenVec (flopVertex c) x : ℤ)))
      (flopContraction k ⁻¹ᵁ flopBaseOpen k 4 : Set (FlopX k)) ↔ y ∈ flopOpen k (flopVertex c) :=
    fun y =>
      ⟨fun hy => (mem_flopOpen_iff_forall (flopVertex c) y).mpr hy.2,
        fun hy => ⟨hcW y hy, (mem_flopOpen_iff_forall (flopVertex c) y).mp hy⟩⟩
  have hdiv := isDivOn_flopRatio (k := k) (flopVertex c) 0
  refine ⟨1, one_pos, flopRatio k (flopVertex c) 0,
    flopTorus k (fun x => (flopGenVec (flopVertex c) x : ℤ)), ⟨hdiv.1, fun P hP => ?_⟩,
    fun P _ => flopTorus_nonneg _ P, (hN x).mpr hxc, flopOpen k (flopVertex c),
    isAffineOpen_flopOpen c, ?_⟩
  · rw [← hdiv.2 P trivial, Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.smul_apply,
      Nat.cast_one, one_smul, flopAmple_apply_zero, hD0 P hP, mul_zero, sub_zero]
  · ext y
    exact (hN y).symm

/-- The divisor `G = T s₀ - 3 D₀` is ample relative to the contraction `f`. -/
theorem isRelAmple_flopAmple : IsRelAmple (flopAmple k) (flopContraction k) := by
  refine IsRelAmple.of_cover (X := flopSpace k) (Z := flopBase k) (flopContraction k)
    (isHartogsAt_flopSpace k) (isCartier_flopSpace _) fun z => ?_
  obtain ⟨i, hi⟩ := exists_mem_flopBaseOpen z
  refine ⟨flopBaseOpen k i, hi, ?_⟩
  fin_cases i
  · exact isAmpleOn_flopAmple_base 0
  · exact isAmpleOn_flopAmple_base 1
  · exact isAmpleOn_flopAmple_base 2
  · exact isAmpleOn_flopAmple_base 3
  · exact isAmpleOn_flopAmple_apex

/-- The divisor `G` is ample relative to the other contraction `g = f ≫ τ`. -/
theorem isRelAmple_flopAmple' : IsRelAmple (flopAmple k) (flopContraction' k) :=
  isRelAmple_flopAmple.comp_isIso (flopBaseSwap k)

/-- The ample divisor `T s₀` is ample relative to the contraction `f`. -/
theorem isRelAmple_flopTorus_flopContraction :
    IsRelAmple (flopTorus k (fun x => (flopGenVec 0 x : ℤ))) (flopContraction k) :=
  IsRelAmple.of_str (X := flopSpace k) (Z := flopBase k) _ isRelAmple_flopTorus

/-- The ample divisor `T s₀` is ample relative to the other contraction `g`. -/
theorem isRelAmple_flopTorus_flopContraction' :
    IsRelAmple (flopTorus k (fun x => (flopGenVec 0 x : ℤ))) (flopContraction' k) :=
  IsRelAmple.of_str (X := flopSpace k) (Z := flopBase k) _ isRelAmple_flopTorus

/-- The contraction `f` is a projective morphism. -/
theorem isProjectiveHom_flopContraction :
    IsProjectiveHom (X := flopSpace k) (flopContraction k) :=
  ⟨isProper_flopContraction k, _, isRelAmple_flopAmple⟩

/-- The other contraction `g` is a projective morphism. -/
theorem isProjectiveHom_flopContraction' :
    IsProjectiveHom (X := flopSpace k) (flopContraction' k) :=
  ⟨(inferInstance : IsProper (flopContraction' k)), _, isRelAmple_flopAmple'⟩

end Flop

end MinimalModel
