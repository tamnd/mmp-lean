/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.WallIntersection
import MinimalModel.Toric.IntersectionData
import MinimalModel.Toric.ConeTheorem
import MinimalModel.Toric.FlipLink
import MinimalModel.Toric.ConeClosed
import MinimalModel.Toric.Projective

/-!
# The nef cone and the cone of curves of a toric variety

Step D4 of milestone S6. Let `Σ` be a projective simplicial fan, and let `k` be algebraically
closed of characteristic zero. The toric variety `X_Σ` has the intersection data of step D2
(`Fan.intersectionData`). This file compares it with the combinatorial nef cone and the
combinatorial cone theorem of the fan (`Fan.IsNef`, `Fan.coneTheorem`).

* Positivity: let `D ≥ 0` be a divisor that vanishes along each prime divisor through a curve
  `C`. Then each intersection number of `D` with `C` is nonnegative
  (`MinimalModel.IsIntersectionNumber.nonneg`). The proof is the proof of uniqueness, with an
  inequality at each place in place of an equality.
* The divisors `D_ρ`: a curve lies in the chart `U_σ` of a maximal cone `σ`, and `D_ρ` does not
  meet `U_σ` for a ray `ρ` outside `σ`. So `D_ρ · C ≥ 0` for these rays
  (`Fan.dotLinear_single_nonneg`).
* The nef cone: a torus-invariant `ℝ`-divisor `E` is nef on `X_Σ` exactly when its support
  function is convex (`Fan.isNef_toRDivisor_iff`). If `φ` is convex, then `φ ≤ m_σ`, and
  `E + div χ^{m_σ}` is a nonnegative combination of the `D_ρ` with `ρ` outside `σ`. Conversely,
  the wall degree of `E` is a positive multiple of `E · V(σ ∩ σ')`
  (`Fan.IsWallPair.degree_eq_mul_dot`, from step D3), and the combinatorial cone theorem applies.
* The geometric cone theorem: the cone of curves `NE(X_Σ)` is the cone of the classes of the
  finitely many curves `V(σ ∩ σ')` of the walls (`Fan.coneOfCurves_eq_hull`), and an
  `ℝ`-divisor is nef exactly when it is nonnegative on them (`Fan.isNef_iff_forall_wallCurves`).
  The class of a curve `C` is determined by its degrees `D_ρ · C`. If these degrees are not in the
  cone of the degrees of the wall curves, Farkas' lemma gives a torus-invariant divisor that is
  nonnegative on the wall curves and negative on `C`. It is nef by the combinatorial cone theorem,
  a contradiction.

## Main results

* `MinimalModel.IsIntersectionNumber.nonneg`: positivity of intersection numbers.
* `MinimalModel.Toric.Fan.isNef_toRDivisor_iff`: the nef cone of `X_Σ` and the nef cone of the
  fan.
* `MinimalModel.Toric.Fan.coneOfCurves_eq_hull`: the geometric cone theorem.
* `MinimalModel.Toric.Fan.isNef_iff_forall_wallCurves`: the nef test on the wall curves.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Order WithZero

namespace MinimalModel

section Positivity

variable {k : Type u} [Field k] {X : NormalVariety k}

attribute [local instance] NormalVariety.residueFieldAlgebra

/-- **Intersection numbers are nonnegative** for an effective divisor `D` that vanishes along each
prime divisor through the curve `C`. Let `g` move `D`. Then `g` has order zero along the prime
divisors through `C`, so `g⁻¹` is the image of a unit `a` at `C`. At a place `w` with centre `p` and
local equation `s`, the function `s / g` has order `D ≥ 0` near `p`, so it is regular at `p`, and
`w(s a) ≤ 1`. So `log w(a) ≤ e w`, and the product formula gives `0 ≤ Σ e w`. -/
theorem IsIntersectionNumber.nonneg [IsAlgClosed k] [CharZero k] {C : Curve X}
    (hC : C.IsOneVar) {D : Divisor ℤ X} {d : ℤ} (hd : IsIntersectionNumber D C d)
    (hD : ∀ Q, 0 ≤ D Q) (hDC : ∀ Q : PrimeDivisor X, Q.1 ⤳ C.1 → D Q = 0) : 0 ≤ d := by
  obtain ⟨hess, htr⟩ := hC
  have := hess
  obtain ⟨g, hg, e, hfin, rfl, hloc⟩ := hd
  rcases isEmpty_or_nonempty (Place C) with hE | hN
  · rw [finsum_of_isEmpty]
  obtain ⟨w₀⟩ := hN
  -- The function `g⁻¹` has order zero along each prime divisor through `C`.
  have hr : ∀ Q : PrimeDivisor X, Q.1 ⤳ C.1 → ordAt g⁻¹ Q = 0 := fun Q hQ => by
    obtain ⟨p₀, h₀, -, U₀, hU₀, s₀, hs₀, hD₀, -⟩ := hloc w₀
    have e₀ := hD₀ Q ((hQ.trans h₀).mem_open U₀.isOpen hU₀)
    rw [ordAt_algebraMap_eq_zero_of_specializes hs₀ hQ, hDC Q hQ] at e₀
    rw [ordAt_inv hg]
    omega
  obtain ⟨a, ha, hag⟩ := exists_isUnit_algebraMap_eq C.1 (inv_ne_zero hg) hr
  have hρa : (X.toScheme.residue C.1).hom a ≠ 0 := (ha.map (X.toScheme.residue C.1).hom).ne_zero
  -- At each place `w`, the order of `a` is at most `e w`.
  have hle : ∀ w : Place C, log (w.1 ((X.toScheme.residue C.1).hom a)) ≤ e w := by
    intro w
    obtain ⟨p, h, hc, U, hpU, s, hs, hDs, hw⟩ := hloc w
    have hs0 : algebraMap _ (FF X) s ≠ 0 := (hs.map (algebraMap _ (FF X))).ne_zero
    obtain ⟨b, hb⟩ := exists_algebraMap_stalk_eq_of_ordAt_nonneg p
      (f := algebraMap _ (FF X) s * g⁻¹) fun Q hQ => by
        rw [ordAt_mul hs0 (inv_ne_zero hg), ordAt_inv hg, ← hDs Q (hQ.mem_open U.isOpen hpU)]
        have := hD Q
        omega
    have hst : (X.toScheme.presheaf.stalkSpecializes h).hom b = s * a := by
      refine IsFractionRing.injective (X.toScheme.presheaf.stalk C.1) (FF X) ?_
      rw [algebraMap_stalkSpecializes h b, hb, map_mul, hag]
    have h1 : w.1 ((X.toScheme.residue C.1).hom ((X.toScheme.presheaf.stalkSpecializes h).hom b))
        ≤ 1 := hc.1 b
    rw [hst, map_mul, map_mul, hw] at h1
    obtain ⟨m, hm⟩ : ∃ m : ℤ, w.1 ((X.toScheme.residue C.1).hom a) = exp m :=
      ⟨_, (exp_log ((Valuation.ne_zero_iff _).mpr hρa)).symm⟩
    rw [hm, ← exp_add, ← exp_zero, exp_le_exp] at h1
    rw [hm, log_exp]
    omega
  -- Each place has degree one, and the product formula gives `0 ≤ d`.
  have hdeg : ∀ w : Place C, w.degree = 1 := Curve.IsOneVar.degree_eq_one ⟨hess, htr⟩
  have hprod : ∑ᶠ w : Place C, log (w.1 ((X.toScheme.residue C.1).hom a)) = 0 :=
    Valuation.finsum_log_eq_zero htr hρa
  have hfin' : (Function.support fun w : Place C =>
      log (w.1 ((X.toScheme.residue C.1).hom a))).Finite :=
    (Curve.IsOneVar.finite_ne_one ⟨hess, htr⟩ hρa).subset fun w hw h1 =>
      hw (by simp only [h1, log_one])
  have hsum : 0 ≤ ∑ᶠ w, (e w - log (w.1 ((X.toScheme.residue C.1).hom a))) :=
    finsum_nonneg fun w => sub_nonneg.mpr (hle w)
  rw [finsum_sub_distrib hfin hfin', hprod, sub_zero] at hsum
  simp only [hdeg, Nat.cast_one, mul_one]
  exact hsum

end Positivity

namespace Toric.Fan

attribute [local instance] NormalVariety.residueFieldAlgebra

variable {n : ℕ} (k : Type u) [Field k] {F : Fan n} (hF : F.cones.Nonempty)

/-! ## Torus-invariant divisors and charts -/

/-- The integer divisor `c D_ρ` with real coefficients is `c D_ρ`. -/
theorem toReal_nsmul_single (c : ℕ) (ρ : F.Ray) :
    TDivisor.toReal F (c • Finsupp.single ρ (1 : ℤ)) = (c : ℝ) • Finsupp.single ρ (1 : ℝ) := by
  ext ρ'
  rw [TDivisor.toReal_apply]
  by_cases hρ : ρ = ρ' <;> simp [hρ]

/-- The `ℝ`-divisor of `r D_ρ` is `r D_ρ`. -/
theorem toRDivisor_single (ρ : F.Ray) (r : ℝ) :
    F.toRDivisor k hF (Finsupp.single ρ r) = Finsupp.single (F.rayDivisor k hF ρ) r := by
  rw [toRDivisor, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Each point of `X_Σ` lies in the chart `U_σ` of a maximal cone `σ`. -/
theorem exists_isMaximalCone_mem_range (x : (F.toNormalVariety k hF).toScheme) :
    ∃ σ : F.Cone, F.IsMaximalCone σ.1 ∧ x ∈ Set.range (F.toricChart k σ) := by
  obtain ⟨τ, y, rfl⟩ := F.exists_toricChart_eq k x
  obtain ⟨σ, hle, hmax⟩ := F.exists_le_isMaximalCone τ.2
  let σc : F.Cone := ⟨σ, hmax.mem⟩
  refine ⟨σc, hmax, affineToricMap k (σ := σc.1) hle y, ?_⟩
  rw [← F.affineToricMap_toricChart k (σ := σc) hle, Scheme.Hom.comp_apply]

/-! ## Linearity of the intersection data -/

variable [IsAlgClosed k] [CharZero k] (h : F.IsProjectiveFan) (hs : F.IsSimplicialFan)

/-- The intersection numbers of `X_Σ` add, for all `ℝ`-divisors. -/
theorem intersectionData_dot_add (D D' : Divisor ℝ (F.toNormalVariety k hF))
    (C : Curve (F.toNormalVariety k hF)) :
    (intersectionData k hF h hs).dot (D + D') C =
      (intersectionData k hF h hs).dot D C + (intersectionData k hF h hs).dot D' C := by
  simp only [intersectionData, intersectionDataOfGenerators_dot, map_add, add_mul,
    Finset.sum_add_distrib]

/-- The intersection numbers of `X_Σ` scale, for all `ℝ`-divisors. -/
theorem intersectionData_dot_smul (r : ℝ) (D : Divisor ℝ (F.toNormalVariety k hF))
    (C : Curve (F.toNormalVariety k hF)) :
    (intersectionData k hF h hs).dot (r • D) C = r * (intersectionData k hF h hs).dot D C := by
  simp only [intersectionData, intersectionDataOfGenerators_dot, map_smul, smul_eq_mul, mul_assoc,
    Finset.mul_sum]

/-- The intersection number `E · C` of a torus-invariant `ℝ`-divisor `E` with a curve `C`, as a
linear form in `E`. -/
def dotLinear (C : Curve (F.toNormalVariety k hF)) : F.TDivisor ℝ →ₗ[ℝ] ℝ where
  toFun E := (intersectionData k hF h hs).dot (F.toRDivisor k hF E) C
  map_add' E E' := by rw [map_add, intersectionData_dot_add]
  map_smul' r E := by rw [map_smul, intersectionData_dot_smul, RingHom.id_apply, smul_eq_mul]

theorem dotLinear_apply (C : Curve (F.toNormalVariety k hF)) (E : F.TDivisor ℝ) :
    dotLinear k hF h hs C E = (intersectionData k hF h hs).dot (F.toRDivisor k hF E) C :=
  rfl

/-- `E · C = Σ_ρ a_ρ (D_ρ · C)` for `E = Σ a_ρ D_ρ`. -/
theorem dotLinear_eq_sum (C : Curve (F.toNormalVariety k hF)) (E : F.TDivisor ℝ) :
    dotLinear k hF h hs C E = ∑ ρ, E ρ * dotLinear k hF h hs C (Finsupp.single ρ 1) := by
  classical
  have hE : E = ∑ ρ, E ρ • Finsupp.single ρ (1 : ℝ) := by
    ext ρ'
    simp
  calc dotLinear k hF h hs C E = dotLinear k hF h hs C (∑ ρ, E ρ • Finsupp.single ρ (1 : ℝ)) :=
        congrArg _ hE
    _ = ∑ ρ, E ρ * dotLinear k hF h hs C (Finsupp.single ρ 1) := by
        simp only [map_sum, map_smul, smul_eq_mul]

/-- For a torus-invariant Cartier divisor `D`, the value `D · C` of the intersection data is the
intersection number of `D` with `C`. -/
theorem dotLinear_toReal {D : F.TDivisor ℤ} (hD : F.IsCartier D)
    {C : Curve (F.toNormalVariety k hF)} {d : ℤ}
    (hd : IsIntersectionNumber (F.toDivisor k hF D) C d) :
    dotLinear k hF h hs C (TDivisor.toReal F D) = d := by
  rw [dotLinear_apply, F.toRDivisor_toReal k hF]
  exact intersectionData_dot_eq k hF h hs (F.isCartier_toDivisor k hF hD) hd

/-- The divisor of a character has intersection number zero with each curve. -/
theorem dotLinear_charDivisor (m : Fin n → ℤ) (C : Curve (F.toNormalVariety k hF)) :
    dotLinear k hF h hs C (TDivisor.toReal F (F.charDivisor m)) = 0 := by
  have hP : IsPrincipal (F.toDivisor k hF (F.charDivisor m)) := ⟨_, F.isDivOn_character k hF m⟩
  have hd : IsIntersectionNumber (F.toDivisor k hF (F.charDivisor m)) C 0 :=
    (isIntersectionNumber_zero fun w => h.exists_isPlaceCentre k hF w).of_isPrincipal_sub
      (by rwa [sub_zero])
  rw [dotLinear_apply, F.toRDivisor_toReal k hF,
    intersectionData_dot_eq k hF h hs hP.isCartier hd, Int.cast_zero]

/-- The divisor `Σ_ρ m(u_ρ) D_ρ` of a real linear form `m` has intersection number zero with each
curve: it is a real combination of divisors of characters. -/
theorem sum_mul_dotLinear_single_eq_zero (m : NR n →ₗ[ℝ] ℝ) (C : Curve (F.toNormalVariety k hF)) :
    ∑ ρ, m (toNR (F.generator ρ)) * dotLinear k hF h hs C (Finsupp.single ρ 1) = 0 := by
  classical
  set v : F.Ray → ℝ := fun ρ => dotLinear k hF h hs C (Finsupp.single ρ 1) with hv
  have h1 : ∀ i : Fin n, ∑ ρ : F.Ray, (F.generator ρ i : ℝ) * v ρ = 0 := fun i => by
    rw [← dotLinear_charDivisor k hF h hs (fun j => if i = j then 1 else 0) C, dotLinear_eq_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [TDivisor.toReal_apply, charDivisor_apply]
    congr 2
    simp [dotProduct]
  calc ∑ ρ, m (toNR (F.generator ρ)) * v ρ
      = ∑ ρ, ∑ i, (F.generator ρ i : ℝ) * (m fun j => if i = j then 1 else 0) * v ρ := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [LinearMap.pi_apply_eq_sum_univ m, Finset.sum_mul]
        rfl
    _ = ∑ i, (m fun j => if i = j then 1 else 0) * ∑ ρ, (F.generator ρ i : ℝ) * v ρ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ρ _ => by ring
    _ = 0 := by simp only [h1, mul_zero, Finset.sum_const_zero]

/-- **The divisor `D_ρ` is nonnegative on a curve that it does not meet.** Let the curve `C` lie in
the chart `U_σ`, and let `ρ` be a ray outside `σ`. Then `D_ρ` does not meet `U_σ`, and
`D_ρ · C ≥ 0`. A positive multiple of `D_ρ` is Cartier, since the fan is simplicial. -/
theorem dotLinear_single_nonneg {σ : F.Cone} {C : Curve (F.toNormalVariety k hF)}
    (hC : C.1 ∈ Set.range (F.toricChart k σ)) {ρ : F.Ray} (hρ : ¬ρ.1 ≤ σ.1) :
    0 ≤ dotLinear k hF h hs C (Finsupp.single ρ 1) := by
  classical
  obtain ⟨c, hc, hcC⟩ := F.isQCartier_of_isSimplicialFan hs (Finsupp.single ρ 1)
  obtain ⟨d, hd⟩ := exists_isIntersectionNumber k hF h (F.isCartier_toDivisor k hF hcC) C
  have hpos : 0 ≤ d := by
    refine hd.nonneg (isOneVar_curve k hF C) (fun Q => ?_) fun Q hQ => ?_
    · by_cases hQ : ∃ ρ', F.rayDivisor k hF ρ' = Q
      · obtain ⟨ρ', rfl⟩ := hQ
        rw [toDivisor_rayDivisor, Finsupp.smul_apply, Finsupp.single_apply]
        split_ifs <;> simp
      · exact (F.toDivisor_of_forall_ne k hF _ Q fun ρ' e => hQ ⟨ρ', e.symm⟩).ge
    · have hQσ : Q.1 ∈ (F.toricChart k σ).opensRange :=
        hQ.mem_open (F.toricChart k σ).opensRange.isOpen (Scheme.Hom.mem_opensRange.mpr hC)
      by_cases hQ' : ∃ ρ', F.rayDivisor k hF ρ' = Q
      · obtain ⟨ρ', rfl⟩ := hQ'
        have hρ' : ρ'.1 ≤ σ.1 :=
          (F.rayPoint_mem_range_toricChart_iff k ρ' σ).mp (Scheme.Hom.mem_opensRange.mp hQσ)
        have hne : ρ ≠ ρ' := fun e => hρ (e ▸ hρ')
        rw [toDivisor_rayDivisor, Finsupp.smul_apply]
        simp [hne]
      · exact F.toDivisor_of_forall_ne k hF _ Q fun ρ' e => hQ' ⟨ρ', e.symm⟩
  have e := dotLinear_toReal k hF h hs hcC hd
  rw [toReal_nsmul_single, map_smul, smul_eq_mul] at e
  have hc' : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have : 0 ≤ (c : ℝ) * dotLinear k hF h hs C (Finsupp.single ρ 1) := by
    rw [e]
    exact_mod_cast hpos
  exact (mul_nonneg_iff_of_pos_left hc').mp this

/-! ## The nef cone -/

/-- **A nef torus-invariant divisor is nef on `X_Σ`.** Let `C` lie in the chart of a maximal cone
`σ`, and let `m_σ` be the linear form of the support function `φ` on `σ`. Since `φ` is convex,
`φ ≤ m_σ`. So `E + div χ^{m_σ} = Σ_ρ (m_σ(u_ρ) - φ(u_ρ)) D_ρ` has nonnegative coefficients, which
vanish on the rays of `σ`, and its intersection number with `C` is `E · C`. -/
theorem IsNef.dotLinear_nonneg {E : F.TDivisor ℝ} (hE : F.IsNef E)
    (C : Curve (F.toNormalVariety k hF)) : 0 ≤ dotLinear k hF h hs C E := by
  obtain ⟨σ, hmax, hCσ⟩ := F.exists_isMaximalCone_mem_range k hF C.1
  obtain ⟨φ, ⟨hφs, hφρ⟩, hcc⟩ := hE
  obtain ⟨m, hm⟩ := hφs σ.1 σ.2
  have hc := h.1
  have hle : ∀ x, φ x ≤ m x := le_of_span_eq_top hc (fun τ hτ => F.isClosed_of_mem hτ) hφs
    (fun τ τ' hw => isConvexAcross_of_concaveOn hc hφs hcc hw)
    (span_eq_top_of_coneDim_eq (hmax.coneDim_eq hc)) hm
  have h0 := sum_mul_dotLinear_single_eq_zero k hF h hs m C
  have hsum : dotLinear k hF h hs C E = ∑ ρ, (E ρ + m (toNR (F.generator ρ))) *
      dotLinear k hF h hs C (Finsupp.single ρ 1) := by
    rw [dotLinear_eq_sum]
    simp only [add_mul, Finset.sum_add_distrib, h0, add_zero]
  rw [hsum]
  refine Finset.sum_nonneg fun ρ _ => ?_
  have h1 := hφρ ρ
  by_cases hρ : ρ.1 ≤ σ.1
  · have h2 := hm _ (hρ (F.toNR_generator_mem ρ))
    rw [show E ρ + m (toNR (F.generator ρ)) = 0 by linarith, zero_mul]
  · exact mul_nonneg (by linarith [hle (toNR (F.generator ρ))])
      (dotLinear_single_nonneg k hF h hs hCσ hρ)

variable {σ σ' : PointedCone ℝ (NR n)}

/-- The wall degree, as a linear form. -/
def WallData.degreeLinear (W : F.WallData σ σ') : F.TDivisor ℝ →ₗ[ℝ] ℝ where
  toFun := W.degree
  map_add' D D' := by
    simp only [WallData.degree, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r D := by
    simp only [WallData.degree, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The wall degree is a positive multiple of the intersection number** with the curve of the
wall, for each torus-invariant `ℝ`-divisor. For a Cartier divisor this is step D3. A positive
multiple of each `D_ρ` is Cartier, and both sides are linear. -/
theorem IsWallPair.degree_eq_mul_dot (hw : F.IsWallPair σ σ') (W : F.WallData σ σ') :
    ∃ q : ℝ, 0 < q ∧ ∀ E : F.TDivisor ℝ, W.degree E =
      q * (intersectionData k hF h hs).dot (F.toRDivisor k hF E) (hw.wallCurve k hF ⟨W⟩) := by
  obtain ⟨q, hq, hD⟩ := hw.isIntersectionNumber_wallCurve k hF W
  refine ⟨q, Int.cast_pos.mpr hq, fun E => ?_⟩
  have hlin : W.degreeLinear = (q : ℝ) • dotLinear k hF h hs (hw.wallCurve k hF ⟨W⟩) := by
    refine Finsupp.basisSingleOne.ext fun ρ => ?_
    rw [Finsupp.coe_basisSingleOne, LinearMap.smul_apply, smul_eq_mul]
    obtain ⟨c, hc, hcC⟩ := F.isQCartier_of_isSimplicialFan hs (Finsupp.single ρ 1)
    obtain ⟨d, hd, hdeg⟩ := hD _ hcC
    have e := dotLinear_toReal k hF h hs hcC hd
    change W.degreeLinear _ = _ at hdeg
    rw [toReal_nsmul_single, map_smul, smul_eq_mul] at e hdeg
    have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    refine mul_left_cancel₀ hc' ?_
    rw [hdeg, ← e]
    ring
  exact LinearMap.congr_fun hlin E

/-- **The nef cone of `X_Σ` is the nef cone of the fan.** A torus-invariant `ℝ`-divisor is nef on
`X_Σ` exactly when its support function is convex. -/
theorem isNef_toRDivisor_iff (E : F.TDivisor ℝ) :
    MinimalModel.IsNef (intersectionData k hF h hs) (F.toRDivisor k hF E) ↔ F.IsNef E := by
  refine ⟨fun hE => (coneTheorem h.1 hs (hs.isRCartier E)).mpr fun σ σ' hw W => ?_,
    fun hE C => hE.dotLinear_nonneg k hF h hs C⟩
  obtain ⟨q, hq, hW⟩ := hw.degree_eq_mul_dot k hF h hs W
  rw [hW E]
  exact mul_nonneg hq.le (hE _)

/-! ## The geometric cone theorem -/

variable (F) in
/-- The curves `V(σ ∩ σ')` of the walls of the fan. -/
def wallCurves : Set (Curve (F.toNormalVariety k hF)) :=
  {C | ∃ σ σ' : PointedCone ℝ (NR n), ∃ hw : F.IsWallPair σ σ',
    ∃ hW : Nonempty (F.WallData σ σ'), C = hw.wallCurve k hF hW}

omit [IsAlgClosed k] [CharZero k] in
/-- There are finitely many wall curves. -/
theorem finite_wallCurves : (F.wallCurves k hF).Finite := by
  refine ((F.finite.prod F.finite).biUnion fun p _ => Set.Subsingleton.finite
    (s := {C | ∃ hw : F.IsWallPair p.1 p.2, ∃ hW : Nonempty (F.WallData p.1 p.2),
      C = hw.wallCurve k hF hW}) ?_).subset ?_
  · rintro _ ⟨hw, hW, rfl⟩ _ ⟨hw', hW', rfl⟩
    rfl
  · rintro C ⟨σ, σ', hw, hW, rfl⟩
    exact Set.mem_biUnion (x := (σ, σ'))
      ⟨hw.isMaximalCone_left.mem, hw.isMaximalCone_right.mem⟩ ⟨hw, hW, rfl⟩

/-- The degrees `D_ρ · C` of a curve `C`. -/
def rayDots (C : Curve (F.toNormalVariety k hF)) : F.Ray → ℝ :=
  fun ρ => dotLinear k hF h hs C (Finsupp.single ρ 1)

/-- The coefficient of `D_ρ` in the combination of the `D_ρ` linearly equivalent to a divisor,
from the intersection data of step D2. -/
def rayCoeff (ρ : F.Ray) : Divisor ℝ (F.toNormalVariety k hF) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun P =>
    (genCoeff (fun ρ => Finsupp.single (F.rayDivisor k hF ρ) 1)
      (exists_isPrincipal_single_sub_sum k hF) P ρ : ℝ)

/-- The pairing of a divisor `D` with a vector `x` of degrees on the `D_ρ`: `Σ_ρ B_ρ(D) x_ρ`. -/
def rayPairing (D : Divisor ℝ (F.toNormalVariety k hF)) : (F.Ray → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ ρ, F.rayCoeff k hF ρ D * x ρ
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The intersection number `D · C` depends only on the degrees `D_ρ · C`**:
`D · C = Σ_ρ B_ρ(D) (D_ρ · C)`. A positive multiple `m D_ρ` is Cartier, and its intersection
number with `C` is the number `N_ρ(C)` of step D2, so `D_ρ · C = N_ρ(C) / m`. -/
theorem dot_eq_rayPairing (D : Divisor ℝ (F.toNormalVariety k hF))
    (C : Curve (F.toNormalVariety k hF)) :
    (intersectionData k hF h hs).dot D C = F.rayPairing k hF D (rayDots k hF h hs C) := by
  rw [intersectionData, intersectionDataOfGenerators_dot]
  refine Finset.sum_congr rfl fun ρ _ => congrArg _ ?_
  have hcart := isCartier_genMult_smul (F.isQFactorial_of_isSimplicialFan k hF hs)
    (fun ρ => Finsupp.single (F.rayDivisor k hF ρ) (1 : ℤ)) ρ
  have hnum := isIntersectionNumber_genNum (isOneVar_curve k hF)
    (fun _ w => h.exists_isPlaceCentre k hF w) (F.isQFactorial_of_isSimplicialFan k hF hs)
    (fun ρ => Finsupp.single (F.rayDivisor k hF ρ) (1 : ℤ)) ρ C
  have hm := genMult_pos (F.isQFactorial_of_isSimplicialFan k hF hs)
    (fun ρ => Finsupp.single (F.rayDivisor k hF ρ) (1 : ℤ))
  have e := intersectionData_dot_eq k hF h hs hcart hnum
  have hreal : Divisor.toReal (((genMult (F.isQFactorial_of_isSimplicialFan k hF hs)
      (fun ρ => Finsupp.single (F.rayDivisor k hF ρ) (1 : ℤ)) : ℕ) : ℤ) •
        Finsupp.single (F.rayDivisor k hF ρ) (1 : ℤ)) =
      ((genMult (F.isQFactorial_of_isSimplicialFan k hF hs)
        (fun ρ => Finsupp.single (F.rayDivisor k hF ρ) (1 : ℤ)) : ℕ) : ℝ) •
        F.toRDivisor k hF (Finsupp.single ρ 1) := by
    rw [toRDivisor_single]
    ext Q
    rw [Divisor.toReal, Finsupp.mapRange_apply]
    by_cases hQ : F.rayDivisor k hF ρ = Q <;> simp [hQ]
  rw [hreal, intersectionData_dot_smul] at e
  have hm' : ((genMult (F.isQFactorial_of_isSimplicialFan k hF hs)
      (fun ρ => Finsupp.single (F.rayDivisor k hF ρ) (1 : ℤ)) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hm.ne'
  rw [div_eq_iff hm', ← e, mul_comm]
  rfl

/-- **The degrees of a curve are in the cone of the degrees of the wall curves.** If not, Farkas'
lemma gives a torus-invariant divisor `E` that is nonnegative on the wall curves and negative on
`C`. By step D3 its wall degrees are nonnegative, so it is nef by the combinatorial cone theorem,
and `E · C ≥ 0`. -/
theorem rayDots_mem_hull (C : Curve (F.toNormalVariety k hF)) :
    rayDots k hF h hs C ∈ PointedCone.hull ℝ (rayDots k hF h hs '' F.wallCurves k hF) := by
  by_contra hC
  obtain ⟨f, hf, hfC⟩ := exists_dual_of_notMem_hull ((finite_wallCurves k hF).image _) hC
  let E : F.TDivisor ℝ := Finsupp.equivFunOnFinite.symm fun ρ =>
    f fun j => if ρ = j then 1 else 0
  have hfE : ∀ C', f (rayDots k hF h hs C') = dotLinear k hF h hs C' E := fun C' => by
    have e := LinearMap.pi_apply_eq_sum_univ (f : (F.Ray → ℝ) →ₗ[ℝ] ℝ) (rayDots k hF h hs C')
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at e
    rw [e, dotLinear_eq_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp [E, rayDots, mul_comm]
  have hnef : F.IsNef E := by
    refine (coneTheorem h.1 hs (hs.isRCartier E)).mpr fun σ σ' hw W => ?_
    obtain ⟨q, hq, hW⟩ := hw.degree_eq_mul_dot k hF h hs W
    rw [hW E]
    refine mul_nonneg hq.le ?_
    have := hf _ ⟨hw.wallCurve k hF ⟨W⟩, ⟨σ, σ', hw, ⟨W⟩, rfl⟩, rfl⟩
    rw [hfE] at this
    exact this
  have := hnef.dotLinear_nonneg k hF h hs C
  rw [← hfE] at this
  exact absurd hfC (not_lt.mpr this)

/-- The map from the vectors of degrees to the curve classes: `x ↦ (D ↦ Σ_ρ B_ρ(D) x_ρ)`. -/
def rayDotsToCurveSpace : (F.Ray → ℝ) →ₗ[ℝ] CurveSpace (F.toNormalVariety k hF) :=
  LinearMap.pi fun D => F.rayPairing k hF D.1

/-- The class of a curve is the image of its degrees. -/
theorem curveClass_eq (C : Curve (F.toNormalVariety k hF)) :
    (intersectionData k hF h hs).curveClass C =
      F.rayDotsToCurveSpace k hF (rayDots k hF h hs C) := by
  funext D
  exact dot_eq_rayPairing k hF h hs D.1 C

/-- **The geometric cone theorem for toric varieties** (Cox, Little and Schenck, Section 6.3).
The cone of curves `NE(X_Σ)` of a projective simplicial toric variety is the cone of the classes of
the finitely many curves `V(σ ∩ σ')` of the walls. -/
theorem coneOfCurves_eq_hull :
    (intersectionData k hF h hs).coneOfCurves =
      PointedCone.hull ℝ ((intersectionData k hF h hs).curveClass '' F.wallCurves k hF) := by
  set I := intersectionData k hF h hs with hI
  have key : ∀ C, I.curveClass C ∈ PointedCone.hull ℝ (I.curveClass '' F.wallCurves k hF) := by
    intro C
    have h1 := Submodule.mem_map_of_mem
      (f := (F.rayDotsToCurveSpace k hF).restrictScalars (Nonneg ℝ))
      (rayDots_mem_hull k hF h hs C)
    rw [← Submodule.span_image, Set.image_image] at h1
    have himg : I.curveClass '' F.wallCurves k hF = (fun C' =>
        (F.rayDotsToCurveSpace k hF).restrictScalars (Nonneg ℝ) (rayDots k hF h hs C')) ''
          F.wallCurves k hF :=
      Set.image_congr fun C' _ => curveClass_eq k hF h hs C'
    rw [himg, show I.curveClass C = _ from curveClass_eq k hF h hs C]
    exact h1
  have hcl : IsClosed (PointedCone.hull ℝ (I.curveClass '' F.wallCurves k hF) :
      Set (CurveSpace (F.toNormalVariety k hF))) :=
    isClosed_hull_of_finite ((finite_wallCurves k hF).image _)
  refine le_antisymm (fun z hz => ?_) (Submodule.span_le.mpr ?_)
  · have hsub : (Submodule.span (Nonneg ℝ) (Set.range I.curveClass) :
        Set (CurveSpace (F.toNormalVariety k hF))) ⊆
        PointedCone.hull ℝ (I.curveClass '' F.wallCurves k hF) :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr key)
    exact closure_minimal hsub hcl hz
  · rintro _ ⟨C, -, rfl⟩
    exact subset_closure (Submodule.subset_span ⟨C, rfl⟩)

/-- **The nef test on the wall curves.** An `ℝ`-divisor of a projective simplicial toric variety
is nef exactly when it is nonnegative on the curves `V(σ ∩ σ')` of the walls. -/
theorem isNef_iff_forall_wallCurves (D : Divisor ℝ (F.toNormalVariety k hF)) :
    MinimalModel.IsNef (intersectionData k hF h hs) D ↔
      ∀ C ∈ F.wallCurves k hF, 0 ≤ (intersectionData k hF h hs).dot D C := by
  refine ⟨fun hD C _ => hD C, fun hD C => ?_⟩
  rw [dot_eq_rayPairing]
  have hx := rayDots_mem_hull k hF h hs C
  generalize rayDots k hF h hs C = x at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C', hC', rfl⟩ := hx
    rw [← dot_eq_rayPairing]
    exact hD C' hC'
  | zero => rw [map_zero]
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_nonneg hx hy
  | smul a x _ hx =>
    change 0 ≤ F.rayPairing k hF D ((a : ℝ) • x)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg a.2 hx

end Toric.Fan

end MinimalModel
