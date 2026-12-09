/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.Complete
import MinimalModel.Toric.ProjIso

/-!
# A projective fan gives a projective toric variety

Step C4b of milestone S6. Let `k` be a field and `Σ` a projective fan (`Fan.IsProjectiveFan`): a complete fan with a torus-invariant divisor whose support function is strictly convex at each maximal cone.

* The toric variety `X_Σ` is projective over `k` in the sense of `MinimalModel.IsProjective`: the structure morphism `X_Σ → Spec k` is proper (step B4b) and `X_Σ` has an integral ample Cartier divisor (step B2 and step C4a). Conversely, a projective `X_Σ` has a complete fan (step B1).
* A torus-invariant divisor `D = Σ a_ρ D_ρ` with real coefficients that is ample on the fan (`Fan.IsAmple`) gives an ample `ℝ`-divisor `Σ a_ρ D_ρ` of `X_Σ` in the sense of `MinimalModel.IsAmple`.

The second point is linear algebra, as in step B2. The unknowns are the coefficients `a_ρ` and the linear forms `m_σ` of the maximal cones. The conditions are equations and strict inequalities with integer coefficients, and `D` gives a real solution `c`. The real solutions near `c` form an open subset of a subspace defined over `ℚ`. So `c` is a positive combination of rational solutions near `c` (`exists_sum_rat_of_mem_isOpen`), and thus a positive combination of integral solutions (`exists_sum_int_of_real`). Each integral solution is a strictly convex integral divisor, which is ample on `X_Σ` by step C4a. This is Cox, Little and Schenck, Theorem 6.1.14 and Proposition 6.3.25 with real coefficients.

## Main results

* `Fan.IsProjectiveFan.isProjective`: the toric variety of a projective fan is projective over `k`.
* `Fan.isComplete_of_isProjective`: a projective toric variety has a complete fan.
* `Fan.isAmple_toRDivisor`: an ample real torus-invariant divisor of the fan is an ample `ℝ`-divisor of `X_Σ`.
-/

noncomputable section

universe u

open AlgebraicGeometry

namespace MinimalModel.Toric

variable {n : ℕ}

section Rational

/-- **A point of an open set is a positive combination of rational points of the set.** Let `U`
be an open subset of `ℝ^k` and `b ∈ U`. Then there are rational points `r_j` of `U` and positive
weights `w_j` with `b = Σ w_j r_j`. The points are a rational point `q` near `b` and the points
`q ± ε e_l` for a small rational `ε`. -/
theorem exists_sum_rat_of_mem_isOpen {k : ℕ} {U : Set (Fin k → ℝ)} (hU : IsOpen U)
    {b : Fin k → ℝ} (hb : b ∈ U) :
    ∃ (w : Option (Fin k × Bool) → ℝ) (r : Option (Fin k × Bool) → Fin k → ℚ),
      (∀ j, 0 < w j) ∧ (∀ j, (fun l => (r j l : ℝ)) ∈ U) ∧ ∀ l, b l = ∑ j, w j * r j l := by
  classical
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU b hb
  obtain ⟨ε, hε0, hεδ⟩ := exists_rat_btwn (half_pos hδ)
  have hk : (0 : ℝ) < 2 * k + 1 := by positivity
  obtain ⟨a, ha, ha0⟩ : ∃ a : ℝ, a * (2 * k + 1) = 1 ∧ 0 < a :=
    ⟨1 / (2 * k + 1), by rw [one_div, inv_mul_cancel₀ hk.ne'], by positivity⟩
  have haε : a * ε ≤ ε := by
    have : a ≤ 1 := by nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    nlinarith
  have hη : (0 : ℝ) < a * ε := mul_pos ha0 hε0
  obtain ⟨u, hu, hu0⟩ : ∃ u : ℝ, u * (2 * ε) = 1 ∧ 0 < u :=
    ⟨1 / (2 * ε), by rw [one_div, inv_mul_cancel₀ (by linarith)], by
      exact one_div_pos.mpr (by linarith)⟩
  have hεu : a * ε * u = a / 2 := by linear_combination (a / 2) * hu
  -- a rational point `q` near `b`
  have hq : ∀ l, ∃ q : ℚ, b l - a * ε < q ∧ (q : ℝ) < b l + a * ε := fun l =>
    exists_rat_btwn (by linarith)
  choose q hq₁ hq₂ using hq
  obtain ⟨s, hs⟩ : ∃ s : Fin k → ℝ, ∀ l, s l = b l - q l := ⟨_, fun _ => rfl⟩
  have hs₁ : ∀ l, s l < a * ε := fun l => by rw [hs]; linarith [hq₁ l]
  have hs₂ : ∀ l, -(a * ε) < s l := fun l => by rw [hs]; linarith [hq₂ l]
  -- the points and the weights
  obtain ⟨r, hr0, hr1⟩ : ∃ r : Option (Fin k × Bool) → Fin k → ℚ, (∀ l, r none l = q l) ∧
      ∀ l' t l, r (some (l', t)) l = q l + cond t ε (-ε) * (if l = l' then 1 else 0) :=
    ⟨fun j l => j.elim (q l) fun p => q l + cond p.2 ε (-ε) * (if l = p.1 then 1 else 0),
      fun _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨w, hw0, hw1⟩ : ∃ w : Option (Fin k × Bool) → ℝ, w none = a ∧
      ∀ l' t, w (some (l', t)) = a + cond t (s l') (-s l') * u :=
    ⟨fun j => j.elim a fun p => a + cond p.2 (s p.1) (-s p.1) * u, rfl,
      fun _ _ => rfl⟩
  refine ⟨w, r, fun j => ?_, fun j => ?_, fun l => ?_⟩
  · rcases j with _ | ⟨l', t⟩
    · rw [hw0]
      exact ha0
    · rw [hw1]
      have h2 : 0 < (cond t (s l') (-s l') + a * ε) * u := by
        refine mul_pos ?_ hu0
        cases t
        · simp only [cond_false]
          linarith [hs₁ l']
        · simp only [cond_true]
          linarith [hs₂ l']
      linarith
  · apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro l
    rw [Real.dist_eq]
    have hqb : |(q l : ℝ) - b l| < a * ε := abs_sub_lt_iff.mpr ⟨by linarith [hq₂ l],
      by linarith [hq₁ l]⟩
    rcases j with _ | ⟨l', t⟩
    · rw [hr0]
      linarith
    · have h1 : |((r (some (l', t)) l : ℚ) : ℝ) - q l| ≤ ε := by
        rw [hr1, Rat.cast_add, add_sub_cancel_left, Rat.cast_mul, abs_mul]
        have e1 : |((cond t ε (-ε) : ℚ) : ℝ)| = ε := by
          cases t <;> simp [abs_of_pos hε0]
        have e2 : |(((if l = l' then 1 else 0 : ℚ)) : ℝ)| ≤ 1 := by
          split_ifs <;> simp
        rw [e1]
        exact mul_le_of_le_one_right hε0.le e2
      calc |((r (some (l', t)) l : ℚ) : ℝ) - b l|
          ≤ |((r (some (l', t)) l : ℚ) : ℝ) - q l| + |(q l : ℝ) - b l| := abs_sub_le _ _ _
        _ < δ := by linarith
  · rw [Fintype.sum_option, Fintype.sum_prod_type]
    have hterm : ∀ l' : Fin k, ∑ t : Bool, w (some (l', t)) * ((r (some (l', t)) l : ℚ) : ℝ) =
        2 * a * q l + if l = l' then s l' else 0 := by
      intro l'
      rw [Fintype.sum_bool, hw1, hw1, hr1, hr1]
      simp only [cond_true, cond_false]
      split_ifs with h <;> push_cast
      · linear_combination s l' * hu
      · ring
    rw [Finset.sum_congr rfl fun l' _ => hterm l', Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq, if_pos (Finset.mem_univ l), hw0, hr0,
      nsmul_eq_mul, hs l]
    linear_combination -(q l : ℝ) * ha

/-- A rational vector has a positive multiple that is integral, for a finite set of coordinates. -/
theorem exists_int_smul_eq_fintype {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    ∃ d : ℚ, 0 < d ∧ ∃ m : ι → ℤ, ∀ i, (m i : ℚ) = d * q i := by
  classical
  refine ⟨∏ j, ((q j).den : ℚ), Finset.prod_pos fun j _ => by exact_mod_cast (q j).pos,
    fun i => (q i).num * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ), fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun j => ((q j).den : ℚ)) (Finset.mem_univ i),
    mul_right_comm, Rat.den_mul_eq_num]
  push_cast
  rfl

/-- **A real solution is a positive combination of integral solutions.** Let `ι` be a finite type,
and let `c ∈ ℝ^ι` satisfy `Σ cᵢ zᵢ = 0` for `z` in a finite set `Z` of lattice points and
`Σ cᵢ pᵢ > 0` for `p` in a finite set `P` of lattice points. Then `c = Σ w_j m_j` for finitely many
positive reals `w_j` and lattice points `m_j` that satisfy the same equations and inequalities.
The proof is that of `exists_int_of_real`: in a basis over `ℚ` of the span of the coordinates of
`c`, the solutions form an open set, and `exists_sum_rat_of_mem_isOpen` applies there. -/
theorem exists_sum_int_of_real {ι : Type*} [Fintype ι] (c : ι → ℝ) (Z P : Finset (ι → ℤ))
    (hZ : ∀ z ∈ Z, ∑ i, c i * z i = 0) (hP : ∀ p ∈ P, 0 < ∑ i, c i * p i) :
    ∃ (N : ℕ) (w : Fin N → ℝ) (m : Fin N → ι → ℤ), 0 < N ∧ (∀ j, 0 < w j) ∧
      (∀ j, (∀ z ∈ Z, ∑ i, m j i * z i = 0) ∧ ∀ p ∈ P, 0 < ∑ i, m j i * p i) ∧
      ∀ i, c i = ∑ j, w j * m j i := by
  classical
  set V := Submodule.span ℚ (Set.range c)
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range c)
  set b := Module.finBasis ℚ V
  set k := Module.finrank ℚ V
  -- the coordinates `a i` of `c i` in the basis `b`
  let a : ι → Fin k → ℚ := fun i => b.repr ⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hc : ∀ i, c i = ∑ l, (a i l : ℝ) * (b l : ℝ) := by
    intro i
    have h := congrArg Subtype.val (b.sum_repr ⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def] at h
    exact h.symm
  have hsum : ∀ v : ι → ℤ,
      ∑ i, c i * v i = ∑ l, (b l : ℝ) * ((∑ i, a i l * v i : ℚ) : ℝ) := by
    intro v
    simp only [hc, Finset.sum_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  -- the equations hold for each coordinate, since the `b l` are independent over `ℚ`
  have hZ' : ∀ z ∈ Z, ∀ l, (∑ i, a i l * z i : ℚ) = 0 := by
    intro z hz
    have h0 : ∑ l, (∑ i, a i l * z i) • b l = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def, ZeroMemClass.coe_zero]
      rw [← hZ z hz, hsum]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    exact Fintype.linearIndependent_iff.mp b.linearIndependent _ h0
  -- the open set of the coordinates `r` for which the inequalities hold
  let U : Set (Fin k → ℝ) := {r | ∀ p ∈ P, 0 < ∑ l, r l * ((∑ i, a i l * p i : ℚ) : ℝ)}
  have hU : IsOpen U := by
    have : U = ⋂ p ∈ P, {r : Fin k → ℝ | 0 < ∑ l, r l * ((∑ i, a i l * p i : ℚ) : ℝ)} := by
      ext r
      simp [U]
    rw [this]
    exact isOpen_biInter_finset fun p _ => isOpen_lt continuous_const (by fun_prop)
  have hbU : (fun l => (b l : ℝ)) ∈ U := fun p hp => by
    have := hP p hp
    rw [hsum] at this
    exact this
  obtain ⟨w, r, hw, hrU, hbr⟩ := exists_sum_rat_of_mem_isOpen hU hbU
  -- the rational solutions `q j` and their integral multiples `m j`
  let q : Option (Fin k × Bool) → ι → ℚ := fun j i => ∑ l, a i l * r j l
  have hq : ∀ j (v : ι → ℤ), ∑ i, q j i * v i = ∑ l, r j l * (∑ i, a i l * v i) := by
    intro j v
    simp only [q, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  choose d hd m hm using fun j => exists_int_smul_eq_fintype (q j)
  have hm' : ∀ j (v : ι → ℤ), ((∑ i, m j i * v i : ℤ) : ℚ) = d j * ∑ i, q j i * v i := by
    intro j v
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hm j i, mul_assoc]
  have hmZ : ∀ j, ∀ z ∈ Z, ∑ i, m j i * z i = 0 := by
    intro j z hz
    have h := hm' j z
    rw [hq] at h
    simp only [hZ' z hz, mul_zero, Finset.sum_const_zero] at h
    exact_mod_cast h
  have hmP : ∀ j, ∀ p ∈ P, 0 < ∑ i, m j i * p i := by
    intro j p hp
    have hpos : 0 < ∑ i, q j i * p i := by
      rw [hq]
      have := hrU j p hp
      beta_reduce at this
      exact_mod_cast this
    have : (0 : ℚ) < ((∑ i, m j i * p i : ℤ) : ℚ) := by
      rw [hm' j p]
      exact mul_pos (hd j) hpos
    exact_mod_cast this
  -- `c` is the combination of the `m j` with the weights `w j / d j`
  have hcm : ∀ i, c i = ∑ j, w j / d j * m j i := by
    intro i
    have hmR : ∀ j, (m j i : ℝ) = d j * ∑ l, (a i l : ℝ) * r j l := by
      intro j
      have h := congrArg (fun x : ℚ => (x : ℝ)) (hm j i)
      simp only [q, Rat.cast_intCast, Rat.cast_mul, Rat.cast_sum] at h
      exact h
    have hdR : ∀ j, (d j : ℝ) ≠ 0 := fun j => by exact_mod_cast (hd j).ne'
    rw [hc i]
    have hbr' : ∀ l, ((b l : V) : ℝ) = ∑ j, w j * (r j l : ℝ) := hbr
    simp only [hmR, hbr', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    have := hdR j
    first
    | (field_simp; ring)
    | field_simp
  let e := Fintype.equivFin (Option (Fin k × Bool))
  refine ⟨Fintype.card (Option (Fin k × Bool)), fun j => w (e.symm j) / d (e.symm j),
    fun j => m (e.symm j), Fintype.card_pos, fun j => div_pos (hw _) (by exact_mod_cast hd (e.symm j)),
    fun j => ⟨hmZ _, hmP _⟩, fun i => ?_⟩
  rw [hcm i]
  exact (e.symm.sum_comp fun j => w j / d j * m j i).symm

end Rational

namespace Fan

variable {F : Fan n}

/-- **The integral solutions of the convexity conditions are strictly convex divisors.** Let `e`
be an integral vector of unknowns, the coefficients `e_ρ` and the coordinates of the linear forms
`m_σ`. If `e_ρ + ⟨m_σ, u_ρ⟩ = 0` for the rays of each maximal cone `σ` and `e_ρ + ⟨m_σ, u_ρ⟩ > 0`
for the other rays, then the divisor `Σ e_ρ D_ρ` satisfies the integral strict convexity
condition. -/
theorem isStrictlyConvex_of_convexityVec [DecidableEq F.Ray] [DecidableEq F.MaximalCone]
    (e : F.Ray ⊕ (F.MaximalCone × Fin n) → ℤ)
    (heZ : ∀ (σ : F.MaximalCone) (ρ : F.Ray), ρ.1 ≤ σ.1 → ∑ j, e j * F.convexityVec σ ρ j = 0)
    (heP : ∀ (σ : F.MaximalCone) (ρ : F.Ray), ¬ρ.1 ≤ σ.1 →
      0 < ∑ j, e j * F.convexityVec σ ρ j) :
    F.IsStrictlyConvex (Finsupp.equivFunOnFinite.symm fun ρ => e (Sum.inl ρ)) := by
  intro σ hσ
  refine ⟨fun i => e (Sum.inr (⟨σ, hσ⟩, i)), fun ρ hρ => ?_, fun ρ hρ => ?_⟩
  · have h := heZ ⟨σ, hσ⟩ ρ hρ
    rw [F.sum_mul_convexityVec_int] at h
    show ∑ i, e (Sum.inr (⟨σ, hσ⟩, i)) * F.generator ρ i = -e (Sum.inl ρ)
    linarith
  · have h := heP ⟨σ, hσ⟩ ρ hρ
    rw [F.sum_mul_convexityVec_int] at h
    show -e (Sum.inl ρ) < ∑ i, e (Sum.inr (⟨σ, hσ⟩, i)) * F.generator ρ i
    linarith

/-- **An ample real divisor is a positive combination of integral strictly convex divisors**
(Cox, Little and Schenck, Section 6.1 and Section 7.2). Let `D` be a torus-invariant divisor with
real coefficients whose support function is strictly convex at each maximal cone. Then
`D = Σ w_j E_j` for finitely many positive reals `w_j` and torus-invariant divisors `E_j` with
integer coefficients that satisfy the integral strict convexity condition. The real data of `D`
solve a system of equations and strict inequalities with integer coefficients, and the real
solution is a positive combination of integral solutions (`exists_sum_int_of_real`). -/
theorem IsAmple.exists_sum_isStrictlyConvex {D : F.TDivisor ℝ} (hD : F.IsAmple D) :
    ∃ (N : ℕ) (w : Fin N → ℝ) (E : Fin N → F.TDivisor ℤ), 0 < N ∧ (∀ j, 0 < w j) ∧
      (∀ j, F.IsStrictlyConvex (E j)) ∧ D = ∑ j, w j • TDivisor.toReal F (E j) := by
  classical
  obtain ⟨φ, ⟨-, hφ⟩, hstrict⟩ := hD
  -- the linear forms `m_σ` of the support function on the maximal cones
  have hm : ∀ σ : F.MaximalCone, ∃ m : NR n →ₗ[ℝ] ℝ,
      (∀ x ∈ σ.1, φ x = m x) ∧ ∀ x : NR n, x ∉ σ.1 → φ x < m x := fun σ => by
    obtain ⟨m, h1, h2⟩ := hstrict ⊤ (Set.mem_singleton _) σ.1 σ.2 le_top
    exact ⟨m, h1, fun x hx => h2 x Submodule.mem_top hx⟩
  choose m hm₁ hm₂ using hm
  -- the generator of a ray is in a cone exactly when the ray is
  have hkey : ∀ (σ : F.MaximalCone) (ρ : F.Ray), toNR (F.generator ρ) ∈ σ.1 ↔ ρ.1 ≤ σ.1 :=
    fun σ ρ => ⟨fun h => by
      rw [← F.latticeCone_generator ρ]
      exact latticeCone_singleton_le.mpr h, fun h => h (F.toNR_generator_mem ρ)⟩
  -- the real solution: the coefficients `a_ρ` and the coordinates of the `m_σ`
  obtain ⟨c, hcD, hc⟩ : ∃ c : F.Ray ⊕ (F.MaximalCone × Fin n) → ℝ, (∀ ρ, c (Sum.inl ρ) = D ρ) ∧
      ∀ σ ρ, ∑ j, c j * (F.convexityVec σ ρ j : ℝ) = D ρ + m σ (toNR (F.generator ρ)) := by
    refine ⟨Sum.elim (fun ρ => D ρ) fun p => m p.1 fun j => if p.2 = j then 1 else 0,
      fun ρ => rfl, fun σ ρ => ?_⟩
    rw [sum_mul_convexityVec, LinearMap.pi_apply_eq_sum_univ (m σ) (toNR (F.generator ρ))]
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [toNR_apply, smul_eq_mul]
    exact mul_comm _ _
  -- the real solution is a positive combination of integral solutions
  obtain ⟨N, w, x, hN, hw, hx, hcx⟩ := exists_sum_int_of_real c
    ((Finset.univ.filter fun q : F.MaximalCone × F.Ray => q.2.1 ≤ q.1.1).image
      fun q => F.convexityVec q.1 q.2)
    ((Finset.univ.filter fun q : F.MaximalCone × F.Ray => ¬q.2.1 ≤ q.1.1).image
      fun q => F.convexityVec q.1 q.2)
    (fun z hz => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
      have hle : q.2.1 ≤ q.1.1 := (Finset.mem_filter.mp hq).2
      have h := hm₁ q.1 _ ((hkey q.1 q.2).mpr hle)
      rw [hφ] at h
      show ∑ j, c j * (F.convexityVec q.1 q.2 j : ℝ) = 0
      rw [hc, ← h]
      ring)
    (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hle : ¬q.2.1 ≤ q.1.1 := (Finset.mem_filter.mp hq).2
      have h := hm₂ q.1 _ (mt (hkey q.1 q.2).mp hle)
      rw [hφ] at h
      show 0 < ∑ j, c j * (F.convexityVec q.1 q.2 j : ℝ)
      rw [hc]
      linarith)
  refine ⟨N, w, fun j => Finsupp.equivFunOnFinite.symm fun ρ => x j (Sum.inl ρ), hN, hw,
    fun j => isStrictlyConvex_of_convexityVec (x j)
      (fun σ ρ hρ => (hx j).1 _ (Finset.mem_image.mpr
        ⟨(σ, ρ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩, rfl⟩))
      (fun σ ρ hρ => (hx j).2 _ (Finset.mem_image.mpr
        ⟨(σ, ρ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩, rfl⟩)), ?_⟩
  ext ρ
  rw [← hcD, hcx, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.smul_apply, TDivisor.toReal_apply, smul_eq_mul]
  rfl

variable (k : Type u) [Field k] (hF : F.cones.Nonempty)

variable (F) in
/-- The `ℝ`-divisor `Σ a_ρ D_ρ` of `X_Σ` of a torus-invariant divisor `Σ a_ρ D_ρ` with real
coefficients. It is linear in the coefficients. -/
def toRDivisor : F.TDivisor ℝ →ₗ[ℝ] Divisor ℝ (F.toNormalVariety k hF) :=
  Finsupp.lmapDomain ℝ ℝ (F.rayDivisor k hF)

/-- The `ℝ`-divisor of a torus-invariant divisor with integer coefficients is its Weil divisor
with real coefficients. -/
theorem toRDivisor_toReal (E : F.TDivisor ℤ) :
    F.toRDivisor k hF (TDivisor.toReal F E) = (F.toDivisor k hF E).toReal := by
  classical
  ext P
  by_cases hP : ∃ ρ, F.rayDivisor k hF ρ = P
  · obtain ⟨ρ, rfl⟩ := hP
    rw [toRDivisor, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_apply_of_injective (F.rayDivisor_injective k hF), Divisor.toReal,
      Finsupp.mapRange_apply, toDivisor_rayDivisor, TDivisor.toReal_apply]
  · have hP' : ∀ ρ, P ≠ F.rayDivisor k hF ρ := fun ρ h => hP ⟨ρ, h.symm⟩
    rw [toRDivisor, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_of_notMem_range _ P (by rintro ⟨ρ, rfl⟩; exact hP' ρ rfl), Divisor.toReal,
      Finsupp.mapRange_apply, F.toDivisor_of_forall_ne k hF E P hP', Int.cast_zero]

/-- **An ample real divisor of the fan is ample on `X_Σ`** (Cox, Little and Schenck, Theorem
6.1.14 and Proposition 6.3.25). Let `D = Σ a_ρ D_ρ` be a torus-invariant divisor with real
coefficients whose support function is strictly convex at each maximal cone. Then the
`ℝ`-divisor `Σ a_ρ D_ρ` of `X_Σ` is ample: it is a positive combination of the Weil divisors of
integral strictly convex divisors (`Fan.IsAmple.exists_sum_isStrictlyConvex`), and these are
ample relative to `X_Σ → Spec k` by step C4a (`Fan.isRelAmple_toDivisor`). -/
theorem isAmple_toRDivisor {D : F.TDivisor ℝ} (hD : F.IsAmple D) :
    MinimalModel.IsAmple (F.toRDivisor k hF D) := by
  obtain ⟨N, w, E, hN, hw, hE, rfl⟩ := hD.exists_sum_isStrictlyConvex
  refine ⟨N, w, fun j => F.toDivisor k hF (E j), hN, hw,
    fun j => F.isRelAmple_toDivisor k hF (hE j), ?_⟩
  have h : F.toRDivisor k hF (∑ j, w j • TDivisor.toReal F (E j)) =
      ∑ j, w j • (F.toDivisor k hF (E j)).toReal := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, toRDivisor_toReal]
  unfold RLinEquiv
  simp only [h, sub_self]
  exact Submodule.zero_mem _

/-- **The toric variety of a projective fan is projective** (Cox, Little and Schenck, Theorem
7.1.13 and Proposition 7.2.3). Let `k` be a field and `Σ` a projective fan. Then `X_Σ → Spec k`
is proper (step B4b, `Fan.IsProjectiveFan.isProper_toricVarietyHom`), and `X_Σ` has an integral
torus-invariant divisor that is ample relative to `X_Σ → Spec k` (step B2,
`Fan.IsProjectiveFan.exists_isRelAmple`). -/
theorem IsProjectiveFan.isProjective (h : F.IsProjectiveFan) :
    MinimalModel.IsProjective (F.toNormalVariety k hF) := by
  obtain ⟨E, -, hE⟩ := h.exists_isRelAmple k hF
  exact ⟨h.isProper_toricVarietyHom k, F.toDivisor k hF E, hE⟩

/-- **A projective toric variety has a complete fan** (Cox, Little and Schenck, Theorem 3.4.6).
A projective `X_Σ` is proper over `k`, so it is universally closed, and step B1
(`Fan.isComplete_of_universallyClosed`) applies. -/
theorem isComplete_of_isProjective (h : MinimalModel.IsProjective (F.toNormalVariety k hF)) :
    F.IsComplete := by
  have : IsProper (F.toricVarietyHom k) := h.1
  exact isComplete_of_universallyClosed k F hF

end Fan

end MinimalModel.Toric
