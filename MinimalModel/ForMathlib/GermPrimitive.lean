/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Module.Submodule.Union
import MinimalModel.ForMathlib.ConvergentAnalytic
import MinimalModel.ForMathlib.ConvergentUFD

/-!
# Primitive element of a prime germ

Let `p` be a prime of the convergent power series in the variables `Fin d ⊕ ι` over a complete
field `𝕜` of characteristic zero, in normal position: the series in the first `d` variables inject
into the quotient by `p`, which is finite over them. This file gives the algebra behind the local
parametrization of the germ of `V(p)`.

* **A3** (`exists_isDistinguishedAt_dvd_iff`): the minimal polynomial `Q` of a linear form `u` in
  the last variables modulo `p` is an irreducible Weierstrass polynomial, and it generates the
  polynomials that vanish at `u` modulo `p`. Weierstrass preparation of `Q` gives a Weierstrass
  polynomial dividing it that still vanishes at `u`, so equal to it. For a coordinate:
  `exists_isDistinguishedAt_mem`.
* **A4** (`exists_primitive_discr`): for generic `u`, a nonzero `δ` such that `δ` times each
  coordinate is a polynomial in `u` modulo `p`, and the fibre polynomial `Q(y, ·)` has no repeated
  root near the origin where `δ(y) ≠ 0`.
* **A5** (`exists_primitive_separating`): the same, with `u` separating finitely many given points.

The primitive element is generic (`exists_finite_submodule_primitive`): in the fraction fields the
bad linear forms are the finitely many proper subspaces on which two embeddings into an algebraic
closure agree, and the discriminant of the power basis of `u` clears the denominators. The
separability of the fibres comes from the Sylvester relation `Q * a + Q' * b = δ`, which holds as
germs and so pointwise near the origin (`eventually_separable_fiberPoly`).

The going-down corollary `ht p + dim (R ⧸ p) = card σ` is not done here.
-/

open Polynomial Filter Topology

noncomputable section

namespace Polynomial

/-- A monic polynomial `Q` of positive degree and its derivative generate every constant that the
discriminant divides: the Sylvester relation `Q * a + Q' * b = res(Q, Q')`, with
`res(Q, Q') = ± Q.discr` for `Q` monic. -/
theorem exists_mul_add_derivative_mul_eq_C {R : Type*} [CommRing R] {Q : R[X]} (hQ : Q.Monic)
    (hdeg : 0 < Q.degree) {δ : R} (hδ : Q.discr ∣ δ) :
    ∃ a b : R[X], Q * a + derivative Q * b = C δ := by
  obtain ⟨e, rfl⟩ := hδ
  have hn : 0 < Q.natDegree := natDegree_pos_iff_degree_pos.mpr hdeg
  obtain ⟨a, b, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant Q (derivative Q) le_rfl
    (natDegree_derivative_le Q) (Or.inl hn.ne')
  rw [resultant_deriv hdeg, hQ.leadingCoeff, mul_one] at h
  set s : R := (-1) ^ (Q.natDegree * (Q.natDegree - 1) / 2)
  have hs : s * s = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  refine ⟨a * C (s * e), b * C (s * e), ?_⟩
  calc Q * (a * C (s * e)) + derivative Q * (b * C (s * e)) =
        (Q * a + derivative Q * b) * C (s * e) := by ring
    _ = C (Q.discr * e) := by
      rw [h, ← C_mul]
      congr 1
      linear_combination (Q.discr * e) * hs

variable {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CharZero R]

/-- In characteristic zero, a monic irreducible polynomial over an integrally closed domain has
nonzero discriminant: it is irreducible over the fraction field (Gauss), so separable, so it is
coprime to its derivative there and the resultant with the derivative is nonzero. -/
theorem discr_ne_zero_of_irreducible {Q : R[X]} (hQ : Q.Monic) (hirr : Irreducible Q) :
    Q.discr ≠ 0 := by
  let K := FractionRing R
  have hK : Irreducible (Q.map (algebraMap R K)) :=
    hQ.irreducible_iff_irreducible_map_fraction_map.mp hirr
  have hsep : (Q.map (algebraMap R K)).Separable := hK.separable
  intro h0
  have hres := resultant_deriv (hQ.degree_pos_of_not_isUnit hirr.not_isUnit)
  rw [h0, mul_zero] at hres
  have hmap := congrArg (algebraMap R K) hres
  rw [map_zero, ← resultant_map_map, ← derivative_map] at hmap
  have hn : (Q.map (algebraMap R K)).natDegree = Q.natDegree := hQ.natDegree_map _
  have hn' : (Q.map (algebraMap R K)).derivative.natDegree = Q.natDegree - 1 := by
    rw [natDegree_derivative, hn]
  rw [← hn', ← hn] at hmap
  exact (resultant_eq_zero_iff.mp hmap).2 hsep

end Polynomial

namespace Submodule

variable {𝕜 Ω ι : Type*} [Field 𝕜] [CommRing Ω] [Fintype ι]

/-- The vectors `c` with `∑ j, g (c j) * v j = 0`. -/
def kerSum (g : 𝕜 →+* Ω) (v : ι → Ω) : Submodule 𝕜 (ι → 𝕜) where
  carrier := {c | ∑ j, g (c j) * v j = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] at *
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' r a ha := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc] at *
    rw [← Finset.mul_sum, ha, mul_zero]

theorem mem_kerSum {g : 𝕜 →+* Ω} {v : ι → Ω} {c : ι → 𝕜} :
    c ∈ kerSum g v ↔ ∑ j, g (c j) * v j = 0 := Iff.rfl

theorem kerSum_ne_top [DecidableEq ι] [Nontrivial Ω] (g : 𝕜 →+* Ω) {v : ι → Ω} (hv : v ≠ 0) :
    kerSum g v ≠ ⊤ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  intro h
  have h1 : (Pi.single j 1 : ι → 𝕜) ∈ kerSum g v := h ▸ Submodule.mem_top
  rw [mem_kerSum, Finset.sum_eq_single j (fun i _ hi => by simp [hi])
    (by simp)] at h1
  simp only [Pi.single_eq_same, map_one, one_mul] at h1
  exact hj h1

end Submodule

section Primitive

variable {𝕜 R A : Type*} [Field 𝕜] [CommRing R] [IsDomain R] [Algebra 𝕜 R]
  [CommRing A] [IsDomain A] [Algebra R A] [IsIntegrallyClosed R] [CharZero R] [Module.Finite R A]
  {ι : Type*} [Fintype ι]

/-- **Primitive element.** Let `A` be a domain, finite and torsion free over an integrally closed
domain `R` of characteristic zero, which is an algebra over a field `𝕜`. Then outside finitely
many proper subspaces of `𝕜 ^ ι`, the combination `u = ∑ j, c j • x j` of given elements is
primitive: some nonzero `δ` in `R` times each `x j` is a polynomial in `u` over `R`. The proof is
in the fraction fields: `u` generates the field generated by the `x j` when the embeddings in an
algebraic closure separate it, and then the discriminant of the power basis of `u` works, by
Mathlib's `Algebra.discr_mul_isIntegral_mem_adjoin`. -/
theorem exists_finite_submodule_primitive (hinj : Function.Injective (algebraMap R A))
    (x : ι → A) :
    ∃ V : Set (Submodule 𝕜 (ι → 𝕜)), V.Finite ∧ (∀ W ∈ V, W ≠ ⊤) ∧
      ∀ c : ι → 𝕜, (∀ W ∈ V, c ∉ W) → ∃ δ : R, δ ≠ 0 ∧ ∀ j, algebraMap R A δ * x j ∈
        Algebra.adjoin R {∑ j, algebraMap R A (algebraMap 𝕜 R (c j)) * x j} := by
  classical
  let K := FractionRing R
  let L := FractionRing A
  have hinjL : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R A L]
    exact (IsFractionRing.injective A L).comp hinj
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr hinjL
  let : Algebra K L := FractionRing.liftAlgebra R L
  have hxint : ∀ j, IsIntegral R (algebraMap A L (x j)) := fun j =>
    (Algebra.IsIntegral.isIntegral (R := R) (x j)).map (IsScalarTower.toAlgHom R A L)
  let E := IntermediateField.adjoin K (Set.range fun j => algebraMap A L (x j))
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨j, rfl⟩
    exact (hxint j).tower_top)
  let xE : ι → E := fun j => ⟨algebraMap A L (x j), IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩
  let Ω := AlgebraicClosure K
  let g : 𝕜 →+* Ω := (algebraMap K Ω).comp ((algebraMap R K).comp (algebraMap 𝕜 R))
  let I := {pq : (E →ₐ[K] Ω) × (E →ₐ[K] Ω) // pq.1 ≠ pq.2}
  let V : I → Submodule 𝕜 (ι → 𝕜) := fun pq =>
    Submodule.kerSum g fun j => pq.1.1 (xE j) - pq.1.2 (xE j)
  refine ⟨Set.range V, Set.finite_range V, ?_, fun c hc => ?_⟩
  · rintro _ ⟨⟨⟨φ, ψ⟩, hne⟩, rfl⟩
    refine Submodule.kerSum_ne_top g fun h0 => hne ?_
    refine IntermediateField.algHom_ext_of_eq_adjoin _ rfl fun y hy => ?_
    obtain ⟨j, rfl⟩ := hy
    exact sub_eq_zero.mp (congrFun h0 j)
  set u := ∑ j, algebraMap R A (algebraMap 𝕜 R (c j)) * x j
  let r : ι → K := fun j => algebraMap R K (algebraMap 𝕜 R (c j))
  let α : E := ∑ j, algebraMap K E (r j) * xE j
  have hval : E.val α = algebraMap A L u := by
    simp only [α, u, map_sum, map_mul, AlgHom.commutes]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← IsScalarTower.algebraMap_apply R K L, IsScalarTower.algebraMap_apply R A L]
    rfl
  have hA : ∀ y : E, ((minpoly K y).map (algebraMap K Ω)).Splits := fun y =>
    IsAlgClosed.splits _
  have hprim : IntermediateField.adjoin K {α} = ⊤ := by
    refine (Field.primitive_element_iff_algHom_eq_of_eval' K Ω hA α).mpr fun φ ψ h => ?_
    by_contra hne
    refine hc _ ⟨⟨(φ, ψ), hne⟩, rfl⟩ ?_
    rw [Submodule.mem_kerSum]
    have h' : φ α - ψ α = 0 := sub_eq_zero.mpr h
    simp only [α, map_sum, map_mul, AlgHom.commutes] at h'
    rw [← Finset.sum_sub_distrib] at h'
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h'
    rw [mul_sub]
    rfl
  -- the power basis of `α`, integral over `R`
  have hint : IsIntegral R α := by
    rw [← isIntegral_algHom_iff (E.val.restrictScalars R) E.val.injective]
    change IsIntegral R (E.val α)
    rw [hval]
    exact (Algebra.IsIntegral.isIntegral (R := R) u).map (IsScalarTower.toAlgHom R A L)
  let B : PowerBasis K E := (IntermediateField.adjoin.powerBasis (IsIntegral.of_finite K α)).map
    ((IntermediateField.equivOfEq hprim).trans IntermediateField.topEquiv)
  have hB : B.gen = α := rfl
  obtain ⟨δ, hδ⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.discr_isIntegral K
    (b := B.basis) fun i => by rw [PowerBasis.coe_basis, hB]; exact hint.pow _)
  refine ⟨δ, fun h0 => Algebra.discr_not_zero_of_basis K B.basis (by rw [← hδ, h0, map_zero]),
    fun j => ?_⟩
  have hz : IsIntegral R (xE j) := by
    rw [← isIntegral_algHom_iff (E.val.restrictScalars R) E.val.injective]
    exact hxint j
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin K (R := R) (B := B) hint hz
  rw [← hδ, hB, algebraMap_smul, Algebra.smul_def, Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨H, hH⟩ := hmem
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨H, IsFractionRing.injective A L ?_⟩
  have h2 := congrArg (E.val.restrictScalars R) hH
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2 ⊢
  rw [← Polynomial.aeval_algHom_apply] at h2
  change aeval (E.val α) H = E.val (algebraMap R E δ * xE j) at h2
  rw [hval, aeval_algebraMap_apply] at h2
  rw [h2, map_mul, map_mul, ← IsScalarTower.algebraMap_apply R A L]
  exact congrArg (· * _) ((E.val.restrictScalars R).commutes δ)

end Primitive

namespace ConvergentPowerSeries

section Algebraic

variable {𝕜 : Type*} [NormedField 𝕜] {d : ℕ} {ι : Type*} [Fintype ι]

/-- The polynomials over the series in the first `d` variables, evaluated at a series `u` in the
variables `Fin d ⊕ ι`. -/
def evalInl (u : ConvergentPowerSeries (Fin d ⊕ ι) 𝕜) :
    (ConvergentPowerSeries (Fin d) 𝕜)[X] →+* ConvergentPowerSeries (Fin d ⊕ ι) 𝕜 :=
  eval₂RingHom (rename (𝕜 := 𝕜) (Sum.inl : Fin d → Fin d ⊕ ι)).toRingHom u

/-- The quotient by `p` as an algebra over the series in the first `d` variables. -/
abbrev quotientAlgebra (p : Ideal (ConvergentPowerSeries (Fin d ⊕ ι) 𝕜)) :
    Algebra (ConvergentPowerSeries (Fin d) 𝕜) (ConvergentPowerSeries (Fin d ⊕ ι) 𝕜 ⧸ p) :=
  RingHom.toAlgebra (R := ConvergentPowerSeries (Fin d) 𝕜)
    (S := ConvergentPowerSeries (Fin d ⊕ ι) 𝕜 ⧸ p)
    ((Ideal.Quotient.mkₐ 𝕜 p).comp (rename (𝕜 := 𝕜) (Sum.inl : Fin d → Fin d ⊕ ι))).toRingHom

theorem algebraMap_quotientAlgebra (p : Ideal (ConvergentPowerSeries (Fin d ⊕ ι) 𝕜))
    (r : ConvergentPowerSeries (Fin d) 𝕜) :
    letI := quotientAlgebra p
    algebraMap (ConvergentPowerSeries (Fin d) 𝕜) (ConvergentPowerSeries (Fin d ⊕ ι) 𝕜 ⧸ p) r =
      Ideal.Quotient.mk p (rename Sum.inl r) :=
  rfl

theorem aeval_mk (p : Ideal (ConvergentPowerSeries (Fin d ⊕ ι) 𝕜))
    (u : ConvergentPowerSeries (Fin d ⊕ ι) 𝕜) (G : (ConvergentPowerSeries (Fin d) 𝕜)[X]) :
    letI := quotientAlgebra p
    aeval (Ideal.Quotient.mk p u) G = Ideal.Quotient.mk p (evalInl u G) := by
  let := quotientAlgebra p
  rw [evalInl, coe_eval₂RingHom, Polynomial.hom_eval₂, aeval_def]
  rfl

/-- The image modulo `p` of the linear form `∑ j, c j • X (inr j)`, as a combination of the images
of the coordinates `X (inr j)` with coefficients in the series in the first `d` variables. -/
theorem mk_linearForm (p : Ideal (ConvergentPowerSeries (Fin d ⊕ ι) 𝕜)) (c : ι → 𝕜) :
    letI := quotientAlgebra p
    Ideal.Quotient.mk p (linearForm (Sum.elim (0 : Fin d → 𝕜) c)) =
      ∑ j, algebraMap (ConvergentPowerSeries (Fin d) 𝕜) (ConvergentPowerSeries (Fin d ⊕ ι) 𝕜 ⧸ p)
        (algebraMap 𝕜 _ (c j)) * Ideal.Quotient.mk p (X (Sum.inr j)) := by
  let := quotientAlgebra p
  simp only [linearForm, map_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, map_mul]
  congr 1
  change _ = Ideal.Quotient.mk p (rename (𝕜 := 𝕜) Sum.inl (algebraMap 𝕜 _ (c j)))
  rw [AlgHom.commutes]

/-- A relation `r * x = H(u)` modulo `p`, in the quotient as an algebra, lifted to the series. -/
theorem exists_sub_evalInl_mem_of_mem_adjoin (p : Ideal (ConvergentPowerSeries (Fin d ⊕ ι) 𝕜))
    (c : ι → 𝕜) (r : ConvergentPowerSeries (Fin d) 𝕜) (x : ConvergentPowerSeries (Fin d ⊕ ι) 𝕜) :
    letI := quotientAlgebra p
    algebraMap (ConvergentPowerSeries (Fin d) 𝕜) (ConvergentPowerSeries (Fin d ⊕ ι) 𝕜 ⧸ p) r *
        Ideal.Quotient.mk p x ∈ Algebra.adjoin (ConvergentPowerSeries (Fin d) 𝕜)
          {Ideal.Quotient.mk p (linearForm (Sum.elim (0 : Fin d → 𝕜) c))} →
      ∃ H, rename Sum.inl r * x - evalInl (linearForm (Sum.elim 0 c)) H ∈ p := by
  let := quotientAlgebra p
  intro h
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨H, hH⟩ := (AlgHom.mem_range _).mp h
  refine ⟨H, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ← aeval_mk, hH,
    algebraMap_quotientAlgebra, sub_self]

variable [DecidableEq ι]

/-- The matrix of the substitution `X none ↦ ∑ j, c j • X (inr j)`, `X (some k) ↦ X (inl k)`. -/
def optionMatrix (c : ι → 𝕜) : Matrix (Option (Fin d)) (Fin d ⊕ ι) 𝕜 :=
  fun o => o.elim (Sum.elim 0 c) fun k => Pi.single (Sum.inl k) 1

theorem linSubst_optionMatrix_evalOption (c : ι → 𝕜) (P : (ConvergentPowerSeries (Fin d) 𝕜)[X]) :
    linSubst (optionMatrix c) (evalOption P) = evalInl (linearForm (Sum.elim 0 c)) P := by
  have hM : renameMatrix (Option.some : Fin d → Option (Fin d)) * optionMatrix c =
      renameMatrix (𝕜 := 𝕜) (Sum.inl : Fin d → Fin d ⊕ ι) := by
    ext k j
    simp [renameMatrix, optionMatrix, Matrix.mul_apply, Pi.single_apply]
  have h : (linSubst (optionMatrix c)).comp (rename (𝕜 := 𝕜) (Option.some : Fin d → _)) =
      rename Sum.inl := by
    rw [← linSubst_renameMatrix, ← linSubst_renameMatrix, linSubst_comp, hM]
  rw [evalOption, evalInl, coe_eval₂RingHom, coe_eval₂RingHom]
  refine (Polynomial.hom_eval₂ _ _ _ _).trans ?_
  have hX : (linSubst (optionMatrix (d := d) c)).toRingHom (X none) =
      linearForm (Sum.elim 0 c) :=
    linSubst_X _ _
  rw [hX]
  congr 1
  exact congrArg AlgHom.toRingHom h

section NoetherNormalization

variable {p : Ideal (ConvergentPowerSeries (Fin d ⊕ ι) 𝕜)}
  (hN : IsNoetherNormalization p (renameMatrix (Sum.inl : Fin d → Fin d ⊕ ι)))
include hN

theorem IsNoetherNormalization.injective_inl :
    letI := quotientAlgebra p
    Function.Injective (algebraMap (ConvergentPowerSeries (Fin d) 𝕜)
      (ConvergentPowerSeries (Fin d ⊕ ι) 𝕜 ⧸ p)) := by
  have h := hN.1
  rw [linSubst_renameMatrix] at h
  exact h

theorem IsNoetherNormalization.finite_inl :
    letI := quotientAlgebra p
    Module.Finite (ConvergentPowerSeries (Fin d) 𝕜) (ConvergentPowerSeries (Fin d ⊕ ι) 𝕜 ⧸ p) := by
  have h := hN.2
  rw [linSubst_renameMatrix] at h
  exact h

variable [Infinite 𝕜] [p.IsPrime]

/-- **A3.** The minimal polynomial over the series in the first `d` variables of a linear form
`u` in the last variables, modulo `p`. It is a Weierstrass polynomial, irreducible, and it
generates the polynomials that vanish at `u` modulo `p`. Weierstrass preparation of the image of
any monic polynomial that vanishes at `u` gives a Weierstrass polynomial that vanishes at `u` and
divides it, and the minimal polynomial is that one. -/
theorem exists_isDistinguishedAt_dvd_iff (c : ι → 𝕜) :
    ∃ Q : (ConvergentPowerSeries (Fin d) 𝕜)[X],
      Q.IsDistinguishedAt (IsLocalRing.maximalIdeal _) ∧ Irreducible Q ∧
        ∀ G, evalInl (linearForm (Sum.elim 0 c)) G ∈ p ↔ Q ∣ G := by
  classical
  let := quotientAlgebra p
  have := hN.finite_inl
  have : Module.IsTorsionFree (ConvergentPowerSeries (Fin d) 𝕜)
      (ConvergentPowerSeries (Fin d ⊕ ι) 𝕜 ⧸ p) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hN.injective_inl
  set s := linearForm (𝕜 := 𝕜) (Sum.elim (0 : Fin d → 𝕜) c)
  have hint : IsIntegral (ConvergentPowerSeries (Fin d) 𝕜) (Ideal.Quotient.mk p s) :=
    Algebra.IsIntegral.isIntegral _
  set Q := minpoly (ConvergentPowerSeries (Fin d) 𝕜) (Ideal.Quotient.mk p s)
  have key : ∀ G, evalInl s G ∈ p ↔ Q ∣ G := fun G => by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    rw [← aeval_mk]
    exact minpoly.isIntegrallyClosed_dvd_iff (R := ConvergentPowerSeries (Fin d) 𝕜)
      (S := ConvergentPowerSeries (Fin d ⊕ ι) 𝕜 ⧸ p) hint G
  have hQ : Q.Monic := minpoly.monic hint
  -- `evalOption Q` is regular in `w`, of the order of the first coefficient that is a unit
  have hex : ∃ k, MvPowerSeries.constantCoeff (Q.coeff k : MvPowerSeries (Fin d) 𝕜) ≠ 0 :=
    ⟨Q.natDegree, by rw [← leadingCoeff, hQ.leadingCoeff]; simp⟩
  have hreg : MvPowerSeries.IsRegularOfOrder none (Nat.find hex)
      (evalOption Q : MvPowerSeries (Option (Fin d)) 𝕜) :=
    ⟨fun k hk => by rw [coeff_single_evalOption]; exact not_not.mp (Nat.find_min hex hk),
      by rw [coeff_single_evalOption]; exact Nat.find_spec hex⟩
  obtain ⟨u, P, hu, hP, -, heq⟩ := exists_isDistinguishedAt_evalOption hreg
  have hPQ : P ∣ Q := dvd_of_evalOption_dvd hP ⟨u, by rw [heq, mul_comm]⟩
  have hQP : Q ∣ P := by
    rw [← key, ← linSubst_optionMatrix_evalOption]
    have h := (key Q).mpr dvd_rfl
    rw [← linSubst_optionMatrix_evalOption, heq, map_mul] at h
    refine ((Ideal.IsPrime.mem_or_mem ‹_› h).resolve_left fun h' => ?_)
    exact Ideal.IsPrime.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem _ h' (hu.map _))
  have hPeq : Q = P := eq_of_monic_of_associated hQ hP.monic (associated_of_dvd_dvd hQP hPQ)
  exact ⟨Q, hPeq ▸ hP, minpoly.irreducible hint, key⟩

/-- **A3** for a coordinate: each coordinate `X (inr j)` is a root modulo `p` of an irreducible
Weierstrass polynomial over the series in the first `d` variables. -/
theorem exists_isDistinguishedAt_mem (j : ι) :
    ∃ Q : (ConvergentPowerSeries (Fin d) 𝕜)[X],
      Q.IsDistinguishedAt (IsLocalRing.maximalIdeal _) ∧ Irreducible Q ∧
        evalInl (X (Sum.inr j)) Q ∈ p := by
  obtain ⟨Q, hQ, hirr, key⟩ := exists_isDistinguishedAt_dvd_iff hN (Pi.single j 1)
  have h : linearForm (𝕜 := 𝕜) (Sum.elim (0 : Fin d → 𝕜) (Pi.single j 1)) = X (Sum.inr j) := by
    rw [← linearForm_single]
    congr 1
    ext k
    cases k <;> simp [Pi.single_apply]
  exact ⟨Q, hQ, hirr, h ▸ (key Q).mpr dvd_rfl⟩

end NoetherNormalization

end Algebraic

section Fibre

open MvPowerSeries (sumAt sumTerm)

/-- A polynomial over functions that vanishes as a polynomial over germs vanishes at each point
near the base point: it has finitely many coefficients. -/
theorem _root_.Polynomial.eventually_map_evalRingHom_eq_zero {α R : Type*} [CommRing R]
    {l : Filter α} {Z : (α → R)[X]} (h : Z.map (Germ.coeRingHom l) = 0) :
    ∀ᶠ y in l, Z.map (Pi.evalRingHom (fun _ : α => R) y) = 0 := by
  have hk : ∀ k ∈ Z.support, ∀ᶠ y in l, Z.coeff k y = 0 := fun k _ => by
    have h' := congrArg (coeff · k) h
    simp only [coeff_map, coeff_zero] at h'
    exact Germ.coe_eq.mp h'
  filter_upwards [(Filter.eventually_all_finset _).mpr hk] with y hy
  ext k
  rw [coeff_map, coeff_zero]
  by_cases hk : k ∈ Z.support
  · exact hy k hk
  · rw [notMem_support_iff.mp hk]
    rfl

variable {σ 𝕜 : Type*} [Fintype σ] [NontriviallyNormedField 𝕜]

/-- The polynomial whose coefficients are the sums of the coefficients of `P`, as functions. -/
def funPoly (P : (ConvergentPowerSeries σ 𝕜)[X]) : ((σ → 𝕜) → 𝕜)[X] :=
  P.sum fun k a => monomial k (sumAt (a : MvPowerSeries σ 𝕜))

theorem coeff_funPoly (P : (ConvergentPowerSeries σ 𝕜)[X]) (k : ℕ) :
    (funPoly P).coeff k = sumAt (P.coeff k : MvPowerSeries σ 𝕜) := by
  rw [funPoly, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h]
    funext y
    simp [sumAt, sumTerm]

/-- The fibre polynomial `P(y, ·)` of a polynomial `P` over the convergent power series, at a
point `y`: its coefficients are the sums of the coefficients of `P` at `y`. -/
def fiberPoly (P : (ConvergentPowerSeries σ 𝕜)[X]) (y : σ → 𝕜) : 𝕜[X] :=
  (funPoly P).map (Pi.evalRingHom (fun _ : σ → 𝕜 => 𝕜) y)

theorem coeff_fiberPoly (P : (ConvergentPowerSeries σ 𝕜)[X]) (y : σ → 𝕜) (k : ℕ) :
    (fiberPoly P y).coeff k = sumAt (P.coeff k : MvPowerSeries σ 𝕜) y := by
  rw [fiberPoly, coeff_map, coeff_funPoly]
  rfl

variable [CompleteSpace 𝕜]

theorem map_funPoly (P : (ConvergentPowerSeries σ 𝕜)[X]) :
    (funPoly P).map (Germ.coeRingHom (𝓝 (0 : σ → 𝕜))) = P.map (germHom σ 𝕜) := by
  ext k
  rw [coeff_map, coeff_map, coeff_funPoly, germHom_apply]
  rfl

/-- If `Q * a + Q' * b = δ` over the convergent power series, then near the origin, at each
point `y` where the sum of `δ` does not vanish, the fibre polynomial `Q(y, ·)` is separable: it
has no repeated root. -/
theorem eventually_separable_fiberPoly {Q a b : (ConvergentPowerSeries σ 𝕜)[X]}
    {δ : ConvergentPowerSeries σ 𝕜} (h : Q * a + derivative Q * b = C δ) :
    ∀ᶠ y in 𝓝 0, sumAt (δ : MvPowerSeries σ 𝕜) y ≠ 0 → (fiberPoly Q y).Separable := by
  let Z := funPoly Q * funPoly a + derivative (funPoly Q) * funPoly b -
    C (sumAt (δ : MvPowerSeries σ 𝕜))
  have hZ : Z.map (Germ.coeRingHom (𝓝 (0 : σ → 𝕜))) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      ← derivative_map, map_funPoly, map_funPoly, map_funPoly, derivative_map,
      ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, h, map_C, map_C,
      sub_eq_zero]
    rfl
  filter_upwards [eventually_map_evalRingHom_eq_zero hZ] with y hy hδ
  rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
    ← derivative_map, map_C, sub_eq_zero] at hy
  change fiberPoly Q y * fiberPoly a y + derivative (fiberPoly Q y) * fiberPoly b y =
    C (sumAt (δ : MvPowerSeries σ 𝕜) y) at hy
  refine ⟨C (sumAt (δ : MvPowerSeries σ 𝕜) y)⁻¹ * fiberPoly a y,
    C (sumAt (δ : MvPowerSeries σ 𝕜) y)⁻¹ * fiberPoly b y, ?_⟩
  rw [show C (sumAt (δ : MvPowerSeries σ 𝕜) y)⁻¹ * fiberPoly a y * fiberPoly Q y +
      C (sumAt (δ : MvPowerSeries σ 𝕜) y)⁻¹ * fiberPoly b y * derivative (fiberPoly Q y) =
      C (sumAt (δ : MvPowerSeries σ 𝕜) y)⁻¹ *
        (fiberPoly Q y * fiberPoly a y + derivative (fiberPoly Q y) * fiberPoly b y) by ring,
    hy, ← C_mul, inv_mul_cancel₀ hδ, C_1]

end Fibre

section Primitive

open MvPowerSeries (sumAt)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜] {d : ℕ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {p : Ideal (ConvergentPowerSeries (Fin d ⊕ ι) 𝕜)}
  [p.IsPrime] (hN : IsNoetherNormalization p (renameMatrix (Sum.inl : Fin d → Fin d ⊕ ι)))
include hN

omit [CompleteSpace 𝕜] in
/-- The bad linear forms of the primitive element theorem, for the coordinates modulo `p`: outside
finitely many proper subspaces, some nonzero `δ₀` times each coordinate is a polynomial in the
linear form modulo `p`. -/
theorem exists_finite_submodule_mem :
    ∃ V : Set (Submodule 𝕜 (ι → 𝕜)), V.Finite ∧ (∀ W ∈ V, W ≠ ⊤) ∧
      ∀ c : ι → 𝕜, (∀ W ∈ V, c ∉ W) → ∃ δ₀ : ConvergentPowerSeries (Fin d) 𝕜, δ₀ ≠ 0 ∧
        ∀ j, ∃ H : (ConvergentPowerSeries (Fin d) 𝕜)[X],
          rename Sum.inl δ₀ * X (Sum.inr j) - evalInl (linearForm (Sum.elim 0 c)) H ∈ p := by
  have : Infinite 𝕜 := Infinite.of_injective ((↑) : ℕ → 𝕜) Nat.cast_injective
  have : CharZero (ConvergentPowerSeries (Fin d) 𝕜) :=
    charZero_of_injective_algebraMap (algebraMap 𝕜 _).injective
  let := quotientAlgebra p
  have := hN.finite_inl
  have hinj : Function.Injective (algebraMap (ConvergentPowerSeries (Fin d) 𝕜)
      (ConvergentPowerSeries (Fin d ⊕ ι) 𝕜 ⧸ p)) := hN.injective_inl
  have hP := exists_finite_submodule_primitive (𝕜 := 𝕜)
    (R := ConvergentPowerSeries (Fin d) 𝕜) (A := ConvergentPowerSeries (Fin d ⊕ ι) 𝕜 ⧸ p) hinj
    fun j : ι => Ideal.Quotient.mk p (X (Sum.inr j))
  obtain ⟨V, hVfin, hVtop, hV⟩ := hP
  refine ⟨V, hVfin, hVtop, fun c hc => ?_⟩
  obtain ⟨δ₀, hδ₀, hmem⟩ := hV c hc
  refine ⟨δ₀, hδ₀, fun j => ?_⟩
  have hj := hmem j
  rw [← mk_linearForm p c] at hj
  exact exists_sub_evalInl_mem_of_mem_adjoin p c δ₀ _ hj

/-- **A4** for every good linear form. Outside finitely many proper subspaces, every linear form
`u = ∑ j, c j • X (inr j)` is a primitive element:

* `Q` is the minimal polynomial of `u` modulo `p` (A3): a Weierstrass polynomial, irreducible,
  and the generator of the relations of `u` modulo `p`;
* `δ ≠ 0`, and near the origin, at each point `y` with `δ(y) ≠ 0`, the fibre polynomial
  `Q(y, ·)` is separable, so it has no repeated root;
* `δ` times each coordinate `X (inr j)` is a polynomial in `u` modulo `p`.

Here `δ = Q.discr * δ₀`, with `δ₀` the discriminant of the power basis of `u` in the fraction
fields (Mathlib's `Algebra.discr_mul_isIntegral_mem_adjoin`). It is not `Q.discr` itself because
Mathlib has no lemma relating `Polynomial.discr` to `Algebra.discr`; `Q.discr ∣ δ` is what gives
the separability of the fibres, through the Sylvester relation `Q * a + Q' * b = δ`. -/
theorem exists_finite_submodule_primitive_discr :
    ∃ V : Set (Submodule 𝕜 (ι → 𝕜)), V.Finite ∧ (∀ W ∈ V, W ≠ ⊤) ∧
      ∀ c : ι → 𝕜, (∀ W ∈ V, c ∉ W) →
        ∃ (Q : (ConvergentPowerSeries (Fin d) 𝕜)[X]) (δ : ConvergentPowerSeries (Fin d) 𝕜),
          Q.IsDistinguishedAt (IsLocalRing.maximalIdeal _) ∧ Irreducible Q ∧
          (∀ G, evalInl (linearForm (Sum.elim 0 c)) G ∈ p ↔ Q ∣ G) ∧
          δ ≠ 0 ∧ Q.discr ∣ δ ∧
          (∀ᶠ y in 𝓝 0, sumAt (δ : MvPowerSeries (Fin d) 𝕜) y ≠ 0 →
            (fiberPoly Q y).Separable) ∧
          ∀ j, ∃ H : (ConvergentPowerSeries (Fin d) 𝕜)[X],
            rename Sum.inl δ * X (Sum.inr j) - evalInl (linearForm (Sum.elim 0 c)) H ∈ p := by
  classical
  have : Infinite 𝕜 := Infinite.of_injective ((↑) : ℕ → 𝕜) Nat.cast_injective
  have : CharZero (ConvergentPowerSeries (Fin d) 𝕜) :=
    charZero_of_injective_algebraMap (algebraMap 𝕜 _).injective
  obtain ⟨V, hVfin, hVtop, hV⟩ := exists_finite_submodule_mem hN
  refine ⟨V, hVfin, hVtop, fun c hc => ?_⟩
  obtain ⟨Q, hQd, hirr, key⟩ := exists_isDistinguishedAt_dvd_iff hN c
  obtain ⟨δ₀, hδ₀, hmem⟩ := hV c hc
  have hQ : Q.Monic := hQd.monic
  have hdeg : 0 < Q.degree := hQ.degree_pos_of_not_isUnit hirr.not_isUnit
  obtain ⟨a, b, hab⟩ := exists_mul_add_derivative_mul_eq_C hQ hdeg (dvd_mul_right Q.discr δ₀)
  refine ⟨Q, Q.discr * δ₀, hQd, hirr, key,
    mul_ne_zero (discr_ne_zero_of_irreducible hQ hirr) hδ₀, dvd_mul_right _ _,
    eventually_separable_fiberPoly hab, fun j => ?_⟩
  obtain ⟨H, hH⟩ := hmem j
  refine ⟨C Q.discr * H, ?_⟩
  have h2 := p.mul_mem_left (rename Sum.inl Q.discr) hH
  convert h2 using 1
  rw [map_mul, map_mul,
    show evalInl (linearForm (Sum.elim 0 c)) (C Q.discr) = rename Sum.inl Q.discr from
      eval₂_C _ _]
  ring

/-- **A5.** The primitive element of a prime `p` in normal position, chosen to separate finitely
many given points: the linear form `c` of `exists_finite_submodule_primitive_discr` can also avoid
the hyperplanes on which two given points of `F` have the same value. -/
theorem exists_primitive_separating (F : Finset (ι → 𝕜)) :
    ∃ (c : ι → 𝕜) (Q : (ConvergentPowerSeries (Fin d) 𝕜)[X]) (δ : ConvergentPowerSeries (Fin d) 𝕜),
      Set.InjOn (fun w : ι → 𝕜 => ∑ j, c j * w j) F ∧
      Q.IsDistinguishedAt (IsLocalRing.maximalIdeal _) ∧ Irreducible Q ∧
      (∀ G, evalInl (linearForm (Sum.elim 0 c)) G ∈ p ↔ Q ∣ G) ∧
      δ ≠ 0 ∧ Q.discr ∣ δ ∧
      (∀ᶠ y in 𝓝 0, sumAt (δ : MvPowerSeries (Fin d) 𝕜) y ≠ 0 → (fiberPoly Q y).Separable) ∧
      ∀ j, ∃ H : (ConvergentPowerSeries (Fin d) 𝕜)[X],
        rename Sum.inl δ * X (Sum.inr j) - evalInl (linearForm (Sum.elim 0 c)) H ∈ p := by
  classical
  obtain ⟨V, hVfin, hVtop, hV⟩ := exists_finite_submodule_primitive_discr hN
  -- the hyperplanes of the linear forms that do not separate two points of `F`
  let J := {ww : F × F // ww.1 ≠ ww.2}
  let W : V ⊕ J → Submodule 𝕜 (ι → 𝕜) := Sum.elim (fun W => W.1)
    fun ww => Submodule.kerSum (RingHom.id 𝕜) ((ww.1.1 : ι → 𝕜) - ww.1.2)
  have : Finite V := hVfin.to_subtype
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W (by
    rintro (⟨W, hW⟩ | ⟨⟨w, w'⟩, hne⟩)
    · exact hVtop W hW
    · exact Submodule.kerSum_ne_top _ (sub_ne_zero.mpr fun h => hne (Subtype.ext h)))
  obtain ⟨Q, δ, h⟩ := hV c fun W hW => hc (Sum.inl ⟨W, hW⟩)
  refine ⟨c, Q, δ, fun w hw w' hw' hww => ?_, h⟩
  by_contra hne
  refine hc (Sum.inr ⟨(⟨w, hw⟩, ⟨w', hw'⟩), fun h' => hne (congrArg Subtype.val h')⟩) ?_
  change ∑ j, (RingHom.id 𝕜) (c j) * ((w : ι → 𝕜) - w') j = 0
  simp only [RingHom.id_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr hww

/-- **A4.** Primitive element and discriminant. A generic linear form `u` in the last variables
has an irreducible Weierstrass minimal polynomial `Q` modulo `p`, which generates the relations of
`u` modulo `p`. There is `δ ≠ 0` such that near the origin, at each point `y` with `δ(y) ≠ 0`, the
fibre polynomial `Q(y, ·)` is separable (no repeated root), and `δ` times each coordinate is a
polynomial in `u` modulo `p`.

`δ` is a multiple `Q.discr * δ₀` of the discriminant of `Q`, not `Q.discr` itself: `δ₀` is the
discriminant of the power basis of `u` over the fraction field, which Mathlib's
`Algebra.discr_mul_isIntegral_mem_adjoin` provides, and Mathlib has no lemma relating it to
`Polynomial.discr`. The separability of the fibres comes from `Q.discr ∣ δ`, through the Sylvester
relation `Q * a + Q' * b = δ`. This is A5 with no points to separate. -/
theorem exists_primitive_discr :
    ∃ (c : ι → 𝕜) (Q : (ConvergentPowerSeries (Fin d) 𝕜)[X]) (δ : ConvergentPowerSeries (Fin d) 𝕜),
      Q.IsDistinguishedAt (IsLocalRing.maximalIdeal _) ∧ Irreducible Q ∧
      (∀ G, evalInl (linearForm (Sum.elim 0 c)) G ∈ p ↔ Q ∣ G) ∧
      δ ≠ 0 ∧ Q.discr ∣ δ ∧
      (∀ᶠ y in 𝓝 0, sumAt (δ : MvPowerSeries (Fin d) 𝕜) y ≠ 0 → (fiberPoly Q y).Separable) ∧
      ∀ j, ∃ H : (ConvergentPowerSeries (Fin d) 𝕜)[X],
        rename Sum.inl δ * X (Sum.inr j) - evalInl (linearForm (Sum.elim 0 c)) H ∈ p := by
  obtain ⟨c, Q, δ, -, h⟩ := exists_primitive_separating hN ∅
  exact ⟨c, Q, δ, h⟩

end Primitive

end ConvergentPowerSeries
