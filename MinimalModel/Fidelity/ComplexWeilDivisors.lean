/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.DedekindDomain.Dvr
import MinimalModel.Fidelity.ComplexDivisors
import MinimalModel.Kahler.ComplexWeilDivisor

/-!
# Fidelity checks for the Weil divisors and the orders on reduced complex spaces

This file checks the Weil divisors and the orders of `MinimalModel/Kahler/ComplexWeilDivisor.lean` on the complex line (route R9, layer 2).

* F2: each point of the line is a prime divisor (`complexLine_isPrimeDivisor_singleton`), so it gives a Weil divisor (`linePointWeilDivisor`).
* F3: the line is not a prime divisor of itself, because its dimension is not one less than the dimension of the line (`complexLine_not_isPrimeDivisor_univ`).
* F2: the order of the divisor of `z - p` along the point `p` is one (`orderAt_lineDivisor_self`), and its order along another point `q` is zero (`orderAt_lineDivisor_of_ne`).
* F3: the order of the negative of the divisor of `z - p` along `p` is `-1`, so the order sees the sign of a divisor.
-/

open TopologicalSpace CategoryTheory Opposite AlgebraicGeometry IsDedekindDomain

noncomputable section

namespace MinimalModel

open ReducedComplexSpace

/-- A germ on the line is in the maximal ideal exactly when the germ of `z - p` at `y` vanishes at `y`. -/
theorem germ_lineFunction_mem_maximalIdeal_iff (p y : complexLineComplexSpace.toLocallyRingedSpace) :
    complexLineComplexSpace.toLocallyRingedSpace.presheaf.germ ⊤ y trivial (lineFunction p) ∈
      IsLocalRing.maximalIdeal _ ↔ y = p := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_germ_lineFunction_iff, not_not]

/-- F2: a point of the complex line is an analytic subset, the zero set of `z - p`. -/
theorem complexLine_isAnalyticSubset_singleton (p : complexLineComplexSpace.toLocallyRingedSpace) :
    complexLineComplexSpace.IsAnalyticSubset {p} := fun _ =>
  ⟨⊤, trivial, 1, fun _ => lineFunction p, fun y _ => by
    simp only [Set.mem_singleton_iff, forall_const]
    exact (germ_lineFunction_mem_maximalIdeal_iff p y).symm⟩

/-- F2: each point of the complex line is a prime divisor. -/
theorem complexLine_isPrimeDivisor_singleton (p : complexLineComplexSpace.toLocallyRingedSpace) :
    complexLineComplexSpace.IsPrimeDivisor {p} := by
  refine ⟨⟨complexLine_isAnalyticSubset_singleton p, Set.singleton_nonempty p,
    fun A B _ _ h => ?_⟩, fun x hx => ?_⟩
  · have hp : p ∈ A ∪ B := h ▸ rfl
    rcases hp with hpA | hpB
    · exact Or.inl (Set.Subset.antisymm (Set.singleton_subset_iff.mpr hpA)
        (h ▸ Set.subset_union_left))
    · exact Or.inr (Set.Subset.antisymm (Set.singleton_subset_iff.mpr hpB)
        (h ▸ Set.subset_union_right))
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [analyticDimAt_singleton, complexLineComplexSpace_dimAt, zero_add]

/-- The point `p` of the line as a prime divisor. -/
def linePrimeDivisor (p : complexLineComplexSpace.toLocallyRingedSpace) :
    complexLineComplexSpace.PrimeDivisor :=
  ⟨{p}, complexLine_isPrimeDivisor_singleton p⟩

/-- F2: the point `p` of the line as a Weil divisor. -/
def linePointWeilDivisor (p : complexLineComplexSpace.toLocallyRingedSpace) :
    complexLineComplexSpace.WeilDivisor :=
  WeilDivisor.ofPrime (linePrimeDivisor p)

/-- On the line, a function whose germs vanish at all points of an open set has the germ zero. So the ideal of the whole line at a point is zero. -/
theorem complexLine_vanishingIdeal_univ (x : complexLineComplexSpace.toLocallyRingedSpace) :
    complexLineComplexSpace.vanishingIdeal Set.univ x = ⊥ := by
  refine (Ideal.span_eq_bot).mpr ?_
  rintro _ ⟨U, hx, f, rfl, hf⟩
  let U' : Opens (TopCat.of complexLineLocalModel.A) := U
  let f' : lineSheaf.obj (op U') := f
  have h : ∀ y : U', f'.1 y = 0 := fun y => by
    have hy : ¬ IsUnit (lineSheaf.germ U' y.1 y.2 f') := hf y.1 y.2 trivial
    rw [analyticRestrictionSheafCommRing.isUnit_stalk_iff, not_not] at hy
    rw [← hy]
    exact (analyticRestrictionSheafCommRing.eval_germ _ _ _ _).symm
  have h0 : lineSheaf.germ U' x hx 0 = 0 := map_zero _
  change lineSheaf.germ U' x hx f' = 0
  rw [← h0]
  exact analyticRestrictionSheafCommRing.germ_eq_of_forall (W := U') le_rfl le_rfl hx f' 0
    fun y => h y

/-- F3: the complex line is not a prime divisor of itself. Its dimension at each point is one, not zero. -/
theorem complexLine_not_isPrimeDivisor_univ :
    ¬ complexLineComplexSpace.IsPrimeDivisor Set.univ := by
  intro h
  let x : complexLineComplexSpace.toLocallyRingedSpace := linePoint 0
  have hx := h.2 x trivial
  have hdim : complexLineComplexSpace.analyticDimAt Set.univ x = 1 := by
    change ringKrullDim (_ ⧸ complexLineComplexSpace.vanishingIdeal Set.univ x) = 1
    rw [complexLine_vanishingIdeal_univ, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      IsDiscreteValuationRing.ringKrullDim_eq_one]
  rw [hdim, complexLineComplexSpace_dimAt] at hx
  exact absurd hx (by decide)

/-- The local ring of the line at a point, localized at its maximal ideal, is a discrete valuation ring. -/
instance (p : complexLineComplexSpace.toLocallyRingedSpace) :
    IsDiscreteValuationRing (Localization.AtPrime (IsLocalRing.maximalIdeal
      (complexLineComplexSpace.toLocallyRingedSpace.presheaf.stalk p))) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    (complexLineComplexSpace.toLocallyRingedSpace.presheaf.stalk p)
    (IsDiscreteValuationRing.not_a_field _) _

/-- F2: the order of the divisor of `z - p` along the point `p` is one. -/
theorem orderAt_lineDivisor_self (p : complexLineComplexSpace.toLocallyRingedSpace) :
    (lineDivisor p).orderAt (IsLocalRing.maximalIdeal
      (complexLineComplexSpace.toLocallyRingedSpace.presheaf.stalk p)) = 1 := by
  set R := complexLineComplexSpace.toLocallyRingedSpace.presheaf.stalk p
  set π := complexLineComplexSpace.toLocallyRingedSpace.presheaf.germ ⊤ p trivial (lineFunction p)
  have hπ : π ≠ 0 := germ_lineFunction_ne_zero p p
  have hspan : (primeDivisorPoint (IsLocalRing.maximalIdeal R)).asIdeal =
      Ideal.span {algebraMap R (Localization.AtPrime (IsLocalRing.maximalIdeal R)) π} := by
    change IsLocalRing.maximalIdeal _ = _
    calc _ = Ideal.map (algebraMap R (Localization.AtPrime (IsLocalRing.maximalIdeal R)))
          (IsLocalRing.maximalIdeal R) :=
          (IsLocalization.AtPrime.map_eq_maximalIdeal (IsLocalRing.maximalIdeal R) _).symm
      _ = Ideal.map (algebraMap R (Localization.AtPrime (IsLocalRing.maximalIdeal R)))
          (Ideal.span {π}) := congrArg _ (maximalIdeal_eq_span_lineUniformizer p)
      _ = _ := by rw [Ideal.map_span, Set.image_singleton]
  have hv : primeValuation (IsLocalRing.maximalIdeal R) π = WithZero.exp (-1 : ℤ) :=
    HeightOneSpectrum.intValuation_singleton _
      (IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors _
        (IsLocalRing.maximalIdeal R).primeCompl_le_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hπ)) hspan
  have h := coe_orderAt_divisorOf (IsLocalRing.maximalIdeal R) (lineFunction p)
    (nonZeroDivisorGerms_lineFunction p)
  rw [hv, WithZero.exp, WithZero.coe_inj] at h
  have h' := congrArg Multiplicative.toAdd h
  simp only [toAdd_ofAdd, neg_inj] at h'
  exact h'

/-- F2: the order of the divisor of `z - p` along another point `q` is zero. -/
theorem orderAt_lineDivisor_of_ne {p q : complexLineComplexSpace.toLocallyRingedSpace} (h : q ≠ p) :
    (lineDivisor p).orderAt (IsLocalRing.maximalIdeal
      (complexLineComplexSpace.toLocallyRingedSpace.presheaf.stalk q)) = 0 := by
  refine CartierDivisor.orderAt_eq_zero _ ?_
  by_contra hq
  have : q ∈ (lineDivisor p).support := hq
  rw [support_lineDivisor] at this
  exact h this

/-- F3: the order of the negative of the divisor of `z - p` along `p` is `-1`. -/
theorem orderAt_neg_lineDivisor_self (p : complexLineComplexSpace.toLocallyRingedSpace) :
    (-lineDivisor p).orderAt (IsLocalRing.maximalIdeal
      (complexLineComplexSpace.toLocallyRingedSpace.presheaf.stalk p)) = -1 := by
  rw [CartierDivisor.orderAt_neg, orderAt_lineDivisor_self]

end MinimalModel
