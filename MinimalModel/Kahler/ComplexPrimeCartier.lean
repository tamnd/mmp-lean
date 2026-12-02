/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Kahler.ComplexLocalEquation
import MinimalModel.Kahler.ComplexQFactorial

/-!
# A prime divisor of a complex manifold is Cartier

Let `X` be a reduced complex space with only regular points, that is a complex manifold. Let `Z` be a prime divisor of `X`. This file glues the local equations of `Z` into a Cartier divisor. The Weil divisor of this Cartier divisor is `Z` (`ReducedComplexSpace.IsPrimeDivisor.isCartier`). This is step P7f of the plan `docs/fidelity/S59-instance.md`. It is fact 4 (gluing) of that plan.

* **Local equations** (`ReducedComplexSpace.IsPrimeDivisor.exists_vanishingIdeal_eq_span`): each point `x` has an open neighbourhood `W` and a section `F` on `W`. At each point `y` of `W`, the germ of `F` generates the ideal of `Z`. This germ is not zero, because `Z` is not a neighbourhood of `y` (`ReducedComplexSpace.IsPrimeDivisor.vanishingIdeal_ne_bot`).
* **Gluing** (`ReducedComplexSpace.IsPrimeDivisor.cartierDivisor`): at each point `y`, we take the class in `𝓜*/𝓞*` of a generator of the ideal of `Z`. Two generators differ by a unit, so the class does not depend on the generator. Near `x`, the class is the class of the germ of `F`.
* **The Weil divisor**: a squarefree germ `f` generates the ideal of `Z` at `y`. Let `p` be a prime ideal of height one. The order of `f` along `p` is one if `f ∈ p`, and zero if not (`intValuation_algebraMap_eq_exp_neg_one`). The germ `f` is in `p` if and only if `p` is a minimal prime of the ideal of `Z` (`Ideal.mem_minimalPrimes_span_singleton_iff`). This gives the coefficient of `WeilDivisor.ofPrime Z` along `p` (`ReducedComplexSpace.WeilDivisor.germCoeff_ofPrime`).

This file does not state S59 `KahlerThreefoldMMP` (Höring-Peternell).
-/

open Set Filter Topology TopologicalSpace CategoryTheory AlgebraicGeometry Opposite
  IsDedekindDomain

noncomputable section

namespace MinimalModel

namespace ReducedComplexSpace

variable {X : ReducedComplexSpace} {Z : Set X.toLocallyRingedSpace} {x : X.toLocallyRingedSpace}

/-- Two associated germs that are not zero divisors have the same class in `𝓜*/𝓞*`. -/
theorem CartierGerm.mk_eq_mk_of_associated {a b : X.toLocallyRingedSpace.presheaf.stalk x}
    (ha : a ∈ nonZeroDivisors _) (hb : b ∈ nonZeroDivisors _) (h : Associated a b) :
    CartierGerm.mk ⟨a, ha⟩ = CartierGerm.mk ⟨b, hb⟩ := by
  obtain ⟨u, hu⟩ := h
  rw [CartierGerm.mk_mul_of_eq hb ha u.isUnit.mem_nonZeroDivisors hu.symm,
    (CartierGerm.mk_eq_one_iff ⟨_, u.isUnit.mem_nonZeroDivisors⟩).mpr u.isUnit]
  exact (mul_one (CartierGerm.mk (⟨a, ha⟩ : nonZeroDivisors _))).symm

/-- At a regular point, the ideal of a prime divisor is not zero. If it is zero, the dimension of the divisor at the point is the dimension of `X`, which is not possible. -/
theorem IsPrimeDivisor.vanishingIdeal_ne_bot (hZ : X.IsPrimeDivisor Z) (hx : X.IsRegularAt x) :
    X.vanishingIdeal Z x ≠ ⊥ := by
  intro h
  by_cases hxZ : x ∈ Z
  · have := hx.isNormalAt.1
    have hd := hZ.2 x hxZ
    rw [analyticDimAt, h, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _), dimAt] at hd
    have hfin : ringKrullDim (X.toLocallyRingedSpace.presheaf.stalk x) < ⊤ := ringKrullDim_lt_top
    have hbot : ringKrullDim (X.toLocallyRingedSpace.presheaf.stalk x) ≠ ⊥ := ringKrullDim_ne_bot
    generalize ringKrullDim (X.toLocallyRingedSpace.presheaf.stalk x) = d at hd hfin hbot
    induction d using WithBot.recBotCoe with
    | bot => exact hbot rfl
    | coe d =>
      induction d using ENat.recTopCoe with
      | top => exact hfin.ne rfl
      | coe k =>
        norm_cast at hd
        omega
  · rw [hZ.1.1.vanishingIdeal_eq_top hxZ] at h
    exact top_ne_bot h

/-- A prime divisor, as an element of `X.PrimeDivisor`. -/
def IsPrimeDivisor.primeDivisor (hZ : X.IsPrimeDivisor Z) : X.PrimeDivisor :=
  ⟨Z, hZ⟩

variable (hX : ∀ x, X.IsRegularAt x) (hZ : X.IsPrimeDivisor Z)
include hX hZ

/-- A generator of the ideal of `Z` at `y` is not a zero divisor. -/
theorem IsPrimeDivisor.mem_nonZeroDivisors {y : X.toLocallyRingedSpace}
    {a : X.toLocallyRingedSpace.presheaf.stalk y} (ha : X.vanishingIdeal Z y = Ideal.span {a}) :
    a ∈ nonZeroDivisors _ := by
  have := (hX y).isNormalAt.1
  refine mem_nonZeroDivisors_of_ne_zero fun h0 => hZ.vanishingIdeal_ne_bot (hX y) ?_
  rw [ha, h0, Ideal.span_singleton_eq_bot]

/-- The class in `𝓜*/𝓞*` of a generator of the ideal of `Z` at `y`. -/
def IsPrimeDivisor.cartierGerm (y : X.toLocallyRingedSpace) : X.CartierGerm y :=
  CartierGerm.mk ⟨_, hZ.mem_nonZeroDivisors hX
    (hZ.exists_squarefree_vanishingIdeal' (hX y)).choose_spec.2⟩

/-- Each generator of the ideal of `Z` at `y` has the class `cartierGerm`. -/
theorem IsPrimeDivisor.cartierGerm_eq {y : X.toLocallyRingedSpace}
    {a : X.toLocallyRingedSpace.presheaf.stalk y} (ha : X.vanishingIdeal Z y = Ideal.span {a}) :
    hZ.cartierGerm hX y = CartierGerm.mk ⟨a, hZ.mem_nonZeroDivisors hX ha⟩ := by
  have := (hX y).isNormalAt.1
  have h := (hZ.exists_squarefree_vanishingIdeal' (hX y)).choose_spec.2
  exact CartierGerm.mk_eq_mk_of_associated _ _
    (Ideal.span_singleton_eq_span_singleton.mp (h.symm.trans ha))

/-- **Gluing.** The Cartier divisor of a prime divisor `Z` of a complex manifold. At each point, it is the class of a generator of the ideal of `Z`. -/
def IsPrimeDivisor.cartierDivisor : X.CartierDivisor :=
  Additive.ofMul ⟨hZ.cartierGerm hX, fun x => by
    obtain ⟨W, hxW, F, hF⟩ := hZ.exists_vanishingIdeal_eq_span (hX x)
    refine ⟨W, hxW, F, 1, fun y hy => hZ.mem_nonZeroDivisors hX (hF y hy),
      fun y hy => by simp, fun y hy => ?_⟩
    rw [hZ.cartierGerm_eq hX (hF y hy), (CartierGerm.mk_eq_one_iff
      ⟨X.toLocallyRingedSpace.presheaf.germ W y hy 1, by simp⟩).mpr (by simp), div_one]⟩

/-- The germ of the Cartier divisor of `Z` at `y` is `cartierGerm`. -/
theorem IsPrimeDivisor.germ_cartierDivisor (y : X.toLocallyRingedSpace) :
    (hZ.cartierDivisor hX).germ y = hZ.cartierGerm hX y :=
  rfl

/-- Let `p` be a prime ideal of height one at `y`. The order of the Cartier divisor of `Z` along `p` is one if `p` is a minimal prime of the ideal of `Z` at `y`, and zero if not. -/
theorem IsPrimeDivisor.localWeil_cartierDivisor (y : X.toLocallyRingedSpace)
    (hy : X.IsNormalAt y) (p : X.PrimeDivisorGerm y) :
    (hZ.cartierDivisor hX).localWeil hy p =
      WeilDivisor.germCoeff y p.1 (WeilDivisor.ofPrime hZ.primeDivisor) := by
  classical
  have := hy.1
  have := p.2.1
  have := hy.isDiscreteValuationRing p
  have := (hX y).uniqueFactorizationMonoid
  obtain ⟨f, hf, hZf⟩ := hZ.exists_squarefree_vanishingIdeal' (hX y)
  have hf0 : f ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨f, hZ.mem_nonZeroDivisors hX hZf⟩
  rw [WeilDivisor.germCoeff_ofPrime, CartierDivisor.localWeil_apply]
  change -Multiplicative.toAdd (orderHom p.1 (hZ.cartierGerm hX y)) = _
  rw [hZ.cartierGerm_eq hX hZf]
  have hmem : hZ.primeDivisor ∈ X.germPrimeDivisors y p.1 ↔ f ∈ p.1 := by
    change y ∈ Z ∧ p.1 ∈ (X.vanishingIdeal Z y).minimalPrimes ↔ _
    rw [hZf, Ideal.mem_minimalPrimes_span_singleton_iff hf0 p.2.2]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    by_contra hyZ
    rw [hZ.1.1.vanishingIdeal_eq_top hyZ, eq_comm, Ideal.span_singleton_eq_top] at hZf
    exact p.2.1.ne_top (Ideal.eq_top_of_isUnit_mem _ h hZf)
  have hv := coe_orderHom_mk p.1 ⟨f, hZ.mem_nonZeroDivisors hX hZf⟩
  by_cases hfp : f ∈ p.1
  · simp only [hmem.mpr hfp, ↓reduceIte]
    obtain ⟨g, hgp, hg⟩ := p.2.1.exists_mem_prime_of_ne_bot
      (Ideal.ne_bot_of_height_eq_one p.2.2)
    have hpg := p.1.eq_span_singleton_of_height_eq_one p.2.2 hgp hg
    have he : primeValuation p.1 f = WithZero.exp (-1) :=
      intValuation_algebraMap_eq_exp_neg_one _ hg hpg hf hfp
    have ho : orderHom p.1 (CartierGerm.mk ⟨f, hZ.mem_nonZeroDivisors hX hZf⟩) =
        Multiplicative.ofAdd (-1) := WithZero.coe_inj.mp (hv.trans he)
    simp [ho]
  · simp only [mt hmem.mp hfp, ↓reduceIte]
    have ho : orderHom p.1 (CartierGerm.mk ⟨f, hZ.mem_nonZeroDivisors hX hZf⟩) = 1 :=
      WithZero.coe_inj.mp (hv.trans ((primeValuation_eq_one_iff p.1 f).mpr hfp))
    simp [ho]

/-- **A prime divisor of a complex manifold is Cartier.** The Weil divisor of the Cartier divisor of `Z` is `Z`. -/
theorem IsPrimeDivisor.isCartier : (WeilDivisor.ofPrime hZ.primeDivisor).IsCartier :=
  ⟨hZ.cartierDivisor hX, fun y hy p => hZ.localWeil_cartierDivisor hX y hy p⟩

omit hZ in
/-- **A prime divisor of a complex manifold is Cartier.** This is `IsPrimeDivisor.isCartier` for an element of `X.PrimeDivisor`. -/
theorem PrimeDivisor.isCartier (Z : X.PrimeDivisor) : (WeilDivisor.ofPrime Z).IsCartier :=
  Z.2.isCartier hX

end ReducedComplexSpace

end MinimalModel
