/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Localization.FractionRing
import MinimalModel.Kahler.ComplexSpacePoints

/-!
# Divisors on reduced complex spaces

This file is the first part of layer 2 (divisors) of the vocabulary of route R9 (the Kähler setting). It gives the Cartier divisors on the reduced complex spaces of `MinimalModel/Kahler/ComplexSpace.lean`, and the prime divisors through a point, read in the local ring. It does not state S59 `KahlerThreefoldMMP` (Höring-Peternell).

A Cartier divisor on a complex space `X` is a global section of the sheaf `𝓜*/𝓞*`, where `𝓜*` is the sheaf of units of the meromorphic functions and `𝓞*` is the sheaf of units of the holomorphic functions (Grauert-Remmert, Coherent analytic sheaves, Chapter 6; Hartshorne, Algebraic geometry, II.6 for schemes). The stalk of the sheaf of meromorphic functions at `x` is the total ring of fractions of the local ring `𝓞_x`, and a meromorphic function is locally a quotient `g / h` of holomorphic functions whose germs are not zero divisors. So a section of `𝓜*/𝓞*` is a family of elements `D x` of the groups `Q(𝓞_x)* / 𝓞_x*` that is locally the family of the classes of `g / h`. This file uses this form. It is the description of the sections of a sheafification by germs, and it needs no sheafification and no sheaf of meromorphic functions.

* `ReducedComplexSpace.MeromorphicGerm X x`: the total ring of fractions of the local ring `𝓞_x` (`FractionRing`). When `x` is a normal point, the local ring is a domain, and this is its field of fractions.
* `ReducedComplexSpace.CartierGerm X x`: the group `Q(𝓞_x)* / 𝓞_x*`, the stalk of `𝓜*/𝓞*` at `x`. `CartierGerm.mk a`: the class of a germ `a` that is not a zero divisor. It is `1` exactly when `a` is a unit (`CartierGerm.mk_eq_one_iff`).
* `ReducedComplexSpace.cartierDivisors X`: the subgroup of the families of classes that are locally given by quotients `g / h` of holomorphic functions. `ReducedComplexSpace.CartierDivisor X`: the additive group of the Cartier divisors. `CartierDivisor.germ D x`: the germ of `D` at `x`.
* `CartierDivisor.support D`: the points where the germ of `D` is not `1`. `CartierDivisor.IsEffective D`: at each point, the germ of `D` is the class of a holomorphic germ, so `D` is a section of the subsheaf `(𝓜* ∩ 𝓞)/𝓞*`.
* `ReducedComplexSpace.divisorOf g hg`: the divisor of a global holomorphic function `g` whose germs are not zero divisors. It is effective, and its support is the zero set of `g` (`ReducedComplexSpace.mem_support_divisorOf_iff`).
* `ReducedComplexSpace.IsPrimeDivisorGerm X x p`: the prime ideal `p` of the local ring `𝓞_x` has height one.

The prime divisors of a normal complex space are its irreducible analytic subsets of codimension one, and the Weil divisors are their locally finite sums with integer coefficients. This file does not define them. They are in `MinimalModel/Kahler/ComplexWeilDivisor.lean`. A prime divisor through `x` gives finitely many prime ideals of height one of `𝓞_x`, one for each irreducible component of its germ at `x`, and each prime ideal of height one comes from the germ of a prime divisor. This file uses these prime ideals (`IsPrimeDivisorGerm`). So it sees the prime divisors only near one point, and it does not glue the germs at different points to a global prime divisor. The order of a Cartier divisor along a prime ideal of height one needs the localization of `𝓞_x` at the prime ideal to be a discrete valuation ring. This holds at a normal point, because `𝓞_x` is noetherian (the Rückert basis theorem, `ReducedComplexSpace.isNoetherianRing_stalk` in `MinimalModel/Kahler/ComplexSpaceNoetherian.lean`). `MinimalModel/Kahler/ComplexWeilDivisor.lean` defines the order when the localization is a discrete valuation ring, but the map from Cartier divisors to Weil divisors is not defined.

The checks F2 and F3 are in `MinimalModel/Fidelity/ComplexDivisors.lean`: on the complex line, a point is a prime divisor, the divisor of `z - p` is effective with support `{p}`, its local equation at `p` generates the prime ideal of the point, and its negative is not effective.
-/

open TopologicalSpace CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace MinimalModel

namespace ReducedComplexSpace

variable (X : ReducedComplexSpace)

/-- The germs of meromorphic functions at `x`: the total ring of fractions of the local ring of `X` at `x`. -/
abbrev MeromorphicGerm (x : X.toLocallyRingedSpace) : Type :=
  FractionRing (X.toLocallyRingedSpace.presheaf.stalk x)

/-- The stalk at `x` of the sheaf `𝓜*/𝓞*`: the units of the meromorphic germs modulo the units of the holomorphic germs. -/
abbrev CartierGerm (x : X.toLocallyRingedSpace) : Type :=
  (X.MeromorphicGerm x)ˣ ⧸
    (Units.map (algebraMap (X.toLocallyRingedSpace.presheaf.stalk x)
      (X.MeromorphicGerm x) : X.toLocallyRingedSpace.presheaf.stalk x →* X.MeromorphicGerm x)).range

variable {X}

namespace CartierGerm

/-- The class in `𝓜*_x/𝓞*_x` of a holomorphic germ that is not a zero divisor. -/
def mk {x : X.toLocallyRingedSpace} :
    nonZeroDivisors (X.toLocallyRingedSpace.presheaf.stalk x) →* X.CartierGerm x :=
  (QuotientGroup.mk' _).comp (IsUnit.liftRight
    ((algebraMap (X.toLocallyRingedSpace.presheaf.stalk x) (X.MeromorphicGerm x)).toMonoidHom.comp
      (nonZeroDivisors _).subtype) fun a => IsLocalization.map_units (X.MeromorphicGerm x) a)

/-- The class of a germ is `1` exactly when the germ is a unit. -/
theorem mk_eq_one_iff {x : X.toLocallyRingedSpace}
    (a : nonZeroDivisors (X.toLocallyRingedSpace.presheaf.stalk x)) :
    mk a = 1 ↔ IsUnit (a : X.toLocallyRingedSpace.presheaf.stalk x) := by
  simp only [mk, MonoidHom.coe_comp, Function.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, MonoidHom.mem_range]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, IsFractionRing.injective _ (X.MeromorphicGerm x) (congrArg Units.val hu)⟩
  · rintro ⟨u, hu⟩
    refine ⟨u, Units.ext ?_⟩
    exact congrArg (algebraMap _ (X.MeromorphicGerm x)) hu

/-- The class of a product of germs is the product of the classes. -/
theorem mk_mul_of_eq {x : X.toLocallyRingedSpace} {a b c : X.toLocallyRingedSpace.presheaf.stalk x}
    (ha : a ∈ nonZeroDivisors _) (hb : b ∈ nonZeroDivisors _) (hc : c ∈ nonZeroDivisors _)
    (h : a = b * c) : mk ⟨a, ha⟩ = mk ⟨b, hb⟩ * mk ⟨c, hc⟩ := by
  subst h
  rw [← map_mul]
  rfl

end CartierGerm

variable (X)

/-- The Cartier divisors on `X`, as a subgroup of the families of elements of the stalks of `𝓜*/𝓞*`: near each point, the family is the family of the classes of `g / h`, where `g` and `h` are holomorphic functions whose germs are not zero divisors. -/
def cartierDivisors : Subgroup (∀ x, X.CartierGerm x) where
  carrier := {D | ∀ x, ∃ (U : Opens X.toLocallyRingedSpace) (_ : x ∈ U)
    (g h : X.toLocallyRingedSpace.presheaf.obj (op U))
    (hg : ∀ y (hy : y ∈ U), X.toLocallyRingedSpace.presheaf.germ U y hy g ∈ nonZeroDivisors _)
    (hh : ∀ y (hy : y ∈ U), X.toLocallyRingedSpace.presheaf.germ U y hy h ∈ nonZeroDivisors _),
    ∀ y (hy : y ∈ U), D y = CartierGerm.mk ⟨_, hg y hy⟩ / CartierGerm.mk ⟨_, hh y hy⟩}
  one_mem' x := ⟨⊤, trivial, 1, 1, fun y hy => by simp,
    fun y hy => by simp, fun y hy => by simp⟩
  mul_mem' := by
    intro D E hD hE x
    obtain ⟨U, hxU, g, h, hg, hh, hD⟩ := hD x
    obtain ⟨V, hxV, g', h', hg', hh', hE⟩ := hE x
    let F := X.toLocallyRingedSpace.presheaf
    have hres : ∀ {U : Opens X.toLocallyRingedSpace} (f : F.obj (op U)) (y) (hy : y ∈ U ⊓ V)
        (hUV : U ⊓ V ≤ U), F.germ (U ⊓ V) y hy (F.map (homOfLE hUV).op f) = F.germ U y (hUV hy) f :=
      fun f y hy hUV => F.germ_res_apply (homOfLE hUV) y hy f
    have hres' : ∀ (f : F.obj (op V)) (y) (hy : y ∈ U ⊓ V),
        F.germ (U ⊓ V) y hy (F.map (homOfLE inf_le_right).op f) = F.germ V y hy.2 f :=
      fun f y hy => F.germ_res_apply (homOfLE inf_le_right) y hy f
    have H : ∀ (a : F.obj (op U)) (b : F.obj (op V)) (y) (hy : y ∈ U ⊓ V),
        F.germ (U ⊓ V) y hy (F.map (homOfLE inf_le_left).op a * F.map (homOfLE inf_le_right).op b) =
          F.germ U y hy.1 a * F.germ V y hy.2 b := fun a b y hy => by
      rw [map_mul, hres _ _ _ inf_le_left, hres']
    refine ⟨U ⊓ V, ⟨hxU, hxV⟩,
      F.map (homOfLE inf_le_left).op g * F.map (homOfLE inf_le_right).op g',
      F.map (homOfLE inf_le_left).op h * F.map (homOfLE inf_le_right).op h',
      fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
    · rw [H]
      exact mul_mem (hg y hy.1) (hg' y hy.2)
    · rw [H]
      exact mul_mem (hh y hy.1) (hh' y hy.2)
    · rw [CartierGerm.mk_mul_of_eq _ (hg y hy.1) (hg' y hy.2) (H g g' y hy),
        CartierGerm.mk_mul_of_eq _ (hh y hy.1) (hh' y hy.2) (H h h' y hy),
        Pi.mul_apply, hD y hy.1, hE y hy.2]
      exact div_mul_div_comm (α := X.CartierGerm y) _ _ _ _
  inv_mem' := by
    intro D hD x
    obtain ⟨U, hxU, g, h, hg, hh, hD⟩ := hD x
    exact ⟨U, hxU, h, g, hh, hg, fun y hy => by
      rw [Pi.inv_apply, hD y hy]
      exact inv_div (α := X.CartierGerm y) _ _⟩

/-- The Cartier divisors on `X`: the global sections of the sheaf `𝓜*/𝓞*`. The group law is written additively, so the sum of two divisors is given by the product of the local equations. -/
abbrev CartierDivisor : Type :=
  Additive X.cartierDivisors

variable {X}

namespace CartierDivisor

/-- The germ at `x` of a Cartier divisor: its element of the stalk of `𝓜*/𝓞*` at `x`. -/
def germ (D : X.CartierDivisor) (x : X.toLocallyRingedSpace) : X.CartierGerm x :=
  (Additive.toMul D).1 x

@[simp]
theorem germ_zero (x : X.toLocallyRingedSpace) : (0 : X.CartierDivisor).germ x = 1 :=
  rfl

@[simp]
theorem germ_add (D E : X.CartierDivisor) (x : X.toLocallyRingedSpace) :
    (D + E).germ x = D.germ x * E.germ x :=
  rfl

@[simp]
theorem germ_neg (D : X.CartierDivisor) (x : X.toLocallyRingedSpace) :
    (-D).germ x = (D.germ x)⁻¹ :=
  rfl

/-- A Cartier divisor is determined by its germs. -/
@[ext]
theorem ext {D E : X.CartierDivisor} (h : ∀ x, D.germ x = E.germ x) : D = E :=
  Additive.toMul.injective (Subtype.ext (funext h))

/-- Near each point, a Cartier divisor is given by a quotient `g / h` of holomorphic functions whose germs are not zero divisors. -/
theorem exists_local (D : X.CartierDivisor) (x : X.toLocallyRingedSpace) :
    ∃ (U : Opens X.toLocallyRingedSpace) (_ : x ∈ U)
      (g h : X.toLocallyRingedSpace.presheaf.obj (op U))
      (hg : ∀ y (hy : y ∈ U), X.toLocallyRingedSpace.presheaf.germ U y hy g ∈ nonZeroDivisors _)
      (hh : ∀ y (hy : y ∈ U), X.toLocallyRingedSpace.presheaf.germ U y hy h ∈ nonZeroDivisors _),
      ∀ y (hy : y ∈ U), D.germ y = CartierGerm.mk ⟨_, hg y hy⟩ / CartierGerm.mk ⟨_, hh y hy⟩ :=
  (Additive.toMul D).2 x

/-- The support of a Cartier divisor: the points where its germ is not `1`. -/
def support (D : X.CartierDivisor) : Set X.toLocallyRingedSpace :=
  {x | D.germ x ≠ 1}

/-- A Cartier divisor is effective when its germ at each point is the class of a holomorphic germ. Then it is a section of the subsheaf `(𝓜* ∩ 𝓞)/𝓞*` of `𝓜*/𝓞*`. -/
def IsEffective (D : X.CartierDivisor) : Prop :=
  ∀ x, ∃ a : nonZeroDivisors (X.toLocallyRingedSpace.presheaf.stalk x), D.germ x = CartierGerm.mk a

/-- The zero divisor is effective. -/
theorem isEffective_zero : (0 : X.CartierDivisor).IsEffective :=
  fun _ => ⟨1, by simp⟩

/-- The sum of two effective divisors is effective. -/
theorem IsEffective.add {D E : X.CartierDivisor} (hD : D.IsEffective) (hE : E.IsEffective) :
    (D + E).IsEffective := fun x => by
  obtain ⟨a, ha⟩ := hD x
  obtain ⟨b, hb⟩ := hE x
  exact ⟨a * b, by rw [germ_add, ha, hb, map_mul]⟩

end CartierDivisor

variable (X) in
/-- The germs at the points of `X` of a global holomorphic function are not zero divisors. -/
def NonZeroDivisorGerms (g : X.toLocallyRingedSpace.presheaf.obj (op ⊤)) : Prop :=
  ∀ x, X.toLocallyRingedSpace.presheaf.germ ⊤ x trivial g ∈ nonZeroDivisors _

/-- The divisor of a global holomorphic function whose germs are not zero divisors: its germ at `x` is the class of the germ of the function. -/
def divisorOf (g : X.toLocallyRingedSpace.presheaf.obj (op ⊤)) (hg : X.NonZeroDivisorGerms g) :
    X.CartierDivisor :=
  Additive.ofMul ⟨fun x => CartierGerm.mk ⟨_, hg x⟩, fun _ =>
    ⟨⊤, trivial, g, 1, fun y _ => hg y, fun y _ => by simp, fun y _ => by
      refine (div_one (G := X.CartierGerm y) _).symm.trans ?_
      congr 1
      exact ((CartierGerm.mk_eq_one_iff _).mpr (by simp)).symm⟩⟩

theorem germ_divisorOf (g : X.toLocallyRingedSpace.presheaf.obj (op ⊤)) (hg : X.NonZeroDivisorGerms g)
    (x : X.toLocallyRingedSpace) : (divisorOf g hg).germ x = CartierGerm.mk ⟨_, hg x⟩ :=
  rfl

/-- The divisor of a holomorphic function is effective. -/
theorem isEffective_divisorOf (g : X.toLocallyRingedSpace.presheaf.obj (op ⊤))
    (hg : X.NonZeroDivisorGerms g) : (divisorOf g hg).IsEffective :=
  fun x => ⟨_, germ_divisorOf g hg x⟩

/-- A point is in the support of the divisor of `g` exactly when the germ of `g` at the point is not a unit, that is, when `g` vanishes at the point. -/
theorem mem_support_divisorOf_iff (g : X.toLocallyRingedSpace.presheaf.obj (op ⊤))
    (hg : X.NonZeroDivisorGerms g) (x : X.toLocallyRingedSpace) :
    x ∈ (divisorOf g hg).support ↔ ¬ IsUnit (X.toLocallyRingedSpace.presheaf.germ ⊤ x trivial g) := by
  rw [CartierDivisor.support, Set.mem_ofPred_eq, germ_divisorOf, Ne, CartierGerm.mk_eq_one_iff]

/-- The divisor of a product is the sum of the divisors. -/
theorem divisorOf_mul (g h : X.toLocallyRingedSpace.presheaf.obj (op ⊤))
    (hg : X.NonZeroDivisorGerms g) (hh : X.NonZeroDivisorGerms h) (hgh : X.NonZeroDivisorGerms (g * h)) :
    divisorOf (g * h) hgh = divisorOf g hg + divisorOf h hh := by
  ext x
  rw [CartierDivisor.germ_add, germ_divisorOf, germ_divisorOf, germ_divisorOf]
  exact CartierGerm.mk_mul_of_eq _ _ _ (map_mul _ g h)

variable (X) in
/-- A prime divisor of `X` through `x`, read in the local ring at `x`: a prime ideal of height one of the local ring. Each irreducible component of the germ at `x` of a prime divisor through `x` gives such an ideal. -/
def IsPrimeDivisorGerm (x : X.toLocallyRingedSpace) (p : Ideal (X.toLocallyRingedSpace.presheaf.stalk x)) :
    Prop :=
  p.IsPrime ∧ p.height = 1

end ReducedComplexSpace

end MinimalModel
