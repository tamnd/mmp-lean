/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Surface.HodgeIndexTheorem
import MinimalModel.Surface.PicardOne

/-!
# The classes of divisors and curves on a surface

This file is step R1 of the plan `docs/reductions/S11-surface-cone.md` for the cone theorem on surfaces (S11 `MinimalModel.SurfaceConeTheorem`).

On a smooth projective surface the intersection number is a symmetric bilinear form on the `ℝ`-divisors, each prime divisor is a curve, and each divisor is Cartier. The structure `MinimalModel.Surface.NumericalSurface` records these facts, and `MinimalModel.Surface.NumericalSurface.of_hyp` proves them from the named hypotheses H1 and H3.

* The class `MinimalModel.Surface.divClass I E` of an `ℝ`-divisor `E` is the function `D ↦ D · E` on the `ℝ`-Cartier divisors. It is linear in `E`, the class of a prime divisor is the class of its curve, and on a surface the classes of the `ℝ`-divisors are exactly the elements of `N₁(X)` (`MinimalModel.Surface.divClass_mem_N₁`, `MinimalModel.Surface.exists_divClass_eq`).
* Finitely many curves `C₁, …, Cₙ` determine the numerical class of an `ℝ`-Cartier divisor: a divisor that meets each `Cⱼ` with `0` meets each curve with `0` (`MinimalModel.Surface.exists_fin_curves`). So the class of a curve `C` is determined by the integers `Cⱼ · C`, and the classes of the curves form a countable set (`MinimalModel.Surface.NumericalSurface.countable_range_curveClass`).
-/

universe u

open AlgebraicGeometry Order

namespace MinimalModel

namespace Surface

variable {k : Type u} [Field k]

/-! ## The class of an `ℝ`-divisor -/

section divClass

variable {X : NormalVariety k} (I : IntersectionData X)

/-- The class of an `ℝ`-divisor `E` in the space of curve classes: the function `D ↦ D · E` on the `ℝ`-Cartier divisors. -/
noncomputable def divClass : Divisor ℝ X →ₗ[ℝ] CurveSpace X where
  toFun E D := inter I D.1 E
  map_add' E E' := funext fun D => inter_add_right I D.1 E E'
  map_smul' r E := funext fun D => by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    exact inter_smul_right I D.1 r E

@[simp]
theorem divClass_apply (E : Divisor ℝ X) (D : RCartier X) : divClass I E D = inter I D.1 E :=
  rfl

/-- The class of a prime divisor whose point is a curve is the class of the curve. -/
theorem divClass_single_one {P : PrimeDivisor X} (h : height P.1 = 1) :
    divClass I (Finsupp.single P 1) = I.curveClass ⟨P.1, h⟩ :=
  funext fun D => inter_single_one_right I D.1 h

/-- On a surface the class of a curve is the class of its prime divisor. -/
theorem divClass_single_symm (hd : X.dim = 2) (C : Curve X) :
    divClass I (Finsupp.single ((X.primeDivisorEquivCurve hd).symm C) 1) = I.curveClass C :=
  divClass_single_one I (P := (X.primeDivisorEquivCurve hd).symm C) C.2

/-- On a surface the class of each `ℝ`-divisor lies in `N₁`. -/
theorem divClass_mem_N₁ (hd : X.dim = 2) (E : Divisor ℝ X) : divClass I E ∈ I.N₁ := by
  induction E using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact I.N₁.zero_mem
  | add E E' hE hE' => rw [map_add]; exact I.N₁.add_mem hE hE'
  | single P a =>
    rw [← Finsupp.smul_single_one, map_smul,
      divClass_single_one I ((NormalVariety.coheight_eq_one_iff_height_eq_one hd).mp P.2)]
    exact I.N₁.smul_mem a (Submodule.subset_span ⟨_, rfl⟩)

/-- On a surface each class of `N₁` is the class of an `ℝ`-divisor. -/
theorem exists_divClass_eq (hd : X.dim = 2) {z : CurveSpace X} (hz : z ∈ I.N₁) :
    ∃ E, divClass I E = z := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C, rfl⟩ := hx
    exact ⟨_, divClass_single_symm I hd C⟩
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨E, rfl⟩ := hx
    obtain ⟨E', rfl⟩ := hy
    exact ⟨E + E', map_add _ _ _⟩
  | smul a x _ hx =>
    obtain ⟨E, rfl⟩ := hx
    exact ⟨a • E, map_smul _ _ _⟩

/-- An `ℝ`-divisor that meets each curve with `0` meets each `ℝ`-divisor with `0`. -/
theorem inter_eq_zero_of_forall_dot {W : Divisor ℝ X} (hW : ∀ C, I.dot W C = 0)
    (D : Divisor ℝ X) : inter I W D = 0 := by
  unfold inter Finsupp.sum
  refine Finset.sum_eq_zero fun P _ => ?_
  dsimp only
  split_ifs with h
  · exact mul_eq_zero_of_right _ (hW _)
  · rw [mul_zero]

/-- Finitely many curves determine the numerical class of an `ℝ`-Cartier divisor: there are curves `C₁, …, Cₙ` such that a divisor that meets each `Cⱼ` with `0` meets each curve with `0`. The classes of the curves span `N₁`, which has finite dimension, so finitely many of them span it. -/
theorem exists_fin_curves : ∃ (n : ℕ) (c : Fin n → Curve X),
    ∀ W : RCartier X, (∀ j, I.dot W.1 (c j) = 0) → ∀ C, I.dot W.1 C = 0 := by
  have : Module.Finite ℝ (Submodule.span ℝ (Set.range I.curveClass)) := I.finiteDim
  obtain ⟨f, hf, hspan, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range I.curveClass)
  choose c hc using hf
  refine ⟨_, c, fun W hW C => ?_⟩
  have hle : Submodule.span ℝ (Set.range f) ≤ LinearMap.ker (LinearMap.proj W) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply, ← hc j]
    exact hW j
  have hC : I.curveClass C ∈ Submodule.span ℝ (Set.range f) := by
    rw [hspan]
    exact Submodule.subset_span ⟨C, rfl⟩
  exact LinearMap.mem_ker.mp (hle hC)

end divClass

/-! ## The numerical facts of a smooth projective surface -/

/-- The facts about the intersection numbers of a smooth projective surface that the proof of the cone theorem uses: `X` has dimension 2, so each prime divisor is a curve; each divisor is Cartier; and the intersection number of two `ℝ`-divisors is symmetric. -/
structure NumericalSurface (A : PairModel k) : Prop where
  dim_eq : A.X.dim = 2
  cartier : ∀ D : Divisor ℤ A.X, IsCartier D
  symm : ∀ D E : Divisor ℝ A.X, inter A.I D E = inter A.I E D

/-- A smooth projective surface satisfies `MinimalModel.Surface.NumericalSurface`, from the named hypotheses H1 and H3. -/
theorem NumericalSurface.of_hyp [IsAlgClosed k] (h1 : RegularSurfacePoints k)
    (h3 : SurfaceIntersectionForm k) {A : PairModel k} (hA : A.IsSmoothSurface) :
    NumericalSurface A where
  dim_eq := hA.2.1
  cartier := (h1 A.X hA.2.1).1 hA.1
  symm := inter_comm_of_single A.I (fun _ => (h1 A.X hA.2.1).1 hA.1 _) (h3 A hA).1

namespace NumericalSurface

variable {A : PairModel k} (S : NumericalSurface A)
include S

/-- Each `ℝ`-divisor is `ℝ`-Cartier. -/
theorem rCartier (D : Divisor ℝ A.X) : IsRCartier D :=
  isRCartier_of_forall_isCartier_single (fun _ => S.cartier _) D

/-- Each prime divisor is a curve. -/
theorem height_eq (P : PrimeDivisor A.X) : height P.1 = 1 :=
  (NormalVariety.coheight_eq_one_iff_height_eq_one S.dim_eq).mp P.2

omit S in
/-- An `ℝ`-divisor as an `ℝ`-Cartier divisor. -/
def rc (S : NumericalSurface A) (D : Divisor ℝ A.X) : RCartier A.X := ⟨D, S.rCartier D⟩

@[simp]
theorem rc_coe (D : Divisor ℝ A.X) : (S.rc D).1 = D :=
  rfl

/-- The curve of a prime divisor. -/
noncomputable def curve (P : PrimeDivisor A.X) : Curve A.X :=
  A.X.primeDivisorEquivCurve S.dim_eq P

/-- The prime divisor of a curve. -/
noncomputable def prime (C : Curve A.X) : PrimeDivisor A.X :=
  (A.X.primeDivisorEquivCurve S.dim_eq).symm C

/-- The `ℝ`-divisor of a curve. -/
noncomputable def toDiv (C : Curve A.X) : Divisor ℝ A.X := Finsupp.single (S.prime C) 1

/-- The intersection number of `D` with the divisor of a curve `C` is `D · C`. -/
theorem inter_toDiv (D : Divisor ℝ A.X) (C : Curve A.X) : inter A.I D (S.toDiv C) = A.I.dot D C :=
  inter_single_one_right A.I D (P := S.prime C) C.2

/-- The class of the divisor of a curve is the class of the curve. -/
theorem divClass_toDiv (C : Curve A.X) : divClass A.I (S.toDiv C) = A.I.curveClass C :=
  divClass_single_symm A.I S.dim_eq C

/-- The value of the class of `E` on `D` is the value of the class of `D` on `E`. -/
theorem divClass_rc (D E : Divisor ℝ A.X) : divClass A.I E (S.rc D) = divClass A.I D (S.rc E) :=
  S.symm D E

/-- The value of the class of a curve `C` on `D` is `D · C`. -/
theorem curveClass_rc (C : Curve A.X) (D : Divisor ℝ A.X) : A.I.curveClass C (S.rc D) = A.I.dot D C :=
  rfl

/-- The intersection number `D · E` is `E · D`, written with a curve: `C · D` is `D · C`. -/
theorem inter_toDiv_left (C : Curve A.X) (D : Divisor ℝ A.X) :
    inter A.I (S.toDiv C) D = A.I.dot D C := by
  rw [S.symm, S.inter_toDiv]

/-- The intersection number is linear in the first divisor. -/
theorem inter_add_left' (D D' E : Divisor ℝ A.X) :
    inter A.I (D + D') E = inter A.I D E + inter A.I D' E :=
  inter_add_left A.I (S.rCartier D) (S.rCartier D') E

/-- The intersection number is linear in the first divisor. -/
theorem inter_smul_left' (r : ℝ) (D E : Divisor ℝ A.X) :
    inter A.I (r • D) E = r * inter A.I D E :=
  inter_smul_left A.I r (S.rCartier D) E

/-- The intersection number is linear in the first divisor. -/
theorem inter_sub_left' (D D' E : Divisor ℝ A.X) :
    inter A.I (D - D') E = inter A.I D E - inter A.I D' E :=
  inter_sub_left A.I (S.rCartier D) (S.rCartier D') E

/-- `D · C` is linear in `D`. -/
theorem dot_add (D D' : Divisor ℝ A.X) (C : Curve A.X) :
    A.I.dot (D + D') C = A.I.dot D C + A.I.dot D' C :=
  A.I.dot_add D D' (S.rCartier D) (S.rCartier D') C

/-- `D · C` is linear in `D`. -/
theorem dot_smul (r : ℝ) (D : Divisor ℝ A.X) (C : Curve A.X) :
    A.I.dot (r • D) C = r * A.I.dot D C :=
  A.I.dot_smul r D (S.rCartier D) C

/-- `D · C` is linear in `D`. -/
theorem dot_sub (D D' : Divisor ℝ A.X) (C : Curve A.X) :
    A.I.dot (D - D') C = A.I.dot D C - A.I.dot D' C := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ D', S.dot_add, S.dot_smul]
  ring

/-- Two `ℝ`-divisors with the same class meet each `ℝ`-divisor in the same number: the class of `E` determines `E · D`. -/
theorem inter_eq_of_divClass_eq {E E' : Divisor ℝ A.X} (h : divClass A.I E = divClass A.I E')
    (D : Divisor ℝ A.X) : inter A.I E D = inter A.I E' D := by
  rw [S.symm E, S.symm E']
  exact congrFun h (S.rc D)

/-- The class of `E` is zero exactly when `E` meets each curve with `0`. -/
theorem divClass_eq_zero_iff (E : Divisor ℝ A.X) :
    divClass A.I E = 0 ↔ ∀ C, A.I.dot E C = 0 := by
  constructor
  · intro h C
    rw [← S.inter_toDiv, S.inter_eq_of_divClass_eq (E' := 0) (by rw [h, map_zero]),
      inter_zero_left]
  · intro h
    funext D
    rw [divClass_apply, Pi.zero_apply, S.symm]
    exact inter_eq_zero_of_forall_dot A.I h D.1

/-- Each value of a class of `N₁` is an intersection number: `z (D) = E · D` for an `ℝ`-divisor `E` with class `z`. -/
theorem exists_apply_eq_inter {z : CurveSpace A.X} (hz : z ∈ A.I.N₁) :
    ∃ E, divClass A.I E = z ∧ ∀ D, z (S.rc D) = inter A.I E D := by
  obtain ⟨E, rfl⟩ := exists_divClass_eq A.I S.dim_eq hz
  exact ⟨E, rfl, fun D => S.symm D E⟩

/-- Each class of `N₁` is a function of the divisor class: two `ℝ`-divisors with the same class have the same value on each class of `N₁`. -/
theorem apply_eq_of_divClass_eq {z : CurveSpace A.X} (hz : z ∈ A.I.N₁) {D D' : Divisor ℝ A.X}
    (h : divClass A.I D = divClass A.I D') : z (S.rc D) = z (S.rc D') := by
  obtain ⟨E, -, hE⟩ := S.exists_apply_eq_inter hz
  rw [hE, hE]
  have h' := congrFun h (S.rc E)
  rwa [divClass_apply, divClass_apply] at h'

/-! ## The lattice of curve classes -/

/-- Let `C₁, …, Cₙ` be curves as in `MinimalModel.Surface.exists_fin_curves`. If two curves `C` and `C'` meet each `Cⱼ` in the same number, then they have the same class. -/
theorem curveClass_eq_of_forall_dot_eq {n : ℕ} {c : Fin n → Curve A.X}
    (hc : ∀ W : RCartier A.X, (∀ j, A.I.dot W.1 (c j) = 0) → ∀ C, A.I.dot W.1 C = 0)
    {C C' : Curve A.X} (h : ∀ j, A.I.dot (S.toDiv (c j)) C = A.I.dot (S.toDiv (c j)) C') :
    A.I.curveClass C = A.I.curveClass C' := by
  have hW : ∀ C'', A.I.dot (S.toDiv C - S.toDiv C') C'' = 0 := by
    refine hc (S.rc _) fun j => ?_
    rw [rc_coe, S.dot_sub, ← S.inter_toDiv, ← S.inter_toDiv, S.symm (S.toDiv C),
      S.symm (S.toDiv C'), S.inter_toDiv, S.inter_toDiv, h j, sub_self]
  rw [← S.divClass_toDiv, ← S.divClass_toDiv, ← sub_eq_zero, ← map_sub, S.divClass_eq_zero_iff]
  exact hW

/-- On a smooth projective surface the classes of the curves form a countable set. A class is determined by its values on finitely many curves `C₁, …, Cₙ`, and these values are integers, since each divisor is Cartier. -/
theorem countable_range_curveClass : (Set.range A.I.curveClass).Countable := by
  obtain ⟨n, c, hc⟩ := exists_fin_curves A.I
  have hint : ∀ j (C : Curve A.X), ∃ d : ℤ, A.I.dot (S.toDiv (c j)) C = d := fun j C => by
    obtain ⟨d, -, hd⟩ := A.I.dot_cartier (Finsupp.single (S.prime (c j)) 1)
      (S.cartier _) C
    refine ⟨d, ?_⟩
    rw [← hd, Divisor.toReal_single, Int.cast_one]
    rfl
  choose g hg using hint
  classical
  let F : (Fin n → ℤ) → CurveSpace A.X := fun v =>
    if h : ∃ C, (fun j => g j C) = v then A.I.curveClass h.choose else 0
  refine (Set.countable_range F).mono ?_
  rintro _ ⟨C, rfl⟩
  have h : ∃ C', (fun j => g j C') = fun j => g j C := ⟨C, rfl⟩
  refine ⟨fun j => g j C, ?_⟩
  simp only [F, h, ↓reduceDIte]
  refine S.curveClass_eq_of_forall_dot_eq hc fun j => ?_
  rw [hg, hg]
  exact congrArg (fun v : Fin n → ℤ => (v j : ℝ)) h.choose_spec

end NumericalSurface

end Surface

end MinimalModel
