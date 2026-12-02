/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.Program

/-!
# The existence of toric flips and the termination of the toric program

The pinned statements of two top theorems of milestone S4 (route R3, spec 04.4, steps 5 and 6): the existence of toric flips (blueprint node MMF21K27F6) and the termination of the toric program (blueprint node MMQE0PF3MJ). Row Q4 of spec 14 compares the proved theorems `MinimalModel.Toric.toricFlipExists` and `MinimalModel.Toric.toricTermination` with these statements.

The file uses the fans of `MinimalModel/Toric/Fan.lean`, the divisors and rays of `MinimalModel/Toric/Divisor.lean`, the walls and the degree of a divisor on a wall curve of `MinimalModel/Toric/Cone.lean`, the toric step `IsToricStep` of `MinimalModel/Toric/Program.lean`, and the faces of cones of Mathlib. It does not import the proofs of the two theorems, nor the proof of the toric cone theorem. The statements are in their own file so that the pinned statements of `Toric.lean` and `ToricMMP.lean` do not change.
-/

namespace MinimalModel.Toric

/-- The existence of toric flips (Reid 1983, Theorem 3.4; Matsuki, Introduction to the Mori program, Proposition 14-2-5; Cox, Little and Schenck, Theorems 15.3.13 and 15.4.3). Let `F` be a complete simplicial fan, `W` a wall `σ ∩ σ'` of two maximal cones with curve `C`, and `R` an extremal ray of the cone of curves of `F` that contains the class of `C`. Let `D` be a torus-invariant divisor with real coefficients and `D · C < 0`. Let the contraction of `R` be small: `D_k · C < 0` and `D_k' · C < 0` for two different rays `k` and `k'`. Then there is a toric step from `(F, D)` to a model whose fan has the same rays as `F`, over a base `G` that contracts exactly the curves of `R`: the flip of `R`.

The class of a wall curve `C` is the function `ρ ↦ D_ρ · C` on the rays, where `D_ρ` is the prime divisor `Finsupp.single ρ 1` of the ray and `D · C` is `Fan.WallData.degree`. The cone of curves is the conic hull of the classes of the wall curves. An extremal ray `R` is a face of it in the sense of Mathlib (`PointedCone.IsFaceOf`) that is the hull of one nonzero vector. These are the definitions `Fan.WallData.curveClass`, `Fan.curveCone` and `Fan.IsExtremalRay` of `MinimalModel/Toric/FlipRay.lean`, written out here, because `FlipRay.lean` imports the proof of the toric cone theorem, which row Q4 checks against `MinimalModel/Statements/Toric.lean`.

The first part of the conclusion is the step `IsToricStep ⟨F, D⟩ B` of `MinimalModel/Toric/Program.lean`, written out so that its base `G` has a name: `G` is projective, `F` refines `G` with relative Picard number one and `-D` is ample over `G`, the new fan is simplicial, refines `G` and has the rays of `G`, the new divisor is ample over `G`, and it has the coefficients of `D` at the common rays. With the same rays as `F`, the new divisor is the strict transform of `D`. The last part ties the step to `R`: a cone of `G` contains the two maximal cones of a wall of `F` exactly when the class of the curve of the wall is in `R`. So `G` contracts the curve `C`, and the curves that it contracts are the curves of `R`. Without this part the step could be the flip of another extremal ray. The proof takes for `G` the contraction fan of `R` and for the new fan the flipped fan of Reid (`Fan.IsExtremalRay.flipExists` and `Fan.IsExtremalRay.exists_le_contractionFan_iff` in `MinimalModel/Toric/FlipExists.lean`). -/
def ToricFlipExists : Prop :=
  ∀ (n : ℕ) (F : Fan n), F.IsComplete → F.IsSimplicialFan →
    ∀ σ σ' : PointedCone ℝ (NR n), F.IsWallPair σ σ' → ∀ W : F.WallData σ σ',
      ∀ R : PointedCone ℝ (F.Ray → ℝ),
        R.IsFaceOf (PointedCone.hull ℝ {c | ∃ τ τ' : PointedCone ℝ (NR n), F.IsWallPair τ τ' ∧
          ∃ V : F.WallData τ τ', (fun ρ => V.degree (Finsupp.single ρ 1)) = c}) →
        (∃ c : F.Ray → ℝ, c ≠ 0 ∧ R = PointedCone.hull ℝ {c}) →
        (fun ρ => W.degree (Finsupp.single ρ 1)) ∈ R →
        ∀ k k' : F.Ray, k ≠ k' → W.degree (Finsupp.single k 1) < 0 →
          W.degree (Finsupp.single k' 1) < 0 →
          ∀ D : F.TDivisor ℝ, W.degree D < 0 →
            ∃ (G : Fan n) (B : ToricModel n),
              (G.IsProjectiveFan ∧ F.Refines G.cones ∧ F.HasRelPicardOne G.cones ∧
                F.IsAmpleOver G.cones (-D) ∧ B.F.IsSimplicialFan ∧ B.F.Refines G.cones ∧
                B.F.rays = G.rays ∧ B.F.IsAmpleOver G.cones B.D ∧
                ∀ (ρ' : B.F.Ray) (ρ : F.Ray), ρ'.1 = ρ.1 → B.D ρ' = D ρ) ∧
              B.F.rays = F.rays ∧
              ∀ τ τ' : PointedCone ℝ (NR n), F.IsWallPair τ τ' → ∀ V : F.WallData τ τ',
                ((∃ K ∈ G.cones, τ ≤ K ∧ τ' ≤ K) ↔
                  (fun ρ => V.degree (Finsupp.single ρ 1)) ∈ R)

/-- The termination of the toric program (Fujino and Sato, Introduction to the toric Mori theory, Michigan Math. J. 52 (2004); Matsuki, Introduction to the Mori program, 14-2-7; Cox, Little and Schenck, Section 15.4). Let `F` be a complete fan and `D` a torus-invariant divisor with real coefficients. Then no infinite sequence of toric steps `IsToricStep` starts at `(F, D)`.

The step is the predicate `IsToricStep` of `MinimalModel/Toric/Program.lean`, so the statement covers each sequence of steps, not only the flips of `ToricFlipExists` and the divisorial contractions. It asks neither the simpliciality of `F` nor the rationality of `D`. The first part of `MinimalModel.ToricMMP` (S39) follows from it, since a projective fan is complete. -/
def ToricTermination : Prop :=
  ∀ (n : ℕ) (F : Fan n), F.IsComplete → ∀ D : F.TDivisor ℝ,
    ¬ ∃ model : ℕ → ToricModel n, model 0 = ⟨F, D⟩ ∧
      ∀ i, IsToricStep (model i) (model (i + 1))

end MinimalModel.Toric
