/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.Foundations
import MinimalModel.Statements.LowDim
import MinimalModel.Statements.Termination
import MinimalModel.Statements.Models
import MinimalModel.Statements.Abundance
import MinimalModel.Statements.OtherSettings
import MinimalModel.Kahler.Basic
import MinimalModel.Kahler.LocalModel
import MinimalModel.Kahler.ComplexSpace
import MinimalModel.Kahler.ComplexSpacePoints
import MinimalModel.Kahler.KahlerSpace
import MinimalModel.Kahler.KahlerSpaceCharts
import MinimalModel.Kahler.ComplexDivisor
import MinimalModel.Kahler.ComplexWeilDivisor
import MinimalModel.ForMathlib.ConvergentPowerSeries
import MinimalModel.ForMathlib.WeierstrassDivision
import MinimalModel.ForMathlib.ConvergentSubstitution
import MinimalModel.ForMathlib.RuckertBasis
import MinimalModel.ForMathlib.ConvergentAnalytic
import MinimalModel.ForMathlib.AnalyticStalkNoetherian
import MinimalModel.Kahler.ComplexSpaceNoetherian
import MinimalModel.Kahler.ComplexLocalWeil
import MinimalModel.ForMathlib.HeightOneDVR
import MinimalModel.ForMathlib.NoetherNormalization
import MinimalModel.ForMathlib.ConvergentUFD
import MinimalModel.ForMathlib.GermPrimitive
import MinimalModel.ForMathlib.GermCover
import MinimalModel.ForMathlib.GermSheets
import MinimalModel.ForMathlib.GermNullstellensatz
import MinimalModel.Kahler.ComplexSpaceNullstellensatz
import MinimalModel.ForMathlib.GermComponents
import MinimalModel.ForMathlib.GermDimension
import MinimalModel.ForMathlib.SquarefreeWeierstrass
import MinimalModel.ForMathlib.HeightOnePrincipal
import MinimalModel.ForMathlib.GermGraph
import MinimalModel.Kahler.ComplexGraphDimension
import MinimalModel.Kahler.ComplexPurity
import MinimalModel.ForMathlib.SquarefreeNearby
import MinimalModel.Kahler.ComplexLocalEquation
import MinimalModel.Kahler.ComplexPrimeCartier
import MinimalModel.Kahler.ComplexSpaceComponents
import MinimalModel.Kahler.ComplexRegularStalk
import MinimalModel.Kahler.ComplexLineBundle
import MinimalModel.Kahler.ComplexQFactorial
import MinimalModel.Kahler.ComplexTerminal
import MinimalModel.ForMathlib.Plurisubharmonic
import MinimalModel.Kahler.ComplexPositivity
import MinimalModel.Kahler.ComplexMMP
import MinimalModel.Kahler.ComplexTorus
import MinimalModel.Kahler.HolomorphicSheaf
import MinimalModel.Kahler.ComplexManifold
import MinimalModel.Kahler.ComplexTorusManifold
import MinimalModel.Kahler.ComplexTorusKahler
import MinimalModel.Fidelity.ComplexTorusTerminal
import MinimalModel.Fidelity.ComplexTorusQFactorial
import MinimalModel.Statements.KahlerMMP
import MinimalModel.Statements.Hypotheses
import MinimalModel.ForMathlib.IntegerRelation
import MinimalModel.Fidelity.ProjectiveSpace
import MinimalModel.Fidelity.AffineSpaceDivisors
import MinimalModel.Fidelity.SmoothLc
import MinimalModel.ForMathlib.MvPolynomialDehomogenize
import MinimalModel.Fidelity.ProjectiveSpaceDivisors
import MinimalModel.ForMathlib.TrdegKrullDim
import MinimalModel.Fidelity.ProjectiveSpacePlaces
import MinimalModel.Fidelity.ProjectiveSpaceIntersection
import MinimalModel.ForMathlib.AlternatingMapShear
import MinimalModel.Fidelity.ProjectiveSpaceCanonical
import MinimalModel.ForMathlib.MvPolynomialIntegral
import MinimalModel.Fidelity.ProjectiveSpaceSections
import MinimalModel.ForMathlib.FunctionFieldSections
import MinimalModel.ForMathlib.ClosedPointResidueField
import MinimalModel.Fidelity.ProjectiveSpaceTermination
import MinimalModel.ForMathlib.AdjoinSimpleTop
import MinimalModel.Fidelity.ProjectivePlaneLength
import MinimalModel.ForMathlib.AffineOpenField
import MinimalModel.Fidelity.KleimanVariants
import MinimalModel.Fidelity.ProjectiveSpaceNonVanishing
import MinimalModel.Fidelity.Ajit
import MinimalModel.Fidelity.TrivialityAttacks
import MinimalModel.Fidelity.TrivialityAttacksMld
import MinimalModel.Fidelity.BlowDown
import MinimalModel.Fidelity.BlowDownContraction
import MinimalModel.Fidelity.BlowDownStep
import MinimalModel.Fidelity.PositiveNegative
import MinimalModel.Fidelity.MldCurves
import MinimalModel.Fidelity.CanonicalRing
import MinimalModel.Fidelity.CanonicalRingForms
import MinimalModel.Fidelity.LSCMldUpper
import MinimalModel.Fidelity.FlopSpace
import MinimalModel.Fidelity.SpaceChart
import MinimalModel.Fidelity.FlopSpaceChart
import MinimalModel.Fidelity.FlopSpaceTorus
import MinimalModel.Fidelity.FlopSpaceCurve
import MinimalModel.Fidelity.FlopSpaceDivisors
import MinimalModel.Fidelity.FlopSpaceCanonical
import MinimalModel.Fidelity.FlopSpaceKlt
import MinimalModel.Fidelity.FlopSpaceIntersection
import MinimalModel.Fidelity.FlopSpaceCurveDot
import MinimalModel.Fidelity.LogLc
import MinimalModel.Fidelity.BlowUpPlaneHartogs
import MinimalModel.Fidelity.BlowUpPlaneLine
import MinimalModel.Fidelity.BlowUpPlaneLcPair
import MinimalModel.ForMathlib.MonoidAlgebraAwayMonoid
import MinimalModel.ForMathlib.MonoidAlgebraNormal
import MinimalModel.ForMathlib.Gordan
import MinimalModel.Toric.DualMonoid
import MinimalModel.ForMathlib.MonoidAlgebraLaurent
import MinimalModel.Toric.DualMonoidAlgebra
import MinimalModel.Toric.FaceLocalization
import MinimalModel.Toric.Chart
import MinimalModel.Toric.ToricVariety
import MinimalModel.Toric.ToricVarietyIntegral
import MinimalModel.Toric.ToricVarietyNormal
import MinimalModel.Toric.InterTensor
import MinimalModel.Toric.ToricVarietySeparated
import MinimalModel.Toric.ToricVarietyDimension
import MinimalModel.Toric.ToricNormalVariety
import MinimalModel.Toric.OrbitIdeal
import MinimalModel.Toric.OrbitIdealRay
import MinimalModel.Toric.RayPrime
import MinimalModel.Toric.RayDivisor
import MinimalModel.Toric.RayOrder
import MinimalModel.Toric.Character
import MinimalModel.Toric.TorusOrder
import MinimalModel.Toric.CharacterDivisor
import MinimalModel.Toric.CartierDivisor
import MinimalModel.Toric.SimplicialQCartier
import MinimalModel.Toric.ClassGroup
import MinimalModel.Toric.QFactorial
import MinimalModel.Toric.Ample
import MinimalModel.Fidelity.Conifold
import MinimalModel.Fidelity.FlopBase
import MinimalModel.ForMathlib.ProjAwayCompat
import MinimalModel.Fidelity.FlopContraction
import MinimalModel.Fidelity.FlopSmall
import MinimalModel.Fidelity.FlopSections
import MinimalModel.Fidelity.FlopAmple
import MinimalModel.Fidelity.FlopStep
import MinimalModel.Fidelity.FlopPairKlt
import MinimalModel.Fidelity.FlopAttacks
import MinimalModel.Toric.Separation
import MinimalModel.Fidelity.FlopBaseTorus
import MinimalModel.Fidelity.ToricMMPInstances
import MinimalModel.Fidelity.ToricBlowUpPlane
import MinimalModel.Fidelity.ToricStep
import MinimalModel.Fidelity.LcTrivialIdentity
import MinimalModel.Fidelity.SarkisovDegree
import MinimalModel.Fidelity.FoundationsF2
import MinimalModel.Fidelity.BasepointLowDim
import MinimalModel.Fidelity.TerminationLowDim
import MinimalModel.Fidelity.TerminationBig
import MinimalModel.Fidelity.FlipsOutput
import MinimalModel.Fidelity.SurfaceHypotheses
import MinimalModel.Fidelity.SurfaceAdjunction
import MinimalModel.ForMathlib.HeightCoheight
import MinimalModel.Fidelity.AbundanceLct
import MinimalModel.Fidelity.MldFujita
import MinimalModel.ForMathlib.FundamentalIdentity
import MinimalModel.Fidelity.AbundanceLowDim
import MinimalModel.Fidelity.KollarIitaka
import MinimalModel.ForMathlib.SchemeHeightCoheight
import MinimalModel.Surface.Points
import MinimalModel.Statements.IntersectionNumbers
import MinimalModel.Fidelity.SurfaceIntersectionNumbers
import MinimalModel.Fidelity.BCHMModels
import MinimalModel.Fidelity.BoundednessModels
import MinimalModel.Surface.Sections
import MinimalModel.Surface.PrincipalDivisor
import MinimalModel.Surface.Intersection
import MinimalModel.Fidelity.LowDimInstances
import MinimalModel.ForMathlib.PlaneCurveDegree
import MinimalModel.Fidelity.ProjectivePlaneCurveDegree
import MinimalModel.Surface.DotPrincipal
import MinimalModel.Surface.IntersectionForm
import MinimalModel.Fidelity.ProjectivePlaneSymmetry
import MinimalModel.Fidelity.ProjectivePlaneLineDVR
import MinimalModel.Surface.FreeMultiple
import MinimalModel.Fidelity.KleimanLine
import MinimalModel.Fidelity.IitakaStrict
import MinimalModel.Fidelity.KawamataViehwegDegreeZero
import MinimalModel.ForMathlib.RiemannInequality
import MinimalModel.Surface.RationalCurve
import MinimalModel.ForMathlib.ProductFormula
import MinimalModel.Fidelity.IntersectionNumberUnique
import MinimalModel.ForMathlib.HeightOneIntersection
import MinimalModel.Toric.SectionRing
import MinimalModel.Toric.VertexChart
import MinimalModel.ForMathlib.MvPolynomialDegreeCount
import MinimalModel.Fidelity.ProjectivePlaneSections
import MinimalModel.Toric.IntegralAmple
import MinimalModel.Toric.Complete
import MinimalModel.Fidelity.BlowUpPlaneFreeContraction
import MinimalModel.Toric.LogForm
import MinimalModel.ForMathlib.SchemeHartogs
import MinimalModel.Surface.Hartogs
import MinimalModel.Fidelity.ProjectivePlaneRiemannRoch
import MinimalModel.Surface.Restriction
import MinimalModel.Toric.ProjGlue
import MinimalModel.Statements.HanLiuHypotheses
import MinimalModel.Reductions.HanLiu
import MinimalModel.Toric.ProjIso
import MinimalModel.Toric.Projective
import MinimalModel.Toric.Places
import MinimalModel.Surface.RiemannRochCount
import MinimalModel.Surface.AmplePositive
import MinimalModel.Surface.ContractingDivisor
import MinimalModel.Surface.CastelnuovoContraction
import MinimalModel.Surface.ContractedPoint
import MinimalModel.Surface.CurveContraction
import MinimalModel.Surface.ContractionIntersection
import MinimalModel.Statements.ToricProper
import MinimalModel.Toric.CompleteProper

/-!
# Fidelity check F1 for the statements of milestone S0, for S01 and S09, for S38 and for S59 and S60

Check F1 of spec 06.3: the file of a statement builds with the pinned toolchain, it has no escape hatch, `axiom` or `opaque`, and `#print axioms` of the statement shows at most `propext`, `Classical.choice` and `Quot.sound`.

The command below fails the build when one of these conditions does not hold for the statements S04, S10, S11, S12, S20, S22, S28, S30, S32, S33, S40, S41, S49 and S50 of milestone S0, for the statements S01 and S09 of milestone S2, for the statement S38 of milestone S4, and for the statements S59 and S60 of milestone S6. For each statement it checks that:

* the statement is a definition whose value is a `Prop`, not an `axiom` or an `opaque`;
* the axioms that the statement uses (the result of `#print axioms`) are among `propext`, `Classical.choice` and `Quot.sound`. The `sorry` of Lean is the axiom `sorryAx`, so this also shows that the statement has no `sorry`;
* the files `Basic.lean`, `Foundations.lean`, `LowDim.lean`, `Termination.lean`, `Models.lean`, `Abundance.lean`, `BasicRelative.lean`, `Foliations.lean`, `OtherSettings.lean` and `KahlerMMP.lean` declare no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/IntegerRelation.lean`, `MinimalModel/Fidelity/ProjectiveSpace.lean`, `MinimalModel/Fidelity/AffineSpaceDivisors.lean`, `MinimalModel/Fidelity/SmoothLc.lean`, `MinimalModel/ForMathlib/MvPolynomialDehomogenize.lean`, `MinimalModel/Fidelity/ProjectiveSpaceDivisors.lean`, `MinimalModel/ForMathlib/TrdegKrullDim.lean`, `MinimalModel/Fidelity/ProjectiveSpacePlaces.lean`, `MinimalModel/Fidelity/ProjectiveSpaceIntersection.lean`, `MinimalModel/ForMathlib/AlternatingMapShear.lean`, `MinimalModel/Fidelity/ProjectiveSpaceCanonical.lean`, `MinimalModel/ForMathlib/MvPolynomialIntegral.lean`, `MinimalModel/Fidelity/ProjectiveSpaceSections.lean`, `MinimalModel/ForMathlib/FunctionFieldSections.lean`, `MinimalModel/ForMathlib/ClosedPointResidueField.lean` and `MinimalModel/Fidelity/ProjectiveSpaceTermination.lean` of the check F2 of S22 also declare no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/AdjoinSimpleTop.lean` and `MinimalModel/Fidelity/ProjectivePlaneLength.lean` of the check F2 of S09 also declare no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/AffineOpenField.lean` and `MinimalModel/Fidelity/KleimanVariants.lean` of the check F3 of S01 also declare no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/ProjectiveSpaceNonVanishing.lean` of the check F2 of S57 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/Ajit.lean` of the arithmetic of the source of S57 also declares no `axiom` and no `opaque`. The files `MinimalModel/Fidelity/TrivialityAttacks.lean`, `MinimalModel/Fidelity/TrivialityAttacksMld.lean`, `MinimalModel/Fidelity/BlowDown.lean`, `MinimalModel/Fidelity/BlowDownContraction.lean` and `MinimalModel/Fidelity/BlowDownStep.lean` of the check F4 also declare no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/PositiveNegative.lean` of the checks F2 and F3 of S15, S28, S30, S40 and S41 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/MldCurves.lean` of the checks F2 and F3 of S49 and F2 of S50 also declares no `axiom` and no `opaque`. The files `MinimalModel/Fidelity/CanonicalRing.lean` and `MinimalModel/Fidelity/CanonicalRingForms.lean` of the checks F2 and F3 of S32 also declare no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/LSCMldUpper.lean` of the check F3 of S50 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopSpace.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The files `MinimalModel/Fidelity/LogLc.lean` and `MinimalModel/Fidelity/BlowUpPlaneHartogs.lean` of the check F4 of S33 also declare no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/BlowUpPlaneLine.lean` of the check F4 of S33 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/BlowUpPlaneLcPair.lean` of the check F4 of S33 also declares no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/MonoidAlgebraAwayMonoid.lean`, `MinimalModel/ForMathlib/MonoidAlgebraNormal.lean`, `MinimalModel/Fidelity/Conifold.lean` and `MinimalModel/Fidelity/FlopBase.lean` of the plan for the check F4 of S20 also declare no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/ProjAwayCompat.lean` and `MinimalModel/Fidelity/FlopContraction.lean` of the plan for the check F4 of S20 also declare no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/Gordan.lean` and `MinimalModel/Toric/DualMonoid.lean` of Gordan's lemma for the cones of a fan, step A1 of the toric variety of a fan, also declare no `axiom` and no `opaque`. The files `MinimalModel/Fidelity/SpaceChart.lean` and `MinimalModel/Fidelity/FlopSpaceChart.lean` of the plan for the check F4 of S20 also declare no `axiom` and no `opaque`. The file `MinimalModel/Toric/Separation.lean` of step A2 of milestone S6, the faces and the separation lemma, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopBaseTorus.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopSpaceTorus.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopSpaceCurve.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopSpaceCurveDot.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopSpaceDivisors.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopSpaceCanonical.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopSpaceKlt.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopSpaceIntersection.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/ToricMMPInstances.lean`, the steps of the toric MMP of experiment E9 in the Lean toric code, also declares no `axiom` and no `opaque`. The file `SarkisovDegree.lean` of the vocabulary of S38 and the file `MinimalModel/Fidelity/SarkisovDegree.lean` of its check F3 also declare no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/MonoidAlgebraLaurent.lean` and `MinimalModel/Toric/DualMonoidAlgebra.lean` of the algebra `k[S_σ]` of a cone, step A3 of the toric variety of a fan, also declare no `axiom` and no `opaque`. The file `MinimalModel/Toric/FaceLocalization.lean` of step A4, the algebra of a face as a localization, also declares no `axiom` and no `opaque`. The files `MinimalModel/Kahler/Basic.lean`, `MinimalModel/Kahler/LocalModel.lean`, `MinimalModel/Kahler/ComplexSpace.lean`, `MinimalModel/Kahler/ComplexSpacePoints.lean`, `MinimalModel/Kahler/KahlerSpace.lean`, `MinimalModel/Kahler/KahlerSpaceCharts.lean`, `MinimalModel/Kahler/ComplexDivisor.lean`, `MinimalModel/Kahler/ComplexWeilDivisor.lean`, `MinimalModel/Kahler/ComplexLocalWeil.lean`, `MinimalModel/Kahler/ComplexSpaceNullstellensatz.lean`, `MinimalModel/Kahler/ComplexSpaceComponents.lean`, `MinimalModel/Kahler/ComplexRegularStalk.lean`, `MinimalModel/Kahler/ComplexLineBundle.lean`, `MinimalModel/Kahler/ComplexQFactorial.lean`, `MinimalModel/Kahler/ComplexTerminal.lean`, `MinimalModel/Kahler/ComplexPositivity.lean`, `MinimalModel/Kahler/ComplexMMP.lean`, `MinimalModel/Kahler/ComplexTorus.lean`, `MinimalModel/Kahler/HolomorphicSheaf.lean`, `MinimalModel/Kahler/ComplexManifold.lean`, `MinimalModel/Kahler/ComplexTorusManifold.lean` and `MinimalModel/Kahler/ComplexTorusKahler.lean` of the Kähler vocabulary of route R9, with `MinimalModel/ForMathlib/Plurisubharmonic.lean`, `MinimalModel/ForMathlib/HeightOneDVR.lean`, `MinimalModel/ForMathlib/NoetherNormalization.lean`, `MinimalModel/ForMathlib/ConvergentUFD.lean`, `MinimalModel/ForMathlib/GermPrimitive.lean`, `MinimalModel/ForMathlib/GermCover.lean`, `MinimalModel/ForMathlib/GermSheets.lean`, `MinimalModel/ForMathlib/GermNullstellensatz.lean`, `MinimalModel/ForMathlib/GermComponents.lean` and `MinimalModel/ForMathlib/GermDimension.lean`, also declare no `axiom` and no `opaque`. The file `MinimalModel/Toric/Chart.lean` of step A5, the charts `Spec k[S_σ]` of a fan, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/ToricVariety.lean` of step A6, the gluing of the charts into the toric variety `X_Σ`, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/ToricVarietyIntegral.lean` of step A6, the structure morphism of `X_Σ`, of finite type, and the integrality of `X_Σ`, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/InterTensor.lean` of step A7, the surjection `k[S_σ] ⊗[k] k[S_σ'] → k[S_{σ ∩ σ'}]` for two cones of a fan, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/ToricVarietySeparated.lean` of step A7, the separatedness of the toric variety `X_Σ` of a fan, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/ToricVarietyNormal.lean` of step A8, the normality of the toric variety `X_Σ` of a fan, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopSmall.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/ToricBlowUpPlane.lean`, the fan of the blow-up of `ℙ²` at a point for the fidelity checks of the toric program, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/ToricStep.lean`, the checks F2, F3 and F4 for the toric program on the blow-up of `ℙ²` at a point, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopSections.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopAmple.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopStep.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopPairKlt.lean` of the check F4 of S30 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/ComplexTorusTerminal.lean` of step P6 of the plan for the check F2 of S59, the terminal singularities of the complex torus, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopAttacks.lean` of the check F4 of S30 also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/RayOrder.lean` of step C1, the order `⟨m, u_ρ⟩` of a character along `D_ρ`, also declares no `axiom` and no `opaque`. The file `MinimalModel/Statements/Hypotheses.lean` of the named hypotheses H1 to H4 of S5 also declares no `axiom` and no `opaque`, and the command checks the conditions above for these hypotheses `RegularSurfacePoints`, `SurfaceRiemannRoch`, `SurfaceIntersectionForm` and `FreeContraction` as for the statements. The file `MinimalModel/Kahler/ComplexPurity.lean` of step P7c, the purity of a hypersurface and its local equation at a regular point, also declares no `axiom` and no `opaque`. The file `MinimalModel/Statements/IntersectionNumbers.lean` of the named hypothesis H6 of S5 also declares no `axiom` and no `opaque`, and the command checks the conditions above for the hypothesis `IntersectionNumberBasics` as for the statements. The file `MinimalModel/Fidelity/SurfaceIntersectionNumbers.lean` of the checks F2 and F3 of H6 also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/RayPrime.lean` of step C2, the height-one primes of a chart that contain a monomial, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/BCHMModels.lean` of the checks F2, F3 and F4 of S31, S34 and S37 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/BoundednessModels.lean` of the checks F2, F3 and F4 of S53, S54 and S55 also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/TorusOrder.lean` of step C2, the order zero of the characters along the prime divisors that meet the torus, also declares no `axiom` and no `opaque`. The file `MinimalModel/Surface/Sections.lean` of step A2 of milestone S5, the global functions and the spaces of sections of divisors, also declares no `axiom` and no `opaque`. The files `MinimalModel/Surface/PrincipalDivisor.lean` and `MinimalModel/Surface/Intersection.lean` of step A3 of milestone S5, the divisor of a rational function and the linearity of the intersection number, also declare no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/LowDimInstances.lean` of the check F2 of S18, S21 and S44 also declares no `axiom` and no `opaque`. The file `MinimalModel/ForMathlib/SquarefreeNearby.lean` of step P7e of the plan `docs/fidelity/S59-instance.md`, a squarefree convergent power series stays squarefree at the points near the origin, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/CartierDivisor.lean` of step C3, the torus-invariant Cartier and `ℚ`-Cartier divisors of `X_Σ`, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/SimplicialQCartier.lean` of step C3, the torus-invariant divisors of a simplicial fan are `ℚ`-Cartier, also declares no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/PlaneCurveDegree.lean` and `MinimalModel/Fidelity/ProjectivePlaneCurveDegree.lean` of step B4 of milestone S5, the degree of a plane curve, also declare no `axiom` and no `opaque`. The files `MinimalModel/Surface/DotPrincipal.lean` and `MinimalModel/Surface/IntersectionForm.lean` of step A3 of milestone S5, the first consequences of the hypothesis H6 for intersection numbers, also declare no `axiom` and no `opaque`. The file `MinimalModel/Kahler/ComplexLocalEquation.lean` of step P7e of the plan `docs/fidelity/S59-instance.md`, the local equation of a hypersurface at the points near a regular point, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/ProjectivePlaneSymmetry.lean` of the checks F2 and F3 of part 1 of the hypothesis H3 of S5 on `ℙ²` also declares no `axiom` and no `opaque`. The file `MinimalModel/Surface/FreeMultiple.lean` of step A4 of milestone S5, a free multiple of an ample divisor, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/KleimanLine.lean`, an attack of check F4 on S01, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/QFactorial.lean` of step C3, the toric variety of a simplicial fan is `ℚ`-factorial, also declares no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/RiemannInequality.lean` and `MinimalModel/Surface/RationalCurve.lean` of step D1, part 1, of milestone S5, the places of a rational curve and the Riemann inequality, also declare no `axiom` and no `opaque`. The file `MinimalModel/ForMathlib/ProductFormula.lean` of step B2a of milestone S5, the product formula for a function field of one variable, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/IntersectionNumberUnique.lean` of step B2a, the uniqueness of the intersection numbers on `ℙ²` and `F₁`, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/ComplexTorusQFactorial.lean` of step P7g of the plan for the check F2 of S59, the complex torus is `ℚ`-factorial, also declares no `axiom` and no `opaque`. The file `MinimalModel/ForMathlib/HeightOneIntersection.lean` of step A-gap, part 1, of milestone S5, a noetherian normal domain is the intersection of its localizations at the primes of height one, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/VertexChart.lean` of step B3b of milestone S6, the vertex charts of `Proj k[S_D]`, also declares no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/MvPolynomialDegreeCount.lean` and `MinimalModel/Fidelity/ProjectivePlaneSections.lean` of step B3a of milestone S5, the sections of the divisors of `ℙ²`, also declare no `axiom` and no `opaque`. The file `MinimalModel/Toric/IntegralAmple.lean` of step B2 of milestone S6, an integral ample divisor from a projective fan, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/Complete.lean` of step B1 of milestone S6, a universally closed toric variety has a complete fan, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/BlowUpPlaneFreeContraction.lean` of step B2c of milestone S5, the contraction of the line `C₂` of `F₁` by the blow-down, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/LogForm.lean` of step E1, the log form of `X_Σ`, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/ProjGlue.lean` of step B4a of milestone S6, the morphism from `X_Σ` to `Proj k[S_D]`, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/ProjIso.lean` of step B4b of milestone S6, the isomorphism `X_Σ ≅ Proj k[S_D]` for a projective fan, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/Places.lean` of step D1 of milestone S6, the places of the curves of `X_Σ`, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/Projective.lean` of step C4b of milestone S6, a projective fan gives a projective toric variety and an ample real divisor, also declares no `axiom` and no `opaque`. `MinimalModel/ForMathlib/ConvergentPowerSeries.lean`, `MinimalModel/ForMathlib/WeierstrassDivision.lean`, `MinimalModel/ForMathlib/ConvergentSubstitution.lean`, `MinimalModel/ForMathlib/RuckertBasis.lean`, `MinimalModel/ForMathlib/ConvergentAnalytic.lean`, `MinimalModel/ForMathlib/AnalyticStalkNoetherian.lean` and `MinimalModel/Kahler/ComplexSpaceNoetherian.lean`, the steps of the proof that the local rings of a complex space are noetherian, also declare no `axiom` and no `opaque`. The file `MinimalModel/Toric/ToricVarietyDimension.lean` of step A8, the dimension `n` of the toric variety `X_Σ` of a fan, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/ToricNormalVariety.lean` of step A8, the toric variety `X_Σ` of a fan as a normal variety, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/OrbitIdeal.lean` of step C1, the orbit ideal of a subcone in the ring of a chart, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/OrbitIdealRay.lean` of step C1, the orbit ideal of a ray has height one, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/RayDivisor.lean` of step C1, the prime divisor `D_ρ` of a ray of a fan, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/LcTrivialIdentity.lean` of the checks F2 and F4 of S47 also declares no `axiom` and no `opaque`. The file `MinimalModel/ForMathlib/SquarefreeWeierstrass.lean` of step P7d of the plan for the check F2 of S59, the squarefree Weierstrass polynomial of a squarefree series and its discriminant, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FoundationsF2.lean` of the checks F2, F3 and F4 of S02, S06 and S07 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/BasepointLowDim.lean` of the checks F2, F3 and F4 of S08, S13 and S15 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/TerminationLowDim.lean` of the checks F2, F3 and F4 of S16, S18 and S19 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/TerminationBig.lean` of the checks F2, F3 and F4 of S21, S23 and S24 also declares no `axiom` and no `opaque`. The file `MinimalModel/ForMathlib/HeightOnePrincipal.lean` of step P7a of the plan for the check F2 of S59, the prime ideals of height one in a local factorial ring, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlipsOutput.lean` of the checks F2, F3 and F4 of S25, S26 and S35 also declares no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/GermGraph.lean` and `MinimalModel/Kahler/ComplexGraphDimension.lean` of step P7b, the dimension of a zero set at its graph points, also declare no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/SurfaceHypotheses.lean` of the checks F2 and F3 of the hypotheses H1 and H4 of S5 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/SurfaceAdjunction.lean` of the checks F2 and F3 of parts 2 and 3 of the hypothesis H3 of S5 also declares no `axiom` and no `opaque`. The file `MinimalModel/ForMathlib/HeightCoheight.lean` of step A1a of milestone S5 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/AbundanceLct.lean` of the checks F2, F3 and F4 of S42, S44 and S48 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/MldFujita.lean` of the checks F2, F3 and F4 of S51, S52, S56 and S57 also declares no `axiom` and no `opaque`. The file `MinimalModel/ForMathlib/FundamentalIdentity.lean` of step B4 of milestone S5, the residue fields of the places of a function field of one variable and the fundamental identity, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/AbundanceLowDim.lean` of the checks F2, F3 and F4 of S14, S17, S43 and S45 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/KollarIitaka.lean` of the checks F2, F3 and F4 of S03, S29 and S46 also declares no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/SchemeHeightCoheight.lean` and `MinimalModel/Surface/Points.lean` of step A1b of milestone S5 also declare no `axiom` and no `opaque`. The file `MinimalModel/Toric/Character.lean` of step C1, the characters `χ^m` as rational functions on `X_Σ` and their order along `D_ρ`, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/CharacterDivisor.lean` of step C2, the divisor of a character, also declares no `axiom` and no `opaque`. The file `MinimalModel/Kahler/ComplexPrimeCartier.lean` of step P7f, a prime divisor of a complex manifold is Cartier, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/ProjectivePlaneLineDVR.lean` of the check F2 of the local rings in part 3 of the hypothesis H3 of S5 on `ℙ²` also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/ClassGroup.lean` of step C2, each Weil divisor of `X_Σ` is a torus-invariant divisor plus a principal divisor, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/IitakaStrict.lean`, a false variant of S46 for check F3, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/KawamataViehwegDegreeZero.lean`, a false variant of S02 for check F3, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/Ample.lean` of step C4, a strictly convex torus-invariant divisor is ample on `X_Σ`, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/SectionRing.lean` of step B3a of milestone S6, the section ring of an integral divisor on a toric variety, also declares no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/SchemeHartogs.lean` and `MinimalModel/Surface/Hartogs.lean` of step A-gap, part 2, of S5, a rational function with no pole along the prime divisors of a normal variety is regular, also declare no `axiom` and no `opaque`. The file `MinimalModel/Surface/Restriction.lean` of step D1, part 2, of S5, the restriction of the sections of a divisor to a rational curve, also declares no `axiom` and no `opaque`. The file `MinimalModel/Surface/RiemannRochCount.lean` of step D2, part 1, of S5, the Riemann-Roch count and the free multiple, also declares no `axiom` and no `opaque`. The files `MinimalModel/Surface/AmplePositive.lean` and `MinimalModel/Surface/ContractingDivisor.lean` of step D2, part 2, of S5, the positivity of an ample divisor and the free divisor that contracts a (-1)-curve, also declare no `axiom` and no `opaque`. The file `MinimalModel/Surface/CastelnuovoContraction.lean` of step D3 of S5, the contraction of a (-1)-curve with H4, also declares no `axiom` and no `opaque`. The file `MinimalModel/Surface/ContractedPoint.lean` of step D4 of S5, the local ring at the contracted point, also declares no `axiom` and no `opaque`. The file `MinimalModel/Surface/CurveContraction.lean` of step C1 of S5, the pullback of Cartier divisors and the strict transforms of curves along the contraction of a curve, also declares no `axiom` and no `opaque`. The file `MinimalModel/Surface/ContractionIntersection.lean` of step C2 of S5, the intersection data on the target of the contraction of a curve, also declares no `axiom` and no `opaque`.

The file `MinimalModel/Fidelity/ProjectivePlaneRiemannRoch.lean` of step B3b of milestone S5, the check F2 of H2 on `ℙ²`, also declares no `axiom` and no `opaque`.
* the files `Basic.lean`, `Foundations.lean`, `LowDim.lean`, `Termination.lean`, `Models.lean`, `Abundance.lean`, `BasicRelative.lean`, `Foliations.lean`, `OtherSettings.lean` and `KahlerMMP.lean` declare no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/IntegerRelation.lean`, `MinimalModel/Fidelity/ProjectiveSpace.lean`, `MinimalModel/Fidelity/AffineSpaceDivisors.lean`, `MinimalModel/Fidelity/SmoothLc.lean`, `MinimalModel/ForMathlib/MvPolynomialDehomogenize.lean`, `MinimalModel/Fidelity/ProjectiveSpaceDivisors.lean`, `MinimalModel/ForMathlib/TrdegKrullDim.lean`, `MinimalModel/Fidelity/ProjectiveSpacePlaces.lean`, `MinimalModel/Fidelity/ProjectiveSpaceIntersection.lean`, `MinimalModel/ForMathlib/AlternatingMapShear.lean`, `MinimalModel/Fidelity/ProjectiveSpaceCanonical.lean`, `MinimalModel/ForMathlib/MvPolynomialIntegral.lean`, `MinimalModel/Fidelity/ProjectiveSpaceSections.lean`, `MinimalModel/ForMathlib/FunctionFieldSections.lean`, `MinimalModel/ForMathlib/ClosedPointResidueField.lean` and `MinimalModel/Fidelity/ProjectiveSpaceTermination.lean` of the check F2 of S22 also declare no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/AdjoinSimpleTop.lean` and `MinimalModel/Fidelity/ProjectivePlaneLength.lean` of the check F2 of S09 also declare no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/AffineOpenField.lean` and `MinimalModel/Fidelity/KleimanVariants.lean` of the check F3 of S01 also declare no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/ProjectiveSpaceNonVanishing.lean` of the check F2 of S57 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/Ajit.lean` of the arithmetic of the source of S57 also declares no `axiom` and no `opaque`. The files `MinimalModel/Fidelity/TrivialityAttacks.lean`, `MinimalModel/Fidelity/TrivialityAttacksMld.lean`, `MinimalModel/Fidelity/BlowDown.lean`, `MinimalModel/Fidelity/BlowDownContraction.lean` and `MinimalModel/Fidelity/BlowDownStep.lean` of the check F4 also declare no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/PositiveNegative.lean` of the checks F2 and F3 of S15, S28, S30, S40 and S41 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/MldCurves.lean` of the checks F2 and F3 of S49 and F2 of S50 also declares no `axiom` and no `opaque`. The files `MinimalModel/Fidelity/CanonicalRing.lean` and `MinimalModel/Fidelity/CanonicalRingForms.lean` of the checks F2 and F3 of S32 also declare no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/LSCMldUpper.lean` of the check F3 of S50 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopSpace.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The files `MinimalModel/Fidelity/LogLc.lean` and `MinimalModel/Fidelity/BlowUpPlaneHartogs.lean` of the check F4 of S33 also declare no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/BlowUpPlaneLine.lean` of the check F4 of S33 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/BlowUpPlaneLcPair.lean` of the check F4 of S33 also declares no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/MonoidAlgebraAwayMonoid.lean`, `MinimalModel/ForMathlib/MonoidAlgebraNormal.lean`, `MinimalModel/Fidelity/Conifold.lean` and `MinimalModel/Fidelity/FlopBase.lean` of the plan for the check F4 of S20 also declare no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/ProjAwayCompat.lean` and `MinimalModel/Fidelity/FlopContraction.lean` of the plan for the check F4 of S20 also declare no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/Gordan.lean` and `MinimalModel/Toric/DualMonoid.lean` of Gordan's lemma for the cones of a fan, step A1 of the toric variety of a fan, also declare no `axiom` and no `opaque`. The files `MinimalModel/Fidelity/SpaceChart.lean` and `MinimalModel/Fidelity/FlopSpaceChart.lean` of the plan for the check F4 of S20 also declare no `axiom` and no `opaque`. The file `MinimalModel/Toric/Separation.lean` of step A2 of milestone S6, the faces and the separation lemma, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopBaseTorus.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopSpaceTorus.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopSpaceCurve.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopSpaceCurveDot.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopSpaceDivisors.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopSpaceCanonical.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopSpaceKlt.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopSpaceIntersection.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/ToricMMPInstances.lean`, the steps of the toric MMP of experiment E9 in the Lean toric code, also declares no `axiom` and no `opaque`. The file `SarkisovDegree.lean` of the vocabulary of S38 and the file `MinimalModel/Fidelity/SarkisovDegree.lean` of its check F3 also declare no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/MonoidAlgebraLaurent.lean` and `MinimalModel/Toric/DualMonoidAlgebra.lean` of the algebra `k[S_σ]` of a cone, step A3 of the toric variety of a fan, also declare no `axiom` and no `opaque`. The file `MinimalModel/Toric/FaceLocalization.lean` of step A4, the algebra of a face as a localization, also declares no `axiom` and no `opaque`. The files `MinimalModel/Kahler/Basic.lean`, `MinimalModel/Kahler/LocalModel.lean`, `MinimalModel/Kahler/ComplexSpace.lean`, `MinimalModel/Kahler/ComplexSpacePoints.lean`, `MinimalModel/Kahler/KahlerSpace.lean`, `MinimalModel/Kahler/KahlerSpaceCharts.lean`, `MinimalModel/Kahler/ComplexDivisor.lean`, `MinimalModel/Kahler/ComplexWeilDivisor.lean`, `MinimalModel/Kahler/ComplexLocalWeil.lean`, `MinimalModel/Kahler/ComplexSpaceNullstellensatz.lean`, `MinimalModel/Kahler/ComplexSpaceComponents.lean`, `MinimalModel/Kahler/ComplexRegularStalk.lean`, `MinimalModel/Kahler/ComplexLineBundle.lean`, `MinimalModel/Kahler/ComplexQFactorial.lean`, `MinimalModel/Kahler/ComplexTerminal.lean`, `MinimalModel/Kahler/ComplexPositivity.lean`, `MinimalModel/Kahler/ComplexMMP.lean`, `MinimalModel/Kahler/ComplexTorus.lean`, `MinimalModel/Kahler/HolomorphicSheaf.lean`, `MinimalModel/Kahler/ComplexManifold.lean`, `MinimalModel/Kahler/ComplexTorusManifold.lean` and `MinimalModel/Kahler/ComplexTorusKahler.lean` of the Kähler vocabulary of route R9, with `MinimalModel/ForMathlib/Plurisubharmonic.lean`, `MinimalModel/ForMathlib/HeightOneDVR.lean`, `MinimalModel/ForMathlib/NoetherNormalization.lean`, `MinimalModel/ForMathlib/ConvergentUFD.lean`, `MinimalModel/ForMathlib/GermPrimitive.lean`, `MinimalModel/ForMathlib/GermCover.lean`, `MinimalModel/ForMathlib/GermSheets.lean`, `MinimalModel/ForMathlib/GermNullstellensatz.lean`, `MinimalModel/ForMathlib/GermComponents.lean` and `MinimalModel/ForMathlib/GermDimension.lean`, also declare no `axiom` and no `opaque`. The file `MinimalModel/Toric/Chart.lean` of step A5, the charts `Spec k[S_σ]` of a fan, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/ToricVariety.lean` of step A6, the gluing of the charts into the toric variety `X_Σ`, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/ToricVarietyIntegral.lean` of step A6, the structure morphism of `X_Σ`, of finite type, and the integrality of `X_Σ`, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/InterTensor.lean` of step A7, the surjection `k[S_σ] ⊗[k] k[S_σ'] → k[S_{σ ∩ σ'}]` for two cones of a fan, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/ToricVarietySeparated.lean` of step A7, the separatedness of the toric variety `X_Σ` of a fan, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/ToricVarietyNormal.lean` of step A8, the normality of the toric variety `X_Σ` of a fan, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopSmall.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/ToricBlowUpPlane.lean`, the fan of the blow-up of `ℙ²` at a point for the fidelity checks of the toric program, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/ToricStep.lean`, the checks F2, F3 and F4 for the toric program on the blow-up of `ℙ²` at a point, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopSections.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopAmple.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopStep.lean` of the plan for the check F4 of S20 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopPairKlt.lean` of the check F4 of S30 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/ComplexTorusTerminal.lean` of step P6 of the plan for the check F2 of S59, the terminal singularities of the complex torus, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlopAttacks.lean` of the check F4 of S30 also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/RayOrder.lean` of step C1, the order `⟨m, u_ρ⟩` of a character along `D_ρ`, also declares no `axiom` and no `opaque`. The file `MinimalModel/Statements/Hypotheses.lean` of the named hypotheses H1 to H4 of S5 also declares no `axiom` and no `opaque`, and the command checks the conditions above for these hypotheses `RegularSurfacePoints`, `SurfaceRiemannRoch`, `SurfaceIntersectionForm` and `FreeContraction` as for the statements. The file `MinimalModel/Kahler/ComplexPurity.lean` of step P7c, the purity of a hypersurface and its local equation at a regular point, also declares no `axiom` and no `opaque`. The file `MinimalModel/Statements/IntersectionNumbers.lean` of the named hypothesis H6 of S5 also declares no `axiom` and no `opaque`, and the command checks the conditions above for the hypothesis `IntersectionNumberBasics` as for the statements. The file `MinimalModel/Fidelity/SurfaceIntersectionNumbers.lean` of the checks F2 and F3 of H6 also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/RayPrime.lean` of step C2, the height-one primes of a chart that contain a monomial, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/BCHMModels.lean` of the checks F2, F3 and F4 of S31, S34 and S37 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/BoundednessModels.lean` of the checks F2, F3 and F4 of S53, S54 and S55 also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/TorusOrder.lean` of step C2, the order zero of the characters along the prime divisors that meet the torus, also declares no `axiom` and no `opaque`. The file `MinimalModel/Surface/Sections.lean` of step A2 of milestone S5, the global functions and the spaces of sections of divisors, also declares no `axiom` and no `opaque`. The files `MinimalModel/Surface/PrincipalDivisor.lean` and `MinimalModel/Surface/Intersection.lean` of step A3 of milestone S5, the divisor of a rational function and the linearity of the intersection number, also declare no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/LowDimInstances.lean` of the check F2 of S18, S21 and S44 also declares no `axiom` and no `opaque`. The file `MinimalModel/ForMathlib/SquarefreeNearby.lean` of step P7e of the plan `docs/fidelity/S59-instance.md`, a squarefree convergent power series stays squarefree at the points near the origin, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/CartierDivisor.lean` of step C3, the torus-invariant Cartier and `ℚ`-Cartier divisors of `X_Σ`, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/SimplicialQCartier.lean` of step C3, the torus-invariant divisors of a simplicial fan are `ℚ`-Cartier, also declares no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/PlaneCurveDegree.lean` and `MinimalModel/Fidelity/ProjectivePlaneCurveDegree.lean` of step B4 of milestone S5, the degree of a plane curve, also declare no `axiom` and no `opaque`. The files `MinimalModel/Surface/DotPrincipal.lean` and `MinimalModel/Surface/IntersectionForm.lean` of step A3 of milestone S5, the first consequences of the hypothesis H6 for intersection numbers, also declare no `axiom` and no `opaque`. The file `MinimalModel/Kahler/ComplexLocalEquation.lean` of step P7e of the plan `docs/fidelity/S59-instance.md`, the local equation of a hypersurface at the points near a regular point, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/ProjectivePlaneSymmetry.lean` of the checks F2 and F3 of part 1 of the hypothesis H3 of S5 on `ℙ²` also declares no `axiom` and no `opaque`. The file `MinimalModel/Surface/FreeMultiple.lean` of step A4 of milestone S5, a free multiple of an ample divisor, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/KleimanLine.lean`, an attack of check F4 on S01, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/QFactorial.lean` of step C3, the toric variety of a simplicial fan is `ℚ`-factorial, also declares no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/RiemannInequality.lean` and `MinimalModel/Surface/RationalCurve.lean` of step D1, part 1, of milestone S5, the places of a rational curve and the Riemann inequality, also declare no `axiom` and no `opaque`. The file `MinimalModel/ForMathlib/ProductFormula.lean` of step B2a of milestone S5, the product formula for a function field of one variable, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/IntersectionNumberUnique.lean` of step B2a, the uniqueness of the intersection numbers on `ℙ²` and `F₁`, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/ComplexTorusQFactorial.lean` of step P7g of the plan for the check F2 of S59, the complex torus is `ℚ`-factorial, also declares no `axiom` and no `opaque`. The file `MinimalModel/ForMathlib/HeightOneIntersection.lean` of step A-gap, part 1, of milestone S5, a noetherian normal domain is the intersection of its localizations at the primes of height one, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/VertexChart.lean` of step B3b of milestone S6, the vertex charts of `Proj k[S_D]`, also declares no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/MvPolynomialDegreeCount.lean` and `MinimalModel/Fidelity/ProjectivePlaneSections.lean` of step B3a of milestone S5, the sections of the divisors of `ℙ²`, also declare no `axiom` and no `opaque`. The file `MinimalModel/Toric/IntegralAmple.lean` of step B2 of milestone S6, an integral ample divisor from a projective fan, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/Complete.lean` of step B1 of milestone S6, a universally closed toric variety has a complete fan, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/BlowUpPlaneFreeContraction.lean` of step B2c of milestone S5, the contraction of the line `C₂` of `F₁` by the blow-down, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/LogForm.lean` of step E1, the log form of `X_Σ`, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/ProjGlue.lean` of step B4a of milestone S6, the morphism from `X_Σ` to `Proj k[S_D]`, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/ProjIso.lean` of step B4b of milestone S6, the isomorphism `X_Σ ≅ Proj k[S_D]` for a projective fan, also declares no `axiom` and no `opaque`. The file `MinimalModel/Statements/ToricProper.lean` of step B1b of milestone S6, the statement `CompleteToricProper` that a complete fan gives a proper toric variety, also declares no `axiom` and no `opaque`, and the command checks the conditions above for this statement as for the statements. The file `MinimalModel/Toric/CompleteProper.lean` of step B1b of milestone S6, the statement `CompleteToricProper` for a projective fan, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/Places.lean` of step D1 of milestone S6, the places of the curves of `X_Σ`, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/Projective.lean` of step C4b of milestone S6, a projective fan gives a projective toric variety and an ample real divisor, also declares no `axiom` and no `opaque`. `MinimalModel/ForMathlib/ConvergentPowerSeries.lean`, `MinimalModel/ForMathlib/WeierstrassDivision.lean`, `MinimalModel/ForMathlib/ConvergentSubstitution.lean`, `MinimalModel/ForMathlib/RuckertBasis.lean`, `MinimalModel/ForMathlib/ConvergentAnalytic.lean`, `MinimalModel/ForMathlib/AnalyticStalkNoetherian.lean` and `MinimalModel/Kahler/ComplexSpaceNoetherian.lean`, the steps of the proof that the local rings of a complex space are noetherian, also declare no `axiom` and no `opaque`. The file `MinimalModel/Toric/ToricVarietyDimension.lean` of step A8, the dimension `n` of the toric variety `X_Σ` of a fan, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/ToricNormalVariety.lean` of step A8, the toric variety `X_Σ` of a fan as a normal variety, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/OrbitIdeal.lean` of step C1, the orbit ideal of a subcone in the ring of a chart, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/OrbitIdealRay.lean` of step C1, the orbit ideal of a ray has height one, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/RayDivisor.lean` of step C1, the prime divisor `D_ρ` of a ray of a fan, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/LcTrivialIdentity.lean` of the checks F2 and F4 of S47 also declares no `axiom` and no `opaque`. The file `MinimalModel/ForMathlib/SquarefreeWeierstrass.lean` of step P7d of the plan for the check F2 of S59, the squarefree Weierstrass polynomial of a squarefree series and its discriminant, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FoundationsF2.lean` of the checks F2, F3 and F4 of S02, S06 and S07 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/BasepointLowDim.lean` of the checks F2, F3 and F4 of S08, S13 and S15 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/TerminationLowDim.lean` of the checks F2, F3 and F4 of S16, S18 and S19 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/TerminationBig.lean` of the checks F2, F3 and F4 of S21, S23 and S24 also declares no `axiom` and no `opaque`. The file `MinimalModel/ForMathlib/HeightOnePrincipal.lean` of step P7a of the plan for the check F2 of S59, the prime ideals of height one in a local factorial ring, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/FlipsOutput.lean` of the checks F2, F3 and F4 of S25, S26 and S35 also declares no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/GermGraph.lean` and `MinimalModel/Kahler/ComplexGraphDimension.lean` of step P7b, the dimension of a zero set at its graph points, also declare no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/SurfaceHypotheses.lean` of the checks F2 and F3 of the hypotheses H1 and H4 of S5 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/SurfaceAdjunction.lean` of the checks F2 and F3 of parts 2 and 3 of the hypothesis H3 of S5 also declares no `axiom` and no `opaque`. The file `MinimalModel/ForMathlib/HeightCoheight.lean` of step A1a of milestone S5 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/AbundanceLct.lean` of the checks F2, F3 and F4 of S42, S44 and S48 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/MldFujita.lean` of the checks F2, F3 and F4 of S51, S52, S56 and S57 also declares no `axiom` and no `opaque`. The file `MinimalModel/ForMathlib/FundamentalIdentity.lean` of step B4 of milestone S5, the residue fields of the places of a function field of one variable and the fundamental identity, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/AbundanceLowDim.lean` of the checks F2, F3 and F4 of S14, S17, S43 and S45 also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/KollarIitaka.lean` of the checks F2, F3 and F4 of S03, S29 and S46 also declares no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/SchemeHeightCoheight.lean` and `MinimalModel/Surface/Points.lean` of step A1b of milestone S5 also declare no `axiom` and no `opaque`. The file `MinimalModel/Toric/Character.lean` of step C1, the characters `χ^m` as rational functions on `X_Σ` and their order along `D_ρ`, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/CharacterDivisor.lean` of step C2, the divisor of a character, also declares no `axiom` and no `opaque`. The file `MinimalModel/Kahler/ComplexPrimeCartier.lean` of step P7f, a prime divisor of a complex manifold is Cartier, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/ProjectivePlaneLineDVR.lean` of the check F2 of the local rings in part 3 of the hypothesis H3 of S5 on `ℙ²` also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/ClassGroup.lean` of step C2, each Weil divisor of `X_Σ` is a torus-invariant divisor plus a principal divisor, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/IitakaStrict.lean`, a false variant of S46 for check F3, also declares no `axiom` and no `opaque`. The file `MinimalModel/Fidelity/KawamataViehwegDegreeZero.lean`, a false variant of S02 for check F3, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/Ample.lean` of step C4, a strictly convex torus-invariant divisor is ample on `X_Σ`, also declares no `axiom` and no `opaque`. The file `MinimalModel/Toric/SectionRing.lean` of step B3a of milestone S6, the section ring of an integral divisor on a toric variety, also declares no `axiom` and no `opaque`. The files `MinimalModel/ForMathlib/SchemeHartogs.lean` and `MinimalModel/Surface/Hartogs.lean` of step A-gap, part 2, of S5, a rational function with no pole along the prime divisors of a normal variety is regular, also declare no `axiom` and no `opaque`. The file `MinimalModel/Surface/Restriction.lean` of step D1, part 2, of S5, the restriction of the sections of a divisor to a rational curve, also declares no `axiom` and no `opaque`. The file `MinimalModel/Surface/RiemannRochCount.lean` of step D2, part 1, of S5, the Riemann-Roch count and the free multiple, also declares no `axiom` and no `opaque`. The files `MinimalModel/Surface/AmplePositive.lean` and `MinimalModel/Surface/ContractingDivisor.lean` of step D2, part 2, of S5, the positivity of an ample divisor and the free divisor that contracts a (-1)-curve, also declare no `axiom` and no `opaque`. The file `MinimalModel/Surface/CastelnuovoContraction.lean` of step D3 of S5, the contraction of a (-1)-curve with H4, also declares no `axiom` and no `opaque`. The file `MinimalModel/Surface/ContractedPoint.lean` of step D4 of S5, the local ring at the contracted point, also declares no `axiom` and no `opaque`. The file `MinimalModel/Surface/CurveContraction.lean` of step C1 of S5, the pullback of Cartier divisors and the strict transforms of curves along the contraction of a curve, also declares no `axiom` and no `opaque`.

The command also checks itself: it must find that `sorryAx`, the axiom that Lean uses for an unproved goal, is not a standard axiom.

The file `MinimalModel/Statements/HanLiuHypotheses.lean` of the named hypotheses HL1 to HL5 of S29 also declares no `axiom` and no `opaque`, and the command checks the conditions above for these hypotheses `HanLiuDimensionDescent`, `LcTerminationOfKltTermination`, `FlipLogDiscrepancies`, `HanLiuEncSequence` and `TerminalLiftOfFlips` as for the statements. The file `MinimalModel/Reductions/HanLiu.lean` of the proof of S29 from these hypotheses also declares no `axiom` and no `opaque`.

`scripts/axioms.py` in CI checks the axioms of each declaration of the package from the record of the build. This file makes the check for these statements a part of `lake build`.
-/

open Lean Meta Elab Command

run_cmd do
  let env ← getEnv
  let standard : List Name := [`propext, `Classical.choice, `Quot.sound]
  let statements : List Name := [`MinimalModel.ConeTheoremKlt, `MinimalModel.Castelnuovo,
    `MinimalModel.SurfaceConeTheorem, `MinimalModel.SurfaceMMP, `MinimalModel.Termination,
    `MinimalModel.TerminationLc4Rational, `MinimalModel.MinimalModelConj,
    `MinimalModel.ShokurovReduction, `MinimalModel.KltFlips,
    `MinimalModel.FiniteGenerationCanonical, `MinimalModel.Abundance,
    `MinimalModel.NonVanishing, `MinimalModel.ACCMld, `MinimalModel.LSCMld,
    `MinimalModel.AlgIntFoliationMMP, `MinimalModel.KahlerThreefoldMMP,
    `MinimalModel.KleimanCriterion,
    `MinimalModel.LengthOfExtremalRays, `MinimalModel.StrongSarkisov,
    `MinimalModel.RegularSurfacePoints, `MinimalModel.SurfaceRiemannRoch,
    `MinimalModel.SurfaceIntersectionForm, `MinimalModel.FreeContraction,
    `MinimalModel.IntersectionNumberBasics, `MinimalModel.HanLiuDimensionDescent,
    `MinimalModel.LcTerminationOfKltTermination, `MinimalModel.FlipLogDiscrepancies,
    `MinimalModel.HanLiuEncSequence, `MinimalModel.TerminalLiftOfFlips,
    `MinimalModel.Toric.CompleteToricProper]
  let modules : List Name := [`MinimalModel.Statements.Basic, `MinimalModel.Statements.Foundations,
    `MinimalModel.Statements.LowDim, `MinimalModel.Statements.Termination,
    `MinimalModel.Statements.Models, `MinimalModel.Statements.Abundance,
    `MinimalModel.Statements.BasicRelative,
    `MinimalModel.Statements.Foliations, `MinimalModel.Statements.OtherSettings,
    `MinimalModel.Statements.KahlerMMP,
    `MinimalModel.Statements.Hypotheses,
    `MinimalModel.Kahler.Basic, `MinimalModel.Kahler.LocalModel,
    `MinimalModel.Kahler.ComplexSpace, `MinimalModel.Kahler.ComplexSpacePoints,
    `MinimalModel.Kahler.KahlerSpace, `MinimalModel.Kahler.KahlerSpaceCharts,
    `MinimalModel.Kahler.ComplexDivisor, `MinimalModel.Kahler.ComplexWeilDivisor,
    `MinimalModel.Kahler.ComplexLocalWeil, `MinimalModel.ForMathlib.HeightOneDVR,
    `MinimalModel.ForMathlib.NoetherNormalization, `MinimalModel.ForMathlib.ConvergentUFD,
    `MinimalModel.ForMathlib.GermPrimitive, `MinimalModel.ForMathlib.GermCover,
    `MinimalModel.ForMathlib.GermSheets, `MinimalModel.ForMathlib.GermNullstellensatz,
    `MinimalModel.Kahler.ComplexSpaceNullstellensatz, `MinimalModel.ForMathlib.GermComponents,
    `MinimalModel.ForMathlib.GermDimension, `MinimalModel.ForMathlib.SquarefreeWeierstrass,
    `MinimalModel.ForMathlib.HeightOnePrincipal, `MinimalModel.Kahler.ComplexSpaceComponents,
    `MinimalModel.Kahler.ComplexRegularStalk, `MinimalModel.ForMathlib.GermGraph,
    `MinimalModel.Kahler.ComplexGraphDimension, `MinimalModel.Kahler.ComplexPurity,
    `MinimalModel.ForMathlib.SquarefreeNearby,
    `MinimalModel.Kahler.ComplexLocalEquation, `MinimalModel.Kahler.ComplexPrimeCartier,
    `MinimalModel.Kahler.ComplexLineBundle, `MinimalModel.Kahler.ComplexQFactorial,
    `MinimalModel.Kahler.ComplexTerminal, `MinimalModel.Kahler.ComplexPositivity,
    `MinimalModel.ForMathlib.Plurisubharmonic, `MinimalModel.Kahler.ComplexMMP,
    `MinimalModel.Kahler.ComplexTorus, `MinimalModel.Kahler.HolomorphicSheaf,
    `MinimalModel.Kahler.ComplexManifold, `MinimalModel.Kahler.ComplexTorusManifold,
    `MinimalModel.Kahler.ComplexTorusKahler, `MinimalModel.Fidelity.ComplexTorusTerminal,
    `MinimalModel.Fidelity.ComplexTorusQFactorial,
    `MinimalModel.ForMathlib.ConvergentPowerSeries, `MinimalModel.ForMathlib.WeierstrassDivision,
    `MinimalModel.ForMathlib.ConvergentSubstitution, `MinimalModel.ForMathlib.RuckertBasis,
    `MinimalModel.ForMathlib.ConvergentAnalytic, `MinimalModel.ForMathlib.AnalyticStalkNoetherian,
    `MinimalModel.Kahler.ComplexSpaceNoetherian,
    `MinimalModel.ForMathlib.IntegerRelation, `MinimalModel.Fidelity.ProjectiveSpace,
    `MinimalModel.Fidelity.AffineSpaceDivisors, `MinimalModel.Fidelity.SmoothLc,
    `MinimalModel.ForMathlib.MvPolynomialDehomogenize,
    `MinimalModel.Fidelity.ProjectiveSpaceDivisors, `MinimalModel.ForMathlib.TrdegKrullDim,
    `MinimalModel.Fidelity.ProjectiveSpacePlaces, `MinimalModel.Fidelity.ProjectiveSpaceIntersection,
    `MinimalModel.ForMathlib.AlternatingMapShear, `MinimalModel.Fidelity.ProjectiveSpaceCanonical,
    `MinimalModel.ForMathlib.MvPolynomialIntegral, `MinimalModel.Fidelity.ProjectiveSpaceSections,
    `MinimalModel.ForMathlib.FunctionFieldSections, `MinimalModel.ForMathlib.ClosedPointResidueField,
    `MinimalModel.Fidelity.ProjectiveSpaceTermination, `MinimalModel.ForMathlib.AdjoinSimpleTop,
    `MinimalModel.Fidelity.ProjectivePlaneLength,
    `MinimalModel.ForMathlib.AffineOpenField,
    `MinimalModel.Fidelity.KleimanVariants,
    `MinimalModel.Fidelity.ProjectiveSpaceNonVanishing,
    `MinimalModel.Fidelity.Ajit,
    `MinimalModel.Fidelity.TrivialityAttacks,
    `MinimalModel.Fidelity.TrivialityAttacksMld,
    `MinimalModel.Fidelity.BlowDown,
    `MinimalModel.Fidelity.BlowDownContraction,
    `MinimalModel.Fidelity.BlowDownStep,
    `MinimalModel.Fidelity.PositiveNegative,
    `MinimalModel.Fidelity.MldCurves,
    `MinimalModel.Fidelity.CanonicalRing,
    `MinimalModel.Fidelity.CanonicalRingForms,
    `MinimalModel.Fidelity.LSCMldUpper,
    `MinimalModel.Fidelity.FlopSpace,
    `MinimalModel.Fidelity.SpaceChart,
    `MinimalModel.Fidelity.FlopSpaceChart,
    `MinimalModel.Fidelity.FlopSpaceTorus,
    `MinimalModel.Fidelity.FlopSpaceCurve,
    `MinimalModel.Fidelity.FlopSpaceDivisors,
    `MinimalModel.Fidelity.FlopSpaceCanonical,
    `MinimalModel.Fidelity.FlopSpaceKlt,
    `MinimalModel.Fidelity.FlopSpaceIntersection,
    `MinimalModel.Fidelity.FlopSpaceCurveDot,
    `MinimalModel.Fidelity.LogLc,
    `MinimalModel.Fidelity.BlowUpPlaneHartogs,
    `MinimalModel.Fidelity.BlowUpPlaneLine,
    `MinimalModel.Fidelity.BlowUpPlaneLcPair,
    `MinimalModel.ForMathlib.MonoidAlgebraAwayMonoid,
    `MinimalModel.ForMathlib.MonoidAlgebraNormal,
    `MinimalModel.ForMathlib.Gordan,
    `MinimalModel.Toric.DualMonoid,
    `MinimalModel.ForMathlib.MonoidAlgebraLaurent,
    `MinimalModel.Toric.DualMonoidAlgebra,
    `MinimalModel.Toric.FaceLocalization,
    `MinimalModel.Toric.Chart,
    `MinimalModel.Toric.ToricVariety,
    `MinimalModel.Toric.ToricVarietyIntegral,
    `MinimalModel.Toric.ToricVarietyNormal,
    `MinimalModel.Toric.InterTensor,
    `MinimalModel.Toric.ToricVarietySeparated,
    `MinimalModel.Toric.ToricVarietyDimension,
    `MinimalModel.Toric.ToricNormalVariety,
    `MinimalModel.Toric.OrbitIdeal,
    `MinimalModel.Toric.OrbitIdealRay,
    `MinimalModel.Toric.RayPrime,
    `MinimalModel.Toric.RayDivisor,
    `MinimalModel.Toric.RayOrder,
    `MinimalModel.Toric.Character,
    `MinimalModel.Toric.TorusOrder,
    `MinimalModel.Toric.CharacterDivisor,
    `MinimalModel.Toric.CartierDivisor,
    `MinimalModel.Toric.SimplicialQCartier,
    `MinimalModel.Toric.ClassGroup,
    `MinimalModel.Toric.QFactorial,
    `MinimalModel.Toric.Ample,
    `MinimalModel.Fidelity.Conifold,
    `MinimalModel.Fidelity.FlopBase,
    `MinimalModel.ForMathlib.ProjAwayCompat,
    `MinimalModel.Fidelity.FlopContraction,
    `MinimalModel.Fidelity.FlopSmall,
    `MinimalModel.Fidelity.FlopSections,
    `MinimalModel.Fidelity.FlopAmple,
    `MinimalModel.Fidelity.FlopStep,
    `MinimalModel.Fidelity.FlopPairKlt,
    `MinimalModel.Fidelity.FlopAttacks,
    `MinimalModel.Toric.Separation,
    `MinimalModel.Fidelity.FlopBaseTorus,
    `MinimalModel.Fidelity.ToricMMPInstances,
    `MinimalModel.Fidelity.ToricBlowUpPlane,
    `MinimalModel.Fidelity.ToricStep,
    `MinimalModel.Fidelity.LcTrivialIdentity,
    `MinimalModel.Statements.SarkisovDegree,
    `MinimalModel.Fidelity.SarkisovDegree,
    `MinimalModel.Fidelity.FoundationsF2,
    `MinimalModel.Fidelity.BasepointLowDim,
    `MinimalModel.Fidelity.TerminationLowDim,
    `MinimalModel.Fidelity.TerminationBig,
    `MinimalModel.Fidelity.FlipsOutput,
    `MinimalModel.Fidelity.SurfaceHypotheses,
    `MinimalModel.Fidelity.SurfaceAdjunction,
    `MinimalModel.ForMathlib.HeightCoheight,
    `MinimalModel.Fidelity.AbundanceLct,
    `MinimalModel.Fidelity.MldFujita,
    `MinimalModel.ForMathlib.FundamentalIdentity,
    `MinimalModel.Fidelity.AbundanceLowDim,
    `MinimalModel.Fidelity.KollarIitaka,
    `MinimalModel.ForMathlib.SchemeHeightCoheight,
    `MinimalModel.Surface.Points,
    `MinimalModel.Statements.IntersectionNumbers,
    `MinimalModel.Fidelity.SurfaceIntersectionNumbers,
    `MinimalModel.Fidelity.BCHMModels,
    `MinimalModel.Fidelity.BoundednessModels,
    `MinimalModel.Surface.Sections,
    `MinimalModel.Surface.PrincipalDivisor,
    `MinimalModel.Surface.Intersection,
    `MinimalModel.Fidelity.LowDimInstances,
    `MinimalModel.ForMathlib.PlaneCurveDegree,
    `MinimalModel.Fidelity.ProjectivePlaneCurveDegree,
    `MinimalModel.Surface.DotPrincipal,
    `MinimalModel.Surface.IntersectionForm,
    `MinimalModel.Fidelity.ProjectivePlaneSymmetry,
    `MinimalModel.Fidelity.ProjectivePlaneLineDVR,
    `MinimalModel.Surface.FreeMultiple,
    `MinimalModel.Fidelity.KleimanLine,
    `MinimalModel.Fidelity.IitakaStrict,
    `MinimalModel.Fidelity.KawamataViehwegDegreeZero,
    `MinimalModel.ForMathlib.RiemannInequality,
    `MinimalModel.Surface.RationalCurve,
    `MinimalModel.ForMathlib.ProductFormula,
    `MinimalModel.Fidelity.IntersectionNumberUnique,
    `MinimalModel.ForMathlib.HeightOneIntersection,
    `MinimalModel.Toric.SectionRing,
    `MinimalModel.Toric.SectionRing,
    `MinimalModel.Toric.VertexChart,
    `MinimalModel.ForMathlib.MvPolynomialDegreeCount,
    `MinimalModel.Fidelity.ProjectivePlaneSections,
    `MinimalModel.Toric.IntegralAmple,
    `MinimalModel.Toric.Complete,
    `MinimalModel.Fidelity.BlowUpPlaneFreeContraction,
    `MinimalModel.Toric.LogForm,
    `MinimalModel.ForMathlib.SchemeHartogs,
    `MinimalModel.Surface.Hartogs,
    `MinimalModel.Fidelity.ProjectivePlaneRiemannRoch,
    `MinimalModel.Surface.Restriction,
    `MinimalModel.Toric.ProjGlue,
    `MinimalModel.Statements.HanLiuHypotheses,
    `MinimalModel.Reductions.HanLiu,
    `MinimalModel.Toric.ProjIso,
    `MinimalModel.Toric.Projective,
    `MinimalModel.Toric.Places,
    `MinimalModel.Surface.RiemannRochCount,
    `MinimalModel.Surface.AmplePositive,
    `MinimalModel.Surface.ContractingDivisor,
    `MinimalModel.Surface.CastelnuovoContraction,
    `MinimalModel.Surface.ContractedPoint,
    `MinimalModel.Surface.CurveContraction,
    `MinimalModel.Surface.ContractionIntersection,
    `MinimalModel.Statements.ToricProper,
    `MinimalModel.Toric.CompleteProper]
  -- The axioms of `n` that are not standard.
  let other (n : Name) : CommandElabM (List Name) := do
    let axioms ← liftCoreM <| collectAxioms n
    return axioms.toList.filter (· ∉ standard)
  unless (← other `sorryAx) == [`sorryAx] do
    throwError "the check of the axioms does not see the axiom sorryAx"
  for n in statements do
    let some (.defnInfo info) := env.find? n
      | throwError "the statement {n} is not a definition"
    let isProp ← liftTermElabM <| forallTelescope info.type fun _ b => return b.isProp
    unless isProp do
      throwError "the statement {n} is not a Prop"
    let bad ← other n
    unless bad.isEmpty do
      throwError "the statement {n} uses the axioms {bad}, which are not standard"
  for m in modules do
    let some idx := env.getModuleIdx? m | throwError "the module {m} is not imported"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      match env.find? n with
      | some (.axiomInfo _) => throwError "the module {m} declares the axiom {n}"
      | some (.opaqueInfo _) => throwError "the module {m} declares the opaque constant {n}"
      | _ => pure ()
