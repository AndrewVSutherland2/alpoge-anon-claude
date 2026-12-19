import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated
import P.MilnorWoodMethod.LaurentPlaneModels.Frames
import P.MilnorWoodMethod.GoodReductionHeights.SubmoduleChart

namespace Arithmetic.MilnorWood
open CoversAndRothBounds

theorem PointedCurveAlgebra.coreInProof_3 : PointedCurveAlgebra.DegreeMvPolynomialCondition :=
  ⟨L2RiemannRoch.filterInProof_2.countInProof_4 bGt l2RiemannRochFormulas.separation L2RiemannRoch.filterInProof_2.lamDiscrHbHlift, L2RiemannRoch.filterInProof_2.countInProof_6⟩

theorem L2RiemannRoch.countInProof_7 : L2RiemannRoch.TopologicalSpaceDimCondition_5 :=
  have s := L2RiemannRoch.filterInProof_2
  s.countInProof_7 bGt (s.saturationInProof_7 bGt groupInProof (s.saturation s.saturationInProof_5) (s.componentsInProof bGt)
    (s.supIdentity_6 bGt s.saturationInProof_6) (s.intermediateFieldInProof_23 bGt)) (s.pointCount bGt) (s.countInProof_2 bGt)
    (s.saturationInProof_8 bGt s.countInProof_6 PointedCurveAlgebra.coreInProof_3.countInProof_4)

theorem CoversAndRothBounds.cardBoundBGt : CoversAndRothBounds.DerivationModelCondition :=
  have cardBound := hrangeHdisc isAlgebraicAdjoin.openPartialHomeomorphEqTarget adjoinPoints_isEmbedding_range_eq_pts
  bGt_3 bGt isAlgebraicAdjoin.cover adjoinPoints_isEmbedding_range_eq_pts cardBound (mvPolynomialAeval_17 adjoinPoints_isEmbedding_range_eq_pts cardBound)
    (hrangeSubalgebra isAlgebraicAdjoin.bounded adjoinPoints_isEmbedding_range_eq_pts)
    (pointsHrange isAlgebraicAdjoin.rankLePow isAlgebraicAdjoin.toSubringLocalRing adjoinPoints_isEmbedding_range_eq_pts)

theorem Core.coreInProof_3 : Core.DegreeMvPolynomialCondition := by
  have s := VolumePositivity.filterInProof_2
  have logBound_15 := s.logBound_15 bGt
  have diamondInProof_3 := s.diamondInProof_3 bGt
  have diamondInProof_5 := s.diamondInProof_5 bGt logBound_15
  have diamondInProof := s.diamondInProof bGt logBound_15 diamondInProof_3 diamondInProof_5
  have diamondInProof_4 := s.diamondInProof_4 bGt logBound_15 diamondInProof_3 diamondInProof_5 diamondInProof
  have hMap_25 := s.hMap_25 bGt l2RiemannRochFormulas s.diamondInProof_16
  have mulNePow := s.mulNePow bGt l2RiemannRochFormulas logBound_15 diamondInProof_5 hMap_25
  have diamondInProof_6 := s.diamondInProof_6 bGt diamondInProof diamondInProof_4 mulNePow
  have diamondInProof_11 := s.diamondInProof_11 bGt logBound_15 diamondInProof_5 diamondInProof mulNePow (s.atTopInProof_6 bGt)
    (s.isSchemeTheoreticallyDominantSpec bGt filterTopBGt (s.evaluation bGt))
  have diamondInProof_2 := s.diamondInProof_2 bGt diamondInProof hMap_25 diamondInProof_6 diamondInProof_11 s.addSubOfLe s.diamondInProof_8
  exact ⟨logBound_15, diamondInProof_3, diamondInProof_5, diamondInProof, diamondInProof_4, s.common bGt, s.diamondInProof_10 bGt l2RiemannRochFormulas diamondInProof_5 diamondInProof, hMap_25,
    mulNePow, diamondInProof_6, s.evaluation bGt, s.atTopInProof_6 bGt, diamondInProof_11, s.diamondInProof_8, diamondInProof_2,
    s.dual bGt diamondInProof hMap_25 mulNePow diamondInProof_2, s.lowerBound bGt diamondInProof_5 (s.diamond bGt l2RiemannRochFormulas groupInProof),
    s.limit s.diamondInProof_16, BranchedCoverAnalysis.filterInProof_2.completionIdentity, L2RiemannRoch.filterInProof_2.countInProof_2 bGt, L2RiemannRoch.countInProof_7, CoversAndRothBounds.cardBoundBGt,
    charZeroCharZeroOfInjectiveAlgebra_6⟩

end Arithmetic.MilnorWood
