module
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition

@[expose] public section

namespace Arithmetic.AbelianHeights

theorem arithmeticAbelianHeights_122 (hA : MatrixSymplecticGroupCondition) (hM : MatrixPosDefCondition_6)
    (hD : MatrixSiegelCondition_65) (hR : ArithmeticAbelianHeightsCondition_65) : MatrixSiegelCondition_8 :=
  hR hA hM hD

theorem arithmeticAbelianHeights_289 (hA : MatrixSymplecticGroupCondition)
    (hMem : ThetaBasisIsThetaFunction) (hS : ThetaFunctionsSpannedByBasis) (hN : ThetaNotIdenticallyZero)
    (hT : ArithmeticAbelianHeightsCondition_73) : SymplecticGroupToEmbeddingCondition :=
  hT hA hMem hS hN

theorem arithmeticAbelianHeights_180 (hA : MatrixSymplecticGroupCondition) (hM : MatrixPosDefCondition_6)
    (hD : MatrixSiegelCondition_65) (hR : ArithmeticAbelianHeightsCondition_65) (h₁ : ThetaBasisIsThetaFunction) (h₂ : ThetaFunctionsSpannedByBasis)
    (h₃ : ThetaBasisMulExpansion) (h₄ : LatticeGaussSumTailLtMain) (h₅ : ArithmeticAbelianHeightsCondition_158)
    (hT : MatrixSymplecticGroupCondition_12) (hP : ArithmeticAbelianHeightsCondition_128) : ThetaMulSurjective :=
  hP hA (arithmeticAbelianHeights_122 hA hM hD hR) (h₅ h₁ h₂ h₃ h₄) hT

theorem arithmeticAbelianHeights_114 (hA : MatrixSymplecticGroupCondition)
    (hM : MatrixPosDefCondition_6) (hD : MatrixSiegelCondition_65) (hR : ArithmeticAbelianHeightsCondition_65)
    (hMem : ThetaBasisIsThetaFunction) (spanInProof_20 : ThetaFunctionsSpannedByBasis) (hN : ThetaNotIdenticallyZero) (hT : ArithmeticAbelianHeightsCondition_73)
    (hS : MatrixSiegelCondition_5) (hRed : ReducedFrameDetNeZero)
    (hTr : ArithmeticAbelianHeightsCondition_59) (hF : ArithmeticAbelianHeightsCondition_88) :
    ExistsThetaFrameDetNeZero :=
  hF hA (arithmeticAbelianHeights_122 hA hM hD hR) hRed
    (hTr hA (arithmeticAbelianHeights_289 hA hMem spanInProof_20 hN hT) hS)

theorem arithmeticAbelianHeights_206 (hA : MatrixSymplecticGroupCondition) (hM : MatrixPosDefCondition_6)
    (hD : MatrixSiegelCondition_65) (hR : ArithmeticAbelianHeightsCondition_65) (hMem : ThetaBasisIsThetaFunction) (spanInProof_20 : ThetaFunctionsSpannedByBasis)
    (hN : ThetaNotIdenticallyZero) (hT : ArithmeticAbelianHeightsCondition_73)
    (hS : MatrixSiegelCondition_5) (hRed : ReducedFrameDetNeZero)
    (hTr : ArithmeticAbelianHeightsCondition_59) (hF : ArithmeticAbelianHeightsCondition_88)
    (argumentInProof_17 : ThetaConstBoundsOnReduced) (hC : ArithmeticAbelianHeightsCondition_187) (hP : ArithmeticAbelianHeightsCondition_162)
    (argumentInProof : MvPolynomialAevalCondition_12) (hG : IdealMvPolynomialCondition_20) (hZImpl : IdealMvPolynomialCondition_24)
    (hH : MvPolynomialIsConnectedCondition_4) (hL : MvPolynomialContinuousOnCondition)
    (hMc : ArithmeticAbelianHeightsCondition_56) (hI : IdealMvPolynomialCondition_15) (argumentInProof_27 : ArithmeticAbelianHeightsCondition_164) :
    ZeroLocusEvalCondition_2 :=
  argumentInProof_27 (hP hS) argumentInProof
    (arithmeticAbelianHeights_114 hA hM hD hR hMem spanInProof_20 hN hT hS hRed hTr hF) hS
    (hC hA (arithmeticAbelianHeights_122 hA hM hD hR)
      (arithmeticAbelianHeights_289 hA hMem spanInProof_20 hN hT) hS argumentInProof_17) hG hZImpl (hMc hH hL) hI

theorem arithmeticAbelianHeights_148 (hH : ExistsLevelTwoThetaNeZero)
    (hO : ArithmeticAbelianHeightsCondition_53) : ExistsQuarterCharThetaNullProdNeZero :=
  hO hH

theorem arithmeticAbelianHeights_182 (hA : MatrixSymplecticGroupCondition) (hM : MatrixPosDefCondition_6)
    (hD : MatrixSiegelCondition_65) (hR : ArithmeticAbelianHeightsCondition_65) (hMem : ThetaBasisIsThetaFunction) (spanInProof_20 : ThetaFunctionsSpannedByBasis)
    (hN : ThetaNotIdenticallyZero) (hT : ArithmeticAbelianHeightsCondition_73)
    (hS : MatrixSiegelCondition_5) (hRed : ReducedFrameDetNeZero)
    (hTr : ArithmeticAbelianHeightsCondition_59) (hF : ArithmeticAbelianHeightsCondition_88)
    (argumentInProof_17 : ThetaConstBoundsOnReduced) (argumentInProof_16 : ExistsLevelTwoThetaNeZero) (flatAlgebraMap : MatrixSiegelCondition_6)
    (argumentInProof_18 : ExistsThetaJacobianNeZeroOfReduced) (hZImpl : ArithmeticAbelianHeightsCondition_207)
    (hBC : ArithmeticAbelianHeightsCondition_132) (castInProof_95 : ArithmeticAbelianHeightsCondition_98)
    (argumentInProof_34 : MvPolynomialAevalCondition_15) (hG : IdealMvPolynomialCondition_20)
    (reflInProof_16 : IdealMvPolynomialCondition_24) (hH : MvPolynomialIsConnectedCondition_4)
    (hL : MvPolynomialContinuousOnCondition) (hMc : ArithmeticAbelianHeightsCondition_56) (hI : IdealMvPolynomialCondition_15)
    (argumentInProof_27 : ArithmeticAbelianHeightsCondition_107) : ZeroLocusEvalCondition :=
  argumentInProof_27 (castInProof_95 flatAlgebraMap) argumentInProof_34
    (arithmeticAbelianHeights_114 hA hM hD hR hMem spanInProof_20 hN hT hS hRed hTr hF)
    (hZImpl hA (arithmeticAbelianHeights_122 hA hM hD hR)
      (arithmeticAbelianHeights_289 hA hMem spanInProof_20 hN hT) flatAlgebraMap argumentInProof_18) hS flatAlgebraMap
    (hBC hA (arithmeticAbelianHeights_122 hA hM hD hR)
      (arithmeticAbelianHeights_289 hA hMem spanInProof_20 hN hT) flatAlgebraMap argumentInProof_17 argumentInProof_16)
    hG reflInProof_16 (hMc hH hL) hI

end Arithmetic.AbelianHeights
