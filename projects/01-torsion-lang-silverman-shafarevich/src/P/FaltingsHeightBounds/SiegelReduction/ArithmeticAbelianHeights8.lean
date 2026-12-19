module
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition5

@[expose] public section

namespace Arithmetic.AbelianHeights

theorem arithmeticAbelianHeights_298 (h : ThetaJetLinearIndependent) (hO : ArithmeticAbelianHeightsCondition_175) :
    ExistsThetaRatioJacobianNeZero :=
  hO h

theorem arithmeticAbelianHeights_158 (h : ThetaImageCutOutByForms) (hO : ArithmeticAbelianHeightsCondition_188) :
    ZeroOfThetaRelationsIsThetaVector :=
  hO h

theorem arithmeticAbelianHeights_221 (h : ThetaJetLinearIndependentEven) (hO : ArithmeticAbelianHeightsCondition_168) :
    ExistsThetaRatioJacobianNeZero :=
  hO h

end Arithmetic.AbelianHeights
