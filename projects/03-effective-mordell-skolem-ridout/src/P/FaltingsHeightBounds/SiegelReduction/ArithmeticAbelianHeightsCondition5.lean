module
public import P.FaltingsHeightBounds.ThetaAffineCharts.ThetaEntireInZ
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition3

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial

def ArithmeticAbelianHeightsCondition_175 : Prop :=
  ThetaJetLinearIndependent → ExistsThetaRatioJacobianNeZero

def ArithmeticAbelianHeightsCondition_188 : Prop :=
  ThetaImageCutOutByForms → ZeroOfThetaRelationsIsThetaVector

def ArithmeticAbelianHeightsCondition_168 : Prop :=
  ThetaJetLinearIndependentEven → ExistsThetaRatioJacobianNeZero

end Arithmetic.AbelianHeights
