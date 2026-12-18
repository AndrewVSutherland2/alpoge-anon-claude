module
public import P.FaltingsHeightBounds.SiegelReduction.SelUnivHprime
public import P.FaltingsHeightBounds.ThetaMapInjectivity.HpropHcong
public import P.FaltingsHeightBounds.ThetaMapInjectivity.MaxHbase2
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ThetaMapFibreNearbyParamsOfSteps
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.HcoefUnivIcc
public import P.FaltingsHeightBounds.ThetaMapInjectivity.LcmLcmPos
public import P.FaltingsHeightBounds.ThetaMapInjectivity.PosOfNeZeroNeIff
public import P.FaltingsHeightBounds.ThetaMapInjectivity.HEHprop
public import P.FaltingsHeightBounds.ThetaMapInjectivity.HTLeRfl2
public import P.FaltingsHeightBounds.ThetaMapInjectivity.PushNot
public import P.FaltingsHeightBounds.ThetaMapInjectivity.HcongIsUnitIffNeZero
public import P.FaltingsHeightBounds.ThetaMapInjectivity.HpropDvdRefl
public import P.FaltingsHeightBounds.ThetaMapInjectivity.InlInrNe
public import P.FaltingsHeightBounds.ThetaMapInjectivity.HdenseTwoPos
public import P.FaltingsHeightBounds.ThetaMapInjectivity.HTLeRfl

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

theorem hpropHcongHEHprop (argumentInProof_3 : ThetaImageCutOutByFormsTwo)
    (hBD : MvPolynomialIsWeightedHomogeneous) (argumentInProof_29 : ThetaFiberIsLatticeCosetTwo) (argumentInProof_30 : ThetaMatchAffineTwo)
    (hdescInProof_2 : ThetaVectorNeZeroEven) (argumentInProof_36 : ThetaJetLinearIndependentEven)
    (argumentInProof_47 : MatrixMvPolynomialCondition_13) (hdescInProof_6 : ArithmeticAbelianHeightsCondition_17)
    (naturalInProof_73 : ArithmeticAbelianHeightsCondition_31) : ArithmeticAbelianHeightsCondition_21 :=
  selUnivHprime posOfNeZeroNeIff hpropDvdRefl
    hpropHcong hdenseTwoPos
    hEHprop hTLeRfl hTLeRfl_2
    thetaMapFibreNearbyParams_of_steps hcongIsUnitIffNeZero
    lcmLcmPos_2 pushNotInProof_10 hBD inlInrNe argumentInProof_3
    argumentInProof_29 argumentInProof_30 hdescInProof_2 argumentInProof_36 argumentInProof_47 hdescInProof_6 naturalInProof_73

theorem maxHbase_2 (argumentInProof_3 : ThetaImageCutOutByFormsTwo)
    (numInProof_5 : MvPolynomialFrameCondition) (hCD : MvPolynomialIsWeightedHomogeneous_2)
    (argumentInProof_29 : ThetaFiberIsLatticeCosetTwo) (argumentInProof_30 : ThetaMatchAffineTwo)
    (hdescInProof_2 : ThetaVectorNeZeroEven) (argumentInProof_36 : ThetaJetLinearIndependentEven)
    (argumentInProof_47 : MatrixMvPolynomialCondition_13) (hdescInProof_6 : ArithmeticAbelianHeightsCondition_17)
    (naturalInProof_73 : ArithmeticAbelianHeightsCondition_31) : ArithmeticAbelianHeightsCondition_21 :=
  hpropHcongHEHprop argumentInProof_3
    (maxHbase numInProof_5 hcoefUnivIcc hCD) argumentInProof_29 argumentInProof_30 hdescInProof_2 argumentInProof_36
    argumentInProof_47 hdescInProof_6 naturalInProof_73

end Arithmetic.AbelianHeights
