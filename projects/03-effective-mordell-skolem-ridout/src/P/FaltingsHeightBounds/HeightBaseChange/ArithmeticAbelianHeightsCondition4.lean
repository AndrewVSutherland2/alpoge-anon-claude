module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ThetaModelLocalHeightNeBot
public import P.FaltingsHeightBounds.HeightConjectureDefs.NumberFieldHeightCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

def ArithmeticAbelianHeightsCondition_423 : Prop := ThetaModelLocalLowerBoundsOfNormalized → ThetaModelLocalHeightNeBot

def ArithmeticAbelianHeightsCondition_444 : Prop := ThetaModelLocalLowerBoundsOfNormalized → ThetaModelLocalHeightEventuallyNonneg

def ArithmeticAbelianHeightsCondition_338 : Prop :=
  NumberFieldMvPolynomialCondition_63 →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ThetaRatioMapAeInjective g M hM) →
    ThetaEntireInZ → ThetaNonrelationNeZeroAE → ExistsThetaRatioJacobianNeZero → ExistsTopFormRatioJacobian → TopFormRealizationConstant

theorem dvdDvd_11 (reflInProof_9 : ThetaNotIdenticallyZero) (h₃ : TopFormModelCondition)
    (h₄ : TopFormModelCondition_2) (h₆ : TopFormModelCondition_4) (h₇ : TopFormModelCondition_3)
    (h₈ : ∀ g, @NumberFieldTopFormModelCondition_12 g) (h₉ : ∀ g, @NumberFieldTopFormModelCondition_9 g) (hAn : ThetaEntireInZ)
    (reflInProof_12 : AnalyticOnNhdUnivCondition) (reflInProof_13 : ExistsThetaRatioJacobianNeZero) (hMulDistinct_3 : ZeroOfThetaRelationsIsThetaVector)
    (overIndep_2 : AlgebraicRelationOfComplexRelation) (hLoc : RegularAtPointOfLocallyAnalytic) (reflInProof_16 : TopFormRealizationConstant)
    (reflInProof_17 : ArithmeticAbelianHeightsCondition_74) (reflInProof_20 : ArithmeticAbelianHeightsCondition_63) (reflInProof_19 : ArithmeticAbelianHeightsCondition_89)
    (reflInProof_18 : ArithmeticAbelianHeightsCondition_80) (reflInProof_10 : ArithmeticAbelianHeightsCondition_60)
    (reflInProof_14 : ArithmeticAbelianHeightsCondition_61) (spanInProof_20 : ArithmeticAbelianHeightsCondition_71)
    (iSupConstZero_2 : ThetaModelLocalLowerBoundsOfNormalized) (argumentInProof_100 : ArithmeticAbelianHeightsCondition_444)
    (argumentInProof_91 : ArithmeticAbelianHeightsCondition_423) (h₁₁ : ∀ g, @NumberFieldTopFormModelCondition_6 g) (hH : NumberFieldTopFormModelCondition_17) :
    ThetaModelHeightIsReal :=
  dvdDvd_3 reflInProof_9 h₃ h₄ h₆ h₇ h₈ h₉ hAn reflInProof_12 reflInProof_13 hMulDistinct_3 overIndep_2 hLoc reflInProof_16 reflInProof_17
    reflInProof_20 reflInProof_19 reflInProof_18 reflInProof_10 reflInProof_14 spanInProof_20 (argumentInProof_100 iSupConstZero_2) h₁₁ (argumentInProof_91 iSupConstZero_2) hH

end Arithmetic.AbelianHeights
