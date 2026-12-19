import P.FaltingsHeightBounds.SemiabelianReduction.Spec

namespace Arithmetic.AbelianHeights.Semiabelian

theorem subIdentityTan (subIdentity_106 : EssFiniteTypeDualNumberCondition) (absoluteValueEqNorm : NumberFieldIsAlgClosureCondition) (inj : IsFractionRingEssFiniteTypeCondition) (con : PermEquivPermPhaseData)
    (loc : IdealIntegralClosureAdjoin) (argumentInProof_455 : FlatIntermediateFieldCondition) (contDiffAtIdentity : ArithmeticAbelianHeightsCondition_115) (basInProof : PrimeCharPCondition_114) (argumentInProof_491 : ArithmeticAbelianHeightsCondition_198)
    (traceEqSum : ArithmeticAbelianHeightsCondition_114) (tan : TangentImpl) (sumMemMap : SubmoduleCondition_12) (cur : SubmoduleConditionTangentCondition) (isAlgebraicIff_2 : TangentLiftCondition) (existsInjectiveIdealSpan : Lift)
    (sIdentity_11 : EtaleCoordinates_2) (gen : LiftLangCondition_5) (lan : LiftLangCondition_2) (red : DepConditionLiouvilleCondition) (addBoundLieClosure_2 : PTorsionFiniteCharP)
    (bas : SchemeSpecCondition) (tor : ArithmeticAbelianHeightsCondition_138) (faceInProof_2 : IsCommMonObjIsOpenImmersionCondition) (fib : ArithmeticAbelianHeightsCondition_157) (law : ArithmeticAbelianHeightsCondition_140)
    (arithmeticActionDen : SchemeLocallyOfFiniteTypeCondition) (top : ArithmeticAbelianHeightsCondition_91) (basInProof_2 : ArithmeticAbelianHeightsCondition_151) : NumberFieldAbelianVarietyCondition_6 ∧ AbelianVarietySmoothModelCondition :=
  have p := isAlgebraicIff_2 subIdentity_106 tan (cur sumMemMap)
  ⟨top bas p (fib p (addBoundLieClosure_2 (argumentInProof_491 argumentInProof_455 (contDiffAtIdentity con loc) basInProof) (traceEqSum con loc) (cur sumMemMap) sIdentity_11 (lan absoluteValueEqNorm existsInjectiveIdealSpan (gen subIdentity_106 inj)) (red existsInjectiveIdealSpan))
    (tor bas) faceInProof_2) (law bas) arithmeticActionDen, basInProof_2 bas⟩

end Arithmetic.AbelianHeights.Semiabelian
