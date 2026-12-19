import P.MixedShimuraVarieties.MixedLieSubalgebras.MonoDepGt3
import P.MixedShimuraVarieties.MixedLieSubalgebras.LinearCombinationSingleLinearCombination

set_option autoImplicit false
namespace OptimalSubvarieties.C

theorem elimEqMatrix (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b1Impl : B1Impl) (good : SubMembershipValuationCondition) (argumentInProof_510 : MBImpl) (cjImpl : SubIsSymmCondition) (gc : MvPolynomialCondition) :
    DifferentiableOnBallCondition_3 ∧ ValuationConditionLieCondition ∧ IsDomainHenselianLocalRingCondition ∧ CharZeroCardCondition ∧ SubIsSymmCondition_2 ∧ ValuationConditionSubCondition ∧ SubringMonomialIsOfFinAdCondition ∧ SubringSpecCondition ∧ MvPolynomialSubgroupCondition_8 :=
  have aevalLeMul := idealMembershipNeIff G l k b1Impl argumentInProof_510 cjImpl gc
  have commuteRefl := detMatrixInj_2 G l k b1Impl argumentInProof_510 aevalLeMul
  have cl := aMemRange_2 G l k b1Impl argumentInProof_510 aevalLeMul commuteRefl
  have fderivGt := algebraicNumbersAlgebraicNumbers G l k b1Impl argumentInProof_510 commuteRefl
  ⟨aevalLeMul, commuteRefl, cl, traceEndInlInjective G l argumentInProof_510 cl, monoGood_2 G l b1Impl good argumentInProof_510 cl, xEqSec l b1Impl argumentInProof_510, fderivGt,
    monoGood G l b1Impl good argumentInProof_510 cjImpl gc commuteRefl cl fderivGt, monoDepGt_10 G l b1Impl good argumentInProof_510 gc cl⟩

end OptimalSubvarieties.C
