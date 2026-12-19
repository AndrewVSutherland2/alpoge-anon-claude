import P.MixedShimuraVarieties.JacobiForms.RingHomDFunLike
import P.MixedShimuraVarieties.JacobiForms.ArithmeticActionIdentity
import P.MixedShimuraVarieties.JacobiForms.SatOneMulVec

set_option autoImplicit false
namespace MixedShimura.C
open PureShimura

theorem mvPolynomialEmb (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) (traceMemSpan : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (argumentInProof_399 : InfinitePlaceSubmoduleCondition) (emb : MinpolyIdentityFinrankCondition) (dom : IsAlgClosedDenCondition) (aut : SubfieldCountableCondition) (iffClosedForms : ClosedFormsCondition) (grp : AddSubgroupMatrixCondition)
    (valFderiv : AddSubgroupMatrixCondition_3) (argumentInProof_465 : InfinitePlaceClosedCondition) (mod : ModelSubmoduleSubmoduleCondition) (alg : MatrixOptCondition) (aevalLeMul : SubgroupZModSubmoduleCondition_2) (submoduleEqAdjoin : ClosedConditionFormsCondition_3) (S : EvenAevalIdentityValuationData) (ackGt : EqvConditionBallConditionCondition S) (zp : ZilberPink) :
    SubgroupPtsCondition ∧ CardDimCondition ∧ SubgroupPtsCondition_4 :=
  have t := mvPolynomialInProof_2.ringHomDFunLike a x.lv y.pd traceMemSpan l1 argumentInProof_399 emb dom aut iffClosedForms grp valFderiv argumentInProof_465 (EvalPderivCondition.satOneMulVec a x y traceMemSpan) aevalLeMul submoduleEqAdjoin fEqFinrank.eqvCondition_2 mod alg ⟨S, ackGt⟩
  ⟨t, fEqFinrank.arithmeticActionIdentity_3.1 zp, fEqFinrank.arithmeticActionIdentity_3.2 fEqFinrank.eqvCondition_2 t⟩

end MixedShimura.C
