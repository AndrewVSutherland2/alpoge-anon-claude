module
public import P.EffectiveHeightBounds.ExponentialEquations.ExpLinearSmallSolutionOfSteps
public import P.EffectiveHeightBounds.ExponentialEquations.UnivLogHeight
public import P.EffectiveHeightBounds.ExponentialEquations.MulSupportFinitePlace
public import P.EffectiveHeightBounds.ExponentialEquations.FiniteEmptySubset
public import P.EffectiveHeightBounds.ExponentialEquations.HfiniteUniv
public import P.EffectiveHeightBounds.ExponentialEquations.UnfoldIMembership
public import P.EffectiveHeightBounds.ExponentialEquations.UnfoldProdIdentity
public import P.EffectiveHeightBounds.ExponentialEquations.IsEmptyOrNonemptyUniv
public import P.EffectiveHeightBounds.ExponentialEquations.MatrixHspan
public import P.EffectiveHeightBounds.ExponentialEquations.CofactorSum
public import P.EffectiveHeightBounds.ExponentialEquations.EmodLtAbsHy
public import P.EffectiveHeightBounds.ExponentialEquations.NatAbsAbsEqNatAbs
public import P.EffectiveHeightBounds.ExponentialEquations.HcardHIsub
public import P.EffectiveHeightBounds.ExponentialEquations.SubLeSimpleGraph
public import P.EffectiveHeightBounds.ExponentialEquations.HCElim
public import P.EffectiveHeightBounds.ExponentialEquations.HCHn
public import P.EffectiveHeightBounds.ExponentialEquations.ExpLinearSystem
public import P.EffectiveHeightBounds.ExponentialEquations.ComputableCondition
public import P.EffectiveHeightBounds.ExponentialEquations.PowGt
public import P.EffectiveHeightBounds.ExponentialEquations.UnfoldMulGt
public import P.EffectiveHeightBounds.ExponentialEquations.HunitLeftNeZeroOfMul
public import P.EffectiveHeightBounds.ExponentialEquations.ExpHdisj

@[expose] public section

namespace Arithmetic.Roth.Subspace

theorem hfiniteUnivUnfoldIMembership_2 : ComputableConditionCondition_7 :=
  expPolyZeroSet_cosets_of_steps univLogHeight mulSupportFinitePlace_3 finiteEmptySubset
    hfiniteUniv unfoldIMembership_2 unfoldProdIdentity
    isEmptyOrNonemptyUniv

theorem unfoldIMembership (A : ℕ → ℕ → ℕ) : ComputableConditionCondition_6 A :=
  subsumRatioHeight_of_steps A unfoldIMembership_2 (hunitLeftNeZeroOfMul A)
    (expHdisj A)

theorem matrixHspanUnfoldIMembership_2 (A : ℕ → ℕ) : ComputableConditionPrimeCondition A :=
  expLinear_smallSolution_of_steps A matrixHspan matrixVecConsInProof conjInProof_51
    natAbsAbsEqNatAbs unfoldIMembership_2 (hcardHIsub A) subLeSimpleGraph
    (hCElim A) (hCHn A)

theorem matrixHspanUnfoldIMembership_3 : ComputableConditionCondition_11 :=
  expLinear_exists_bound_of_steps matrixHspan matrixVecConsInProof conjInProof_51
    natAbsAbsEqNatAbs unfoldIMembership_2 hcardHIsub subLeSimpleGraph
    hCElim hCHn

theorem matrixHspanUnfoldIMembership : ExpLinearDecidableOfRadicalBound :=
  expLinear_decidable_of_steps matrixHspan matrixVecConsInProof conjInProof_51
    natAbsAbsEqNatAbs unfoldIMembership_2 hcardHIsub subLeSimpleGraph
    hCElim hCHn computableBoundedDegree computableCondition_37

theorem hfiniteUnivUnfoldIMembership : ComputableConditionCondition_10 :=
  gamMvPolynomial univLogHeight mulSupportFinitePlace_3 finiteEmptySubset
    hfiniteUniv unfoldIMembership_2 unfoldProdIdentity
    isEmptyOrNonemptyUniv powGt_67 unfoldMulGt

end Arithmetic.Roth.Subspace
