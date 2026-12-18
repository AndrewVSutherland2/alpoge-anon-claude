module
public import P.EffectiveHeightBounds.SkolemAndPositivity.HCompComputableGt
public import P.EffectiveHeightBounds.SkolemAndPositivity.ReduceDIteFindSpec
public import P.EffectiveHeightBounds.SkolemAndPositivity.IsIntegralConditionMono2
public import P.EffectiveHeightBounds.SkolemAndPositivity.IsIntegralConditionMono
public import P.EffectiveHeightBounds.SkolemAndPositivity.MulCommMapMul
public import P.EffectiveHeightBounds.SkolemAndPositivity.ExpPolySumVanishing
public import P.EffectiveHeightBounds.SkolemAndPositivity.OneBoundNormEmbeddingEq
public import P.EffectiveHeightBounds.SkolemAndPositivity.HcoeffHlead
public import P.EffectiveHeightBounds.SkolemAndPositivity.HRootHlast
public import P.EffectiveHeightBounds.SkolemAndPositivity.RecSeqLast
public import P.EffectiveHeightBounds.SkolemAndPositivity.PrimrecGtOfEq
public import P.EffectiveHeightBounds.SkolemAndPositivity.RecSeqIterateSuccApply
public import P.EffectiveHeightBounds.SkolemAndPositivity.RevRevMonic
public import P.EffectiveHeightBounds.SkolemAndPositivity.SkolemBoundOfZerosPeriodic
public import P.EffectiveHeightBounds.SkolemAndPositivity.ExpPolySumEqZeroOfLateZero
public import P.EffectiveHeightBounds.SkolemAndPositivity.ComputableComputableGt
public import P.EffectiveHeightBounds.SkolemAndPositivity.HboundUnfold
public import P.EffectiveHeightBounds.SkolemAndPositivity.HlastRev
public import P.EffectiveHeightBounds.SkolemAndPositivity.FactorialPosRecSeq
public import P.EffectiveHeightBounds.SkolemAndPositivity.Computable

@[expose] public section

namespace Arithmetic.Roth.Subspace

theorem hRootHcardCard_2 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ComputableConditionSkolemZeros A C :=
  hRootInProof_2 eq_zero_of_expPolySum_eq_zero mulCommMapMul recSeqLast revRevMonic
    hcardCard_6 hRootHlast hcoeffHlead oneBoundNormEmbeddingEq
    hkillLin expPolySum_eq_zero_of_late_zero hlastRev recSeqIterateSuccApply
    factorialPosRecSeq A C

theorem hRootHcardCard (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ComputableConditionSkolemBound A C :=
  hRootInProof eq_zero_of_expPolySum_eq_zero mulCommMapMul recSeqLast revRevMonic
    hcardCard_6 hRootHlast hcoeffHlead oneBoundNormEmbeddingEq
    hkillLin expPolySum_eq_zero_of_late_zero hlastRev recSeqIterateSuccApply
    factorialPosRecSeq
    skolemBound_of_skolemZerosPeriodic A C

theorem hcardCardHkillLin_2 : ComputableSkolemBoundOfSteps :=
  hCompComputableGt eq_zero_of_expPolySum_eq_zero mulCommMapMul recSeqLast revRevMonic
    hcardCard_6 hRootHlast hcoeffHlead oneBoundNormEmbeddingEq
    hkillLin expPolySum_eq_zero_of_late_zero hlastRev recSeqIterateSuccApply
    factorialPosRecSeq
    skolemBound_of_skolemZerosPeriodic computableComputableGt

theorem hcardCardHkillLin_3 : SkolemDecidableCondition :=
  hRootHComp eq_zero_of_expPolySum_eq_zero mulCommMapMul recSeqLast revRevMonic
    hcardCard_6 hRootHlast hcoeffHlead oneBoundNormEmbeddingEq
    hkillLin expPolySum_eq_zero_of_late_zero hlastRev recSeqIterateSuccApply
    factorialPosRecSeq
    skolemBound_of_skolemZerosPeriodic computableComputableGt primrecGtOfEq
    hboundUnfold

theorem hcardCardHkillLin : SkolemZeroSetCondition :=
  hCompComputableGt_2 eq_zero_of_expPolySum_eq_zero mulCommMapMul recSeqLast revRevMonic
    hcardCard_6 hRootHlast hcoeffHlead oneBoundNormEmbeddingEq
    hkillLin expPolySum_eq_zero_of_late_zero hlastRev recSeqIterateSuccApply
    factorialPosRecSeq
    computableComputableGt primrecGtOfEq computableInProof_18

theorem exists_skolemBound : SkolemBoundCondition := reduceDIteFindSpec

end Arithmetic.Roth.Subspace
