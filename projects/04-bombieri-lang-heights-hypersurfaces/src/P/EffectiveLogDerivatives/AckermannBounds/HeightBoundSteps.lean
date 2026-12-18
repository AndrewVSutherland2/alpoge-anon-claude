module
public import P.EffectiveVojtaInequality.UltrafilterFrames.Local
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.ArithmeticEffectiveFormCondition
public import P.EffectiveVojtaInequality.HeightBounds.PderivCondition

@[expose] public section

namespace Arithmetic.V.EffectiveLogDerivatives
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.HeightBounds TopologicalSpaceENNRealCondition HeightTransferImpl mvPolynomialMatrix

structure HeightBoundSteps (G : ℕ → ℕ) : Prop where
  existsLift : SectionsConesFramesSeparatesData G
  all : ArithmeticAllDegreesFormCondition_8 G
  powGt_10 : MvPolynomialCardCondition_26 G
  logJacobian_placeSum_le : PairCardCondition G
  smallRelation_of_largeProximity : ModelIdealCondition_2 G
  product : ModelProximityRelations.IdealMvPolynomialCondition_22 G fun _ => True
  next : NumberFieldCardCondition_2 G
  intermediateFieldAdjoin_5 : Field.CharZeroMvPolynomialCondition_17 G
  hXEqZero : MvPolynomialCardCondition_12 G
  mul_logHeight_le_logHeight_aeval : MvPolynomialCardCondition_20 G
  maximalIdealEqLog : SystemLeadCondition_4 G
  mvPolynomialInProof_49 : SystemLeadCondition G
  encardInProof : PairHeightBounds.NumberFieldPolynomialCondition G
  lang : PairHeightBounds.PairAlgebraicIndependentCondition_4 G (atSum G)

def ArithmeticCondition_69 (G : ℕ → ℕ) : Prop := ∀ d, IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_16 d (fun n => G (n + d)) fun n => G (n + d)

structure LogDerivativeSteps (G : ℕ → ℕ) : Prop where
  weak : HeightBoundSteps G
  valuationConditionIff : LocalImpl G
  adjoin : ValuationCondition G → ChainLiftValidData (jump^[2] G) (EtaleCoordinatesCardCondition G)
  free : CharZeroCondition_6 G fun _ => True
  pole : EtaleCoordinatesPrimesCondition G
  log_deriv_det_bound : LogJacobianBound G
  all : ArithmeticCondition_20 G
  powGt_10 : MvPolynomialCardCondition_24 G
  logJacobian_placeSum_le : PairCardCondition_2 G
  algebraicIndependentIdentity : ArithmeticCondition_69 G
  lang : PairHeightBounds.PairAlgebraicIndependentCondition_5 G G
  hcardToFinset : CharZeroAlgebraicIndependent G
  arithmeticInProof_35 : PolynomialCardCondition G
  coeToRingHomInProof : FamAlgOfSizeCondition_2 G
  transfer : FamValuationSubringCondition G
  kernel : NumberFieldMvPolynomialCondition_40 G
  relative : NumberFieldMvPolynomialCondition_41 G
  push : EtaleCoordinatesAlgebraicCondition G

def ackInProof (g : ℕ) : ℕ := ack 13 (g + 5)

def jumpAck : ℕ → ℕ := jump^[10] fun b => ack (4 * b + 21) (b + 5)

def ValuationLiftCondition : Prop := valuationInProof.SystemOrderReductionHypotheses → ∀ G G', Lift G G' → MvPolynomialCardCondition_24 G → SystemLeadCondition_4 G →
  SystemLeadCondition G → ArithmeticCondition_69 G'
def ValuationConditionAckCondition : Prop := ValuationCondition ackInProof ∧ Computable ackInProof ∧ ChainLiftValidData ackInProof HeightBoundSteps
def ValuationConditionJumpAckCondition : Prop := ValuationCondition jumpAck ∧ Computable jumpAck ∧ ChainLiftValidData jumpAck LogDerivativeSteps

end Arithmetic.V.EffectiveLogDerivatives
