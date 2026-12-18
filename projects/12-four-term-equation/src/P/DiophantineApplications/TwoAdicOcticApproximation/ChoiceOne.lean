import P.DiophantineApplications.TwoAdicResidueFields.Spec

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.ValuationComplexes Arithmetic.PadicValuationGraphs

def UnivGcdCondition_22 : Prop := ∀ c : Fin 4 → ℤ, (∀ i, c i ≠ 0) →
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ ∑ i, c i * y i ^ 8 = 0 ∧ (∀ i, y i ≠ 0) ∧
    ∀ i j, i ≠ j → c i * y i ^ 8 + c j * y j ^ 8 ≠ 0}.Finite

def ForAllDataInProof (P : ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) → K → Prop) :
    Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (la : K), ‖(2 : K)‖ = 1 / 2 → P K F D a la

def ForAllDataBoxConditionCondition : Prop := ForAllDataInProof fun K F _ _ _ D a _ => PairSpaceCondition D → IsCurveFunctionField K F → SubringOrderExponentTestData D → FourTermEighthPowers.EighthPowerSolution D a → IsExceptionalEighthPowers (signedEighthPowers a)
def PadicAlgClCharZeroCondition : Prop := AbsoluteValueCastCondition fun p _ F _ _ D => p = 2 → PairSpaceCondition D ∧ IsCurveFunctionField (PadicAlgCl p) F ∧ SubringOrderExponentTestData D
def ComplexCarrier : Prop := ∀ (R : Type) [Field R] [CharZero R],
  {u : Fin 4 → ℚ | u 0 = 1 ∧ (∀ i, u i ≠ 0) ∧ IsExceptionalEighthPowers fun i => (u i : R)}.Finite

def ForAllDataTranscendentalCondition : Prop := ForAllDataInProof fun K F _ _ _ _ a _ => IsCurveFunctionField K F → Transcendental K (a 1) → Spec K (a 1)
def OverPadicAlgClCondition : Prop := Over fun p _ F _ _ D => p = 2 → ∀ l (A : GenIndexLocRedData l D), A.AtTopMeasureCondition → PairSpaceCondition D →
  IsCurveFunctionField (PadicAlgCl p) F → SubringOrderExponentTestData D
def ForAllDataIndepConditionCondition : Prop := ForAllDataInProof fun _ _ _ _ _ D a la => SubringOrderExponentTestData D → IndepCondition D a la → SubReadSurjReadData D a la
def ExistsNormalizedPairingTuple : Prop := ForAllDataInProof fun K F _ _ _ D a ζ => ζ ^ 8 = -1 → PairSpaceCondition D → IsCurveFunctionField K F → SubringOrderExponentTestData D → FourTermEighthPowers.EighthPowerSolution D a →
  ∃ i la, let b := FourTermEighthPowers.pairingTuple (algebraMap K F ζ) i a; let b' := fun j => b j / b 3
    IndepCondition D b' la ∧ (FilterCondition K b' ∨ DifferencesLtOne K b' ∧ AtTopHQCondition K b')
def One : Prop := ForAllDataInProof fun K _ _ _ _ D a la => IntermediateFieldValMaskMaskData D a la → FilterCondition K a ∨ DifferencesLtOne K a → ¬ DifferencesLeTwoPowNegQuarter K a → ForAllDataSubmoduleCondition K a
def ForAllDataFlatCondition : Prop := ForAllDataInProof fun K F _ _ _ D a la => IntermediateFieldValMaskMaskData D a la → ∀ (v j k k' : K) (m : ℝ), 0 < m → ‖v‖ < 1 → ‖j‖ ≤ ‖v‖ →
  LtImpl K (a 1) (siImpl a ^ 2 + algebraMap K F j * siImpl a - (algebraMap K F v * (1 + a 1)) ^ 2) (‖v‖ ^ 2) →
  LtImpl K (a 1) (indepConditionFlow a ^ 2 + algebraMap K F j * indepConditionFlow a * a 1 - (algebraMap K F v * (1 + a 1)) ^ 2) (‖v‖ ^ 2) →
  Le K (a 1) (scaledWronskian D a la 0 1 - algebraMap K F k * a 0 * a 1) m → Le K (a 1) (scaledWronskian D a la 2 3 - algebraMap K F k' * a 2) m →
  v ≠ 0 → ∃ c : K, Le K (a 1) (scaledWronskian D a la 0 2 - algebraMap K F c * a 0 * a 2) (m / ‖v‖)
def KeepKeepData : Prop := ForAllDataInProof fun K _ _ _ _ D a la => IntermediateFieldValMaskMaskData D a la → ForAllDataSubmoduleCondition K a →
  PrimeAlgebraicNumbersPadicAlgClMul D a la ∧ IsApproximateQuadraticRelation K (a 1) (a 0) (a 1) (a 2) (twoPowNeg (1 / 2))
def SubIffFamCondition_2 : Prop := ForAllDataInProof fun K _ _ _ _ D a la => IntermediateFieldValMaskMaskData D a la → AtTopHQCondition K a → ¬ DifferencesLeTwoPowNegQuarter K a
def SubDegLowFlagData : Prop := ForAllDataInProof fun K _ _ _ _ D a la => IntermediateFieldValMaskMaskData D a la → PrimeAlgebraicNumbersPadicAlgClMul D a la → CondSuccCondition K a (twoPowNeg (1 / 2)) →
  ∃ r < twoPowNeg (1 / 2), CondSuccCondition K a r
def CharZeroIntermediateFieldCondition_2 : Prop := ForAllDataInProof fun K _ _ _ _ D a la => IntermediateFieldValMaskMaskData D a la → PrimeAlgebraicNumbersPadicAlgClMul D a la → ∀ r < twoPowNeg (1 / 2), CondSuccCondition K a r →
  CondSuccCondition K a (twoPowNeg (7 / 4))
def LatticeIndexCardCarrierCoordinate : Prop := ForAllDataInProof fun K _ _ _ _ D a la => IntermediateFieldValMaskMaskData D a la → PrimeAlgebraicNumbersPadicAlgClMul D a la → CondSuccCondition K a (twoPowNeg (7 / 4)) → IsExceptionalEighthPowers (signedEighthPowers a)

def LevelSevenModelCondition : Prop := ForAllDataTranscendentalCondition → OverBaseCondition → LevelSeven.SubmoduleConditionDetCondition → OverPadicAlgClCondition
def ModelInterConditionCondition : Prop := PrimePadicAlgClCondition → ModelInProof → OverValuationConditionCondition → OverMaxConditionCondition_2 → OverMaxConditionCondition → OverPadicAlgClCondition → PadicAlgClCharZeroCondition
def InterCondition : Prop := FourTermEighthPowers.ValuationSubmonoidCondition → FourTermEighthPowers.Choice → FourTermEighthPowers.ForAllDataValCondition → FourTermEighthPowers.FrameGenusCondition → FourTermEighthPowers.PermCondition → FourTermEighthPowers.SubWordMatrixWordData → ExistsNormalizedPairingTuple
def ArithmeticLevelSevenCondition_2 : Prop := ForAllDataFlatCondition → KeepKeepData
def ProConditionAvoidsCentersCondition_2 : Prop := ForAllDataFlatCondition → SubIffFamCondition_2
def OneCondition_3 : Prop := ForAllDataTranscendentalCondition → ForAllDataIndepConditionCondition → ExistsNormalizedPairingTuple → One → KeepKeepData → SubIffFamCondition_2 → SubDegLowFlagData → CharZeroIntermediateFieldCondition_2 → LatticeIndexCardCarrierCoordinate → ForAllDataBoxConditionCondition
def ComplexCarrierCondition : Prop := MvPolynomialPolynomialConstBallData → PadicAlgClCharZeroCondition → FourTermEighthPowers.FrameGenusCondition → FourTermEighthPowers.CharZeroDerivationCondition_12 → ForAllDataBoxConditionCondition → ComplexCarrier → UnivGcdCondition_22

theorem arithmeticInProof_235 (r : FourTermEighthPowers.ValuationSubmonoidCondition) (c : FourTermEighthPowers.Choice) (t : FourTermEighthPowers.ForAllDataValCondition) (w : FourTermEighthPowers.FrameGenusCondition) (p : FourTermEighthPowers.PermCondition)
    (y : FourTermEighthPowers.SubWordMatrixWordData) (h1 : ForAllDataTranscendentalCondition) (h2 : ForAllDataIndepConditionCondition) (h3 : InterCondition) (h4 : One) (h5 : ForAllDataFlatCondition) (h6Impl : ArithmeticLevelSevenCondition_2)
    (h7 : ProConditionAvoidsCentersCondition_2) (h8Impl : SubDegLowFlagData) (h9Impl : CharZeroIntermediateFieldCondition_2) (h10Impl : LatticeIndexCardCarrierCoordinate) (h11Impl : OneCondition_3) : ForAllDataBoxConditionCondition :=
  h11Impl h1 h2 (h3 r c t w p y) h4 (h6Impl h5) (h7 h5) h8Impl h9Impl h10Impl

end Arithmetic.TwoAdicEighthPowers
