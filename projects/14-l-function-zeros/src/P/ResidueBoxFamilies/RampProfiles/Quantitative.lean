module

public import P.GaloisPrimeEstimates.TentProfiles.RiemannHypothesis
public import P.GaloisPrimeEstimates.ArithmeticDegree.ArithDegree

@[expose] public section

noncomputable section

namespace ArtinLSeries

theorem coefficientNormLamNon : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition :=
  ZeroFreeHalfPlane.coefficientNormInProof_9 (ZeroFreeHalfPlane.lamNon
    (ZeroFreeHalfPlane.hCdefLeRfl (ZeroFreeHalfPlane.lamInProof_24 ZeroFreeHalfPlane.notNonemptyIffEqEmptySumEmpty)))

theorem quantitativeInProof_19 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : ZeroFreeHalfPlane.Field.GaloisPrimeEstimates.NeZeroMeasurableConditionCondition L :=
  ZeroFreeHalfPlane.Field.GaloisPrimeEstimates.coefficientNormInProof_9 (ZeroFreeHalfPlane.Field.GaloisPrimeEstimates.lamNon L
    (ZeroFreeHalfPlane.Field.GaloisPrimeEstimates.hCdefLeRfl
      (ZeroFreeHalfPlane.Field.GaloisPrimeEstimates.lamInProof_24 (ZeroFreeHalfPlane.Field.GaloisPrimeEstimates.notNonemptyIffEqEmptySumEmpty L))))

end ArtinLSeries
