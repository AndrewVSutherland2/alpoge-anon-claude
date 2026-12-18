import P.ArtinLFunctions.ArtinHolomorphy.TransferCharacter
import P.ClassFieldTheory.IdealLSeries.DeductionMap
import P.ArtinLFunctions.GaloisRepresentations.RegularizedArtinGRH
import P.ArtinLFunctions.ArtinHolomorphy.ModulusCondition

namespace ClassFieldTheory.mvPolynomialMatrix

theorem rayClassGRH_of_erh (h : ArtinLSeries.NumberFieldDifferentiableCondition_3) : ArtinLSeries.NumberFieldCondition_25 :=
  fun K _ _ c => ClassFieldTheory.deductionMap h K (deductionInProof_5 c)

end ClassFieldTheory.mvPolynomialMatrix
