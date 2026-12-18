module

public import P.ResidueBoxFamilies.GaloisShiftParameters.HcomapMax
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.ProductApproximation.InitialFamilyExistence
public import P.ResidueBoxFamilies.ParameterRegimes.SideBoundMax
public import P.ResidueBoxFamilies.ParameterRegimes.AlgebraMapHlowerEq
public import P.ResidueBoxFamilies.OrderReduction.NeZeroMatrixCondition
public import P.EntropyEstimates.ScaleWindowEstimates.Filter
public import P.ResidueBoxFamilies.RampProfiles.ExistsCoefficientNetWithTransfer

@[expose] public section

noncomputable section

namespace ArtinLSeries

theorem hcomapMaxCutOutInWeight : ExistsProfileFamily :=
  RpowLeRpowOfExponentLeRpowOneTheory.hcomapMax coefficientNormLamNon
    (ProductFamilyEstimates.PermCondition.exists_profileFamily_approximant coefficientNormLamNon (CoefficientNets.hcomapLogIdentity (Filter.filter' coefficientNormLamNon) coefficientNormLamNon))
    (FilterExpCondition.algebraMapHlowerEq coefficientNormLamNon (BoxShearEstimates.shiftUncurry coefficientNormLamNon))
    (ProductFamilyEstimates.PostCarrier.sideBoundMax coefficientNormLamNon (CoefficientNets.hcomapLogIdentity (Filter.filter' coefficientNormLamNon) coefficientNormLamNon)
      (Filter.filter' coefficientNormLamNon))

end ArtinLSeries
