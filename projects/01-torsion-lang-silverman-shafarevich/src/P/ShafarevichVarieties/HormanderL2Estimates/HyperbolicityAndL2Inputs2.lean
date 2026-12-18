import P.ShafarevichVarieties.HormanderL2Estimates.ToLexIdentity
import P.ShafarevichVarieties.AffinePatches.ValuationSubringMatrixCondition
import P.ShafarevichVarieties.HormanderL2Estimates.SmoothProjectiveModel
import P.ShafarevichVarieties.HormanderL2Estimates.HyperbolicityAndL2InputsSmooth
import P.ShafarevichVarieties.HormanderL2Estimates.ViscosityLeviFormBound
import P.ShafarevichVarieties.HormanderL2Estimates.SubMeanValueOffHypersurface
import P.ShafarevichVarieties.HormanderL2Estimates.DbarEstimateOnCover
import P.ShafarevichVarieties.HormanderL2Estimates.NormalFamilyOnCover
import P.ShafarevichVarieties.HormanderL2Estimates.NonzeroWeightedL2Function
import P.ShafarevichVarieties.HormanderL2Estimates.PolynomialVanishingOnWeightZeros
import P.ShafarevichVarieties.HormanderL2Estimates.ExistsCoverParametrizingPoints
import P.ShafarevichVarieties.HormanderL2Estimates.StarIdentityFactorialBoundMap
import P.ShafarevichVarieties.PeriodMaps.ProjectiveVarietiesLemmas
import P.TranscendenceValuations.DerivativeValuationBounds.GeneralType

open Arithmetic.Hyperbolic

namespace ProjectiveVarieties

theorem resolveProjectiveVarieties_2 : ResolveHyperbolicityAndL2InputsData where
  resolve := exists_smooth_affine_charts
  projectiveVarieties_6 := hyperbolicityAndL2InputsSmooth
  le_leviForm_of_isLocalMax_sub := le_leviForm_of_isLocalMax_sub
  sub_mean_value_le_integral := sub_mean_value_le_integral
  weighted_L2_dbar_estimate := weighted_L2_dbar_estimate
  exists_subseq_tendsto_holomorphic := exists_subseq_tendsto_holomorphic
  arithmeticInProof_45 := exists_holomorphic_L2_bounded
  exists_polynomial_of_weight_bound := exists_polynomial_of_weight_bound
  exists_cover_parametrizing_points := exists_cover_parametrizing_points
  hMap_152 := starIdentityFactorialBoundMap

theorem hyperbolicityAndL2Inputs : HyperbolicityAndL2Inputs :=
  have z := SmoothHypersurfaces.explicitBounds_15
  have s := filterInProof_2
  have psImpl := s.birationalInProof_8 z.birationalInProof_4
  have smImpl := s.arithmeticHyperbolic psImpl
  ⟨z, psImpl, s.birationalInProof_20, s.birationalInProof_14 z.birationalInProof_4 z.birationalInProof smImpl (s.birationalInProof_44 z.birationalInProof_4 (s.birationalInProof_30 z.birationalInProof_4
    (s.birationalInProof_19 z.birationalInProof_4 s.birationalInProof_37) (s.birationalInProof_16 z.birationalInProof smImpl))), s.existsElimMulComm z.birationalInProof_4,
    s.pointwise z.birationalInProof z.openPartialHomeomorphEqTarget, s.birationalInProof_6 z.birationalInProof z.openPartialHomeomorphEqTarget,
    SmoothHypersurfaces.framesData.submonoidCondition_2 z.openPartialHomeomorphEqTarget z.birationalInProof z.birationalInProof_2 z.birationalInProof_7 SmoothHypersurfaces.domProjectiveVarieties.smoothHypersurfaces⟩

theorem uniformBoundsTop : UniformBoundsValuationIffUniformData :=
  ⟨UniformBounds.Top.uniformBounds_5, UniformBounds.Top.uniformBounds_15, UniformBounds.Top.uniformBounds_6, UniformBounds.Top.uniformBounds_11, UniformBounds.Top.uniformBounds_12, UniformBounds.Top.uniformBounds_24,
    UniformBounds.Top.uniformBounds_8, UniformBounds.Top.uniformBounds_16, UniformBounds.Top.uniformBounds_47, UniformBounds.Top.uniformBounds_77, UniformBounds.Top.uniformBoundsSubmodule⟩

theorem idealSheafData_3 : CharZeroValuationSubringCondition_4 ∧ CharZeroIdealCondition_5 := ringsPatchesResolve toLexIdentity uniformBoundsTop valuationSubringMatrixCondition hvImpl hyperbolicityAndL2Inputs resolveProjectiveVarieties_2

theorem projectiveVarieties_14 : CharZeroIdealCondition_5 := idealSheafData_3.2

end ProjectiveVarieties
