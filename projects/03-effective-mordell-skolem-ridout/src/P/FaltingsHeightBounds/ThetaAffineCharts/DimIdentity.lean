import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeights3
import P.FaltingsHeightBounds.ThetaAffineCharts.ValuePosHquotCIdentity
import P.FaltingsHeightBounds.ThetaAffineCharts.HquotCIdentity
import P.EffectiveAbelianVarieties.CoordinateChartHeights.ExistsAbelianVarietyDimEq

namespace Arithmetic.AbelianHeights

theorem hcoordHcoeff_16 (hD : DerivThetaRatioIsPolynomial)
    (hT : ChartAlgebraTrdegLe) (hG : LocalCoordsGenerateMaximalIdeal) (hJImpl : ChartJetsMatchAnalytic)
    (hK : AnalyticDivisibilityDescendsToChart) (hO : RegularAtPointOfAnalyticDivisibility)
    (evenIffTwoDvd_2 : ArithmeticAbelianHeightsCondition_50) (evenIffTwoDvd : ArithmeticAbelianHeightsCondition_40) :
    ThetaModelHeightLeLogDiscr ∧ ExistsRegularThetaModelRealHeight :=
  ⟨hcoordHcoeff_11, valuePosHquotCIdentity hD hT hG hJImpl hK hO evenIffTwoDvd_2 evenIffTwoDvd⟩

theorem hcoordHcoeff_19 (hD : DerivThetaRatioIsPolynomial)
    (hT : ChartAlgebraTrdegLe) (hG : LocalCoordsGenerateMaximalIdeal) (hJImpl : ChartJetsMatchAnalytic)
    (hK : AnalyticDivisibilityDescendsToChart) (hO : RegularAtPointOfAnalyticDivisibility)
    (evenIffTwoDvd_2 : ArithmeticAbelianHeightsCondition_50) (evenIffTwoDvd : ArithmeticAbelianHeightsCondition_40) :
    TopFormHeightLeLogDiscr ∧ ExistsRegularThetaModelRealHeight :=
  ⟨hcoordHcoeff_7, valuePosHquotCIdentity hD hT hG hJImpl hK hO evenIffTwoDvd_2 evenIffTwoDvd⟩

theorem hcoordHcoeff_14 (hD : DerivThetaRatioIsPolynomial)
    (hT : ChartAlgebraTrdegLe) (hG : LocalCoordsGenerateMaximalIdeal) (hJImpl : ChartJetsMatchAnalytic)
    (hK : AnalyticDivisibilityDescendsToChart) (hO : RegularAtPointOfAnalyticDivisibility)
    (evenIffTwoDvd_2 : ArithmeticAbelianHeightsCondition_50) (evenIffTwoDvd : ArithmeticAbelianHeightsCondition_40)
    (hS : ArithmeticAbelianHeightsCondition_72) : IntermediateFieldAlgebraicClosure_11 ∧ IntermediateFieldAlgebraicClosure_7 ∧ IntermediateFieldAlgebraicClosure_6 :=
  ⟨hcoordHcoeff_12, valuePosHquotCIdentity_3 hD hT hG hJImpl hK hO evenIffTwoDvd_2 evenIffTwoDvd hS,
    valuePosHquotCIdentity_2 hD hT hG hJImpl hK hO evenIffTwoDvd_2 evenIffTwoDvd hS⟩


theorem hquotCIdentity_12 : ThetaModelHeightLeLogDiscr ∧ ExistsRegularThetaModelRealHeight :=
  ⟨hcoordHcoeff_11, hquotCIdentity_5⟩

theorem hquotCIdentity_10 : TopFormHeightLeLogDiscr ∧ ExistsRegularThetaModelRealHeight :=
  ⟨hcoordHcoeff_7, hquotCIdentity_5⟩

theorem hquotCIdentity_8 :
    IntermediateFieldAlgebraicClosure_11 ∧ IntermediateFieldAlgebraicClosure_7 ∧ IntermediateFieldAlgebraicClosure_6 :=
  ⟨hcoordHcoeff_12, hquotCIdentity_2, hquotCIdentity_4⟩


open Module NumberField IsDedekindDomain in
theorem dimIdentity_19 (g : ℕ) :
    ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (A : AbelianVariety K)
      (S : Finset (HeightOneSpectrum (𝓞 K))),
      A.dim = g ∧ A.MatrixDimCondition_2 ∧ ∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w := by
  obtain ⟨K, hK, A, σ, Ω, S, hd, mvPowerSeriesPderiv, hT, hS⟩ := ExplicitAbelianVarieties.exists_abelianVariety_dim_eq g
  exact ⟨K, hK, A, S, hd, ⟨σ, Ω, mvPowerSeriesPderiv, hT⟩, hS⟩

end Arithmetic.AbelianHeights
