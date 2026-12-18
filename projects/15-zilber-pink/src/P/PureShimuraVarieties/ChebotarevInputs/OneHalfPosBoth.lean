import P.PureShimuraVarieties.ChebotarevInputs.AbsNormSpanNatCastEqPow
import P.ClassFieldTheory.ExplicitFormulaBounds.LeReflHabCard
import P.PureShimuraVarieties.ChebotarevInputs.DeductionOrderReductionHypotheses

theorem ContinuousOnLogInductionOnPrimesTheory.oneHalfPosDifferentiableOn (H : ClassFieldTheory.OrderReductionHypotheses) : DedekindZetaIsArithFrobAtTheory.AnalyticInputs := ⟨⟨1 / 2, one_half_pos, fun K _ _ =>
  let ⟨Z, a, b, c⟩ := H.extendedRiemannHypothesis K
  ⟨Z, a.differentiableOn, b, fun s h z => by have := c s (by linarith) z; linarith⟩⟩, ContinuousOnLogInductionOnPrimesTheory.chebotarevBound24_of_primeEstimate (ClassFieldTheory.leReflHabCard H)⟩
theorem ContinuousOnLogInductionOnPrimesTheory.both : DedekindZetaIsArithFrobAtTheory.AnalyticInputs := ContinuousOnLogInductionOnPrimesTheory.oneHalfPosDifferentiableOn ClassFieldTheory.mvPolynomialMatrix.deductionOrderReductionHypotheses
