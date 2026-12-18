import P.PureShimuraVarieties.ChebotarevInputs.H2NegNeZero
import P.ClassFieldTheory.ExplicitFormulaBounds.LeReflHabCard
import P.PureShimuraVarieties.ChebotarevInputs.DeductionOrderReductionHypotheses

theorem ContinuousOnLogInductionOnPrimesTheory.oneHalfPosDifferentiableOn (H : ClassFieldTheory.OrderReductionHypotheses) : DedekindZetaIsArithFrobAtTheory.KeepCondition := ⟨⟨1 / 2, one_half_pos, fun K _ _ =>
  let ⟨Z, a, b, c⟩ := H.extendedRiemannHypothesis K
  ⟨Z, a.differentiableOn, b, fun s h z => by have := c s (by linarith) z; linarith⟩⟩, ContinuousOnLogInductionOnPrimesTheory.h2NegNeZero (ClassFieldTheory.leReflHabCard H)⟩
theorem ContinuousOnLogInductionOnPrimesTheory.both : DedekindZetaIsArithFrobAtTheory.KeepCondition := ContinuousOnLogInductionOnPrimesTheory.oneHalfPosDifferentiableOn ClassFieldTheory.mvPolynomialMatrix.deductionOrderReductionHypotheses
