import Mathlib
import P.ClassFieldTheory.LSeriesContinuation.OrderReductionHypotheses
import P.ClassFieldTheory.RiemannHypothesisReductions.SchemeSetting

namespace ClassFieldTheory

theorem schemeSetting_6 (h : NumberFieldDifferentiableCondition_3) : NeZeroDirichletCharacterCondition :=
  CyclotomicZetaFactorization.schemeSetting_6 h

theorem orderReductionHypotheses_3 (h : NumberFieldDifferentiableCondition_3) : OrderReductionHypotheses :=
  orderReductionHypotheses_2 (schemeSetting_6 h) h

end ClassFieldTheory
