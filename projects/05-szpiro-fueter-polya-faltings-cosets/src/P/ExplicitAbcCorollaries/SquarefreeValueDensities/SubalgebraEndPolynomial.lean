module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.PowerSavingExponent

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial

theorem subalgebraEndPolynomial : ProductOfShiftsEvalEq := by
  intro f S m
  simp [productOfShifts, Polynomial.eval_prod, Polynomial.eval_comp]

end Arithmetic.PolynomialAbcCorollaries
