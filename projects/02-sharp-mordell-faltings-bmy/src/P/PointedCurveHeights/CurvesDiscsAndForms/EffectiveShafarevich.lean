import P.PointedCurveHeights.CurvesDiscsAndForms.PlaneGenus
import P.PointedCurveHeights.CurvesAndFunctionFields.CurveFunctionFieldFacts

namespace Arithmetic.SmoothCurve
open AckermannBounds.NatAddToCompTheory_2

theorem effectiveShafarevich : SmallModel fun b => ack 28 (b + 5) := twoGood_2 curve_function_field_facts fun _ d two => arithmeticAck two d

theorem shafarevich_finiteness : NumberFieldHeightOneSpectrum_32 := twoClasses curve_function_field_facts arithmeticInProof_234

theorem planeGenus : PlaneGenus := andCongrRightTop curve_function_field_facts

end Arithmetic.SmoothCurve
