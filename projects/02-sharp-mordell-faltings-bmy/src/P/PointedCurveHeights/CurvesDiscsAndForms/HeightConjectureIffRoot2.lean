import P.PointedCurveHeights.CurvesDiscsAndForms.GcdCondition
import P.PointedCurveHeights.FamilyHeightBounds.ArithmeticSmoothCurve
import P.PointedCurveHeights.CurvesDiscsAndForms.FinitePlaceInfinitePlace

namespace Arithmetic.SmoothCurve

theorem rootInProof : HyperbolicUniformPointsCondition := posExistsNatOneDivLt curve_function_field_facts topFilter_3

theorem szpiroCountTopFilter_2 : ArithmeticSmoothCurveCondition_13 := (sumMemSubmodule_3 curve_function_field_facts topFilter_3 submoduleSubfieldTop).1

theorem szpiroCountTopFilter : GcdCondition_6 := (sumMemSubmodule_3 curve_function_field_facts topFilter_3 submoduleSubfieldTop).2

theorem separableCondition : SeparableCondition := (separableCondition_4 curve_function_field_facts topFilter_3).1

theorem heightConjectureIffRoot_2 : IntermediateFieldAlgebraicClosure ∧ NumberFieldPairCondition_8 := posRedGrpProper curve_function_field_facts topFilter_3

end Arithmetic.SmoothCurve
