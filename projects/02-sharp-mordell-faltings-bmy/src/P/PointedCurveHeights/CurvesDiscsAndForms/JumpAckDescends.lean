import P.PointedCurveHeights.CurvesDiscsAndForms.ValuationConditionEffectiveForm
import P.PointedCurveHeights.CurvesDiscsAndForms.JumpLeAck
import P.PointedCurveHeights.CurvesDiscsAndForms.Descends

namespace Arithmetic.MilnorWood

theorem jumpAckDescends : AckCondition_5 :=
  MarkedCurves.jumpAck_3 MarkedCurves.valuationConditionEffectiveForm MarkedCurves.EqnLocallyOpensToBaseData.descendsImpl _ fun s =>
    (TupleHeightInequality.valuationConditionAck_2.jump_iterate_le_add 13 1 s).trans (MarkedCurves.jumpLeAck_3 s)

end Arithmetic.MilnorWood
