import P.BombieriLangHeights.GeneralTypeModels.RootIff
import P.TranscendenceValuations.UncountableBaseFields.AdjoinRegularRatiosEqTop

namespace Arithmetic.ProjectiveHeights

theorem birationalGtAck : BirationalImpl fun n => ack 9 (n + 1) := fun n => UniformPoints.Top.adjoin_regular_ratios_eq_top n _ le_rfl

theorem general : General := (hyperbolicGtAck birationalGtAck).1.1

theorem special : Special := (hyperbolicGtAck birationalGtAck).1.2.1

theorem hyperbolic : Hyperbolic := (hyperbolicGtAck birationalGtAck).1.2.2.1

theorem rangeConditionImage : ToGrpAlgebraicCondition := (hyperbolicGtAck birationalGtAck).1.2.2.2

end Arithmetic.ProjectiveHeights
