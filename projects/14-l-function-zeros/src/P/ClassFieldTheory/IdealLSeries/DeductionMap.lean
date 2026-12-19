import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.IdealLSeries.ExistsNumberField
import P.ClassFieldTheory.IdealLSeries.DifferentiableAnalyticOnNhd

namespace ClassFieldTheory

theorem deductionMap : NumberFieldDifferentiableCondition_3 → NumberFieldCondition_25 := by
  intro hopenInProof K _ _ c
  obtain ⟨M, _, _, h⟩ := ClassFieldTheory.InfinitePlaceIsMaximalTheory.existsNumberField_10 c
  exact ClassFieldTheory.InfinitePlaceIsMaximalTheory.differentiableAnalyticOnNhd hopenInProof h

end ClassFieldTheory
