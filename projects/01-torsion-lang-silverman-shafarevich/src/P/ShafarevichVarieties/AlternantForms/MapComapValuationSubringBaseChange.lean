import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.AlternantForms.MapComapEqAndBaseChange

set_option autoImplicit false
namespace ProjectiveVarieties

theorem map_comap_valuationSubring_baseChange : IdealAlgebraMapCondition → ValuationSubringIdealCondition_2 := fun _ _ K L _ _ _ O O' f I h => AbsNormPosOfNonZeroDivisorsExistsTheory.map_comap_eq_and_baseChange (algebraMap K L) O O' f I h

end ProjectiveVarieties
