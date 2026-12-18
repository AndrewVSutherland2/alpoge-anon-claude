module
public import P.FaltingsHeightBounds.HeightConjectureDefs.NumberFieldHeightCondition
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ThetaFormsFinrankLe

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

def ArithmeticAbelianHeightsCondition_172 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), ThetaFieldAeConstantInBase g M hM → BaseAlgClosedInThetaField g M hM

end Arithmetic.AbelianHeights
