module
public import P.EffectiveLogDerivatives.AckermannBounds.HeightBoundSteps

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm

def ValuationConditionCardCondition (k : ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G : ℕ → ℕ, IsGrowthFunction G → CardCondition_16 G → HoldsAbove (jump^[k] G) P

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
