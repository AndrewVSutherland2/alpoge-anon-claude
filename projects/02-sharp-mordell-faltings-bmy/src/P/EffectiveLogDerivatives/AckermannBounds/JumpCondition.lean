module
public import P.EffectiveLogDerivatives.AckermannBounds.HeightBoundSteps

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

def ackInProof_4 (b : ℕ) : ℕ := ack (4 * b + 21) (b + 5)

def ValuationConditionLocalCondition (A : ℕ → ℕ) : Prop :=
  IsGrowthFunction A ∧ HoldsAbove A HeightBoundSteps ∧ HoldsAbove A LocalImpl ∧ HoldsAbove A fun G => CharZeroCondition_6 G fun _ => True

def JumpCondition (k : ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ A : ℕ → ℕ, ValuationConditionLocalCondition A → HoldsAbove (jump^[k] A) P

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
