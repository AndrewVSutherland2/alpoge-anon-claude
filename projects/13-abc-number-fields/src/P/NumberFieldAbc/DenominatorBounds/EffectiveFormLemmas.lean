import P.NumberFieldAbc.DenominatorBounds.IterateIterateSuccApply
import P.NumberFieldAbc.DenominatorBounds.Sized
import P.NumberFieldAbc.DenominatorBounds.System
import P.NumberFieldAbc.DenominatorBounds.ModelIdealCondition

section

namespace Arithmetic.V.EffectiveForm
variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem HoldsAbove.at {i : ℕ} (h : HoldsAbove G^[99 ^ i] P) (hG : IsGrowthFunction G) (j : ℕ) (hij : i ≤ j := by norm_num) :
    P G^[99 ^ j] :=
  h _ (hG.factorialBound_2 hij)

theorem HoldsAbove.next {i : ℕ} (h : HoldsAbove G^[99 ^ i] P) (hG : IsGrowthFunction G) (hi : i ≤ 99 := by norm_num) :
    HoldsAbove (jump G)^[99 ^ 0] P := fun _ h' => h _ fun b => (hG.powLeJump hi b).trans (h' b)

end Arithmetic.V.EffectiveForm
