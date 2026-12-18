import Statements.FourTermMixedExponents
import P.DiophantineApplications.PlaneOcticHeights.DoubleJumpBound

namespace FourTermMixedExponentsProof

theorem isNondegenerateZeroSum_agree :
    @FourTermMixedExponents.IsNondegenerateZeroSum = @Arithmetic.LevelSeven.IsNondegenerateZeroSum := rfl

theorem theoremProved : FourTermMixedExponents.Statement := by
  unfold FourTermMixedExponents.Statement
  rw [isNondegenerateZeroSum_agree]
  exact @Arithmetic.FourTermHeightBounds.fourTermMixedExponents_natAbs_le

end FourTermMixedExponentsProof
