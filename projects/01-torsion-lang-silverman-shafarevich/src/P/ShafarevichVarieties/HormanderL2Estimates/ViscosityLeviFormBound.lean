import P.ShafarevichVarieties.HormanderL2Estimates.HyperbolicityAndL2Inputs
import P.ShafarevichVarieties.HormanderL2Estimates.FderivBound
set_option autoImplicit false

namespace ProjectiveVarieties

theorem le_leviForm_of_isLocalMax_sub : HyperbolicityAndL2Inputs → SpaceContDiffAtCondition_3 := fun _ _ _ _ _ v _ hψ m ⟨_, _, a, e, H⟩ => ExpEqExpLeOfForallLtImpLeOfDenseTheory.fderivBound hψ m v a e H

end ProjectiveVarieties
