import P.NumberFieldAbc.DenominatorBounds.IterateIterateSuccApply

section

namespace Arithmetic.V.EffectiveForm
variable {G G' : ℕ → ℕ}

namespace IsGrowthFunction

theorem mul_le_iterate_succ (h : IsGrowthFunction G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x * y ≤
    G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy])
      (h.powBoundInProof_33 (i := i) (b := b) (y := 2) le_rfl (by omega))

end IsGrowthFunction

end Arithmetic.V.EffectiveForm
