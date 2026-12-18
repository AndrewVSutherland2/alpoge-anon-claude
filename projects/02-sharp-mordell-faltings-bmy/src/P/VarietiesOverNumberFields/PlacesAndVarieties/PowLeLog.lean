module
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

namespace Arithmetic.CompleteVarieties.LogJacobianPlaceSumBound
open Arithmetic.V.EffectiveForm

variable {G G' : ℕ → ℕ}

private theorem factorialBound_13 (h : IsGrowthFunction G) (g d : ℕ) : 2 * d * g.factorial ≤ G^[2] (g + d) := by
  have h₁ : d + d ≤ G^[1] (g + d) := h.add_le_iterate_succ (i := 0) (by change d ≤ g + d; omega) (by change d ≤ g + d; omega)
  exact h.mul_le_iterate_succ (i := 1) (by omega) (h.factorial_le_iterate_succ (i := 0) (by change g ≤ g + d; omega))

private theorem logLeN_9 (a d g n : ℕ) (hn : a + 2 * d * g.factorial ≤ n) :
    (a : ℝ) + 2 * d * Real.log (g.factorial : ℝ) ≤ n := by
  have argumentInProof_397 : Real.log (g.factorial : ℝ) ≤ g.factorial := Real.log_le_self (by positivity)
  have hn' : ((a + 2 * d * g.factorial : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hn'
  have hd : (0 : ℝ) ≤ 2 * d := by positivity
  nlinarith [mul_le_mul_of_nonneg_left argumentInProof_397 hd]

theorem powLeLog_3 (hL : Lift G G') (g d : ℕ) (hd : 1 ≤ d) :
    G (g + 1) ^ (g + 1) ≤ G^[2] (g + d) ∧ G (g + 1) ≤ G^[2] (g + d) ∧ d ≤ G^[2] (g + d) ∧
      G^[7] (g + 1) ≤ G' (g + d) ∧ G (G^[2] (g + d)) ≤ G' (g + d) ∧
      (G (G^[2] (g + d)) : ℝ) + 2 * d * Real.log (g.factorial : ℝ) ≤ G' (g + d) := by
  have h := hL.1
  have hG : G (g + 1) ≤ G^[1] (g + d) := h.1 (by omega)
  have hgd := h.le_iterate 1 (g + d)
  have h₂ := h.le_iterate 2 (g + d)
  have h₃ : G (G^[2] (g + d)) ≤ G^[3] (g + d) := h.powBoundInProof_4 le_rfl
  refine ⟨h.pow_le_iterate_succ hG (by omega), h.up hG (by norm_num), by omega,
    hL.le (h.iterate_mono le_rfl (by omega)) (by norm_num), hL.le h₃ (by norm_num), ?_⟩
  refine logLeN_9 _ _ _ _ (hL.le (i := 4) (h.add_le_iterate_succ (h.up h₃ le_rfl) ?_) (by norm_num))
  exact h.up (factorialBound_13 h g d) (by norm_num)

theorem powLeLog_2 (hL : Lift G G') (g d : ℕ) :
    G (g + 1) ^ (g + 1) ≤ G^[2] (g + 1) ∧ G (g + 1) ≤ G^[2] (g + 1) ∧ G^[7] (g + 1) ≤ G' g ∧
      G (G^[2] (g + 1)) ≤ G' g ∧
      2 * d * Real.log (g.factorial : ℝ) + G (G^[2] (g + 1) + d) ≤ G' (g + d) := by
  have h := hL.1
  have hG : G (g + 1) ≤ G^[1] (g + 1) := le_rfl
  have h₁ := h.le_iterate 1 (g + 1)
  have hg : g + 1 ≤ G^[1] g := h.lt_apply g
  have h₂ : G^[2] (g + 1) ≤ G^[3] g := h.powBoundInProof_32 2 hg
  have h₂' : G^[2] (g + 1) ≤ G^[3] (g + d) := h₂.trans (h.iterate_mono le_rfl (by omega))
  have hd : d ≤ G^[3] (g + d) := by have := h.le_iterate 3 (g + d); omega
  have h₅ : G (G^[2] (g + 1) + d) ≤ G^[5] (g + d) := h.powBoundInProof_4 (h.add_le_iterate_succ h₂' hd)
  refine ⟨h.pow_le_iterate_succ hG h₁, h.up hG (by norm_num), hL.le (h.powBoundInProof_32 7 hg) (by norm_num),
    hL.le (h.powBoundInProof_4 h₂) (by norm_num), ?_⟩
  rw [add_comm]
  refine logLeN_9 _ _ _ _ (hL.le (i := 6) (h.add_le_iterate_succ h₅ ?_) (by norm_num))
  exact h.up (factorialBound_13 h g d) (by norm_num)

end Arithmetic.CompleteVarieties.LogJacobianPlaceSumBound
