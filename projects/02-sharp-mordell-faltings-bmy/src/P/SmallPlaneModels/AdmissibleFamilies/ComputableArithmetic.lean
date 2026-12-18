module
public import P.SmallPlaneModels.SectionLatticeNorms.MulLePow

@[expose] public section

namespace Arithmetic.V.EffectiveForm.IsGrowthFunction
variable {G : ℕ → ℕ} (h : IsGrowthFunction G) {i k l n b x : ℕ}
include h

theorem xLeEffectiveForm_2 (hx : x ≤ EffectiveForm.jump^[k] G b) (argumentInProof_398 : k ≤ l) : x ≤ EffectiveForm.jump^[l] G b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le argumentInProof_398
  exact hx.trans (h.jump_iterate_le_add k j b)

theorem xLeEffectiveForm_4 (argumentInProof_398 : k ≤ l) (hx : x ≤ EffectiveForm.jump^[k] G ((EffectiveForm.jump^[l] G)^[i] b)) : x ≤ (EffectiveForm.jump^[l] G)^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.xLeEffectiveForm_2 hx argumentInProof_398

theorem xLeEffectiveForm (hn : n ≤ 10 ^ 9) (hx : x ≤ G^[n] b) : x ≤ EffectiveForm.jump G b :=
  hx.trans (h.powLeJump_2 (hn.trans (h.up (h.powBoundInProof_54 b) (by norm_num))))

theorem xLeEffectiveForm_3 (hn : n ≤ 10 ^ 9) (hx : x ≤ (EffectiveForm.jump^[k] G)^[n] b) : x ≤ EffectiveForm.jump^[k + 1] G b := by
  rw [Function.iterate_succ_apply']
  exact (h.valuationConditionEffectiveForm k).xLeEffectiveForm hn hx

theorem xLeEffectiveForm_5 (k : ℕ) (hx : x ≤ b) : x ≤ EffectiveForm.jump^[k] G b := hx.trans ((h.valuationConditionEffectiveForm k).lt_apply b).le

end Arithmetic.V.EffectiveForm.IsGrowthFunction

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm

theorem computableJump_3 {G : ℕ → ℕ} (hG : Computable G) : Computable (jump G) := by
  have hitImpl : ∀ {n x : ℕ → ℕ}, Computable n → Computable x → Computable fun b => G^[n b] (x b) := by
    intro n x hn hx
    refine (Computable.nat_rec hn hx (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun b => ?_
    induction n b with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ← ih]
  exact hitImpl (hitImpl (Computable.const 99) Computable.id) Computable.id

theorem computableArithmetic {G : ℕ → ℕ} (hG : Computable G) (k : ℕ) : Computable (jump^[k] G) := by
  induction k with
  | zero => exact hG
  | succ k ih => rw [Function.iterate_succ_apply']; exact computableJump_3 ih

end Arithmetic.CurveReduction
