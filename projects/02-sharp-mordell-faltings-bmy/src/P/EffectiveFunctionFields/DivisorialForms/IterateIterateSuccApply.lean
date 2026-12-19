module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

@[expose] public section

namespace Arithmetic.V.EffectiveForm
variable {G G' : ℕ → ℕ}

namespace IsGrowthFunction

theorem addBound_4 (h : IsGrowthFunction G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (h.2 b)

theorem lt_apply (h : IsGrowthFunction G) (b : ℕ) : b < G b := by have := h.addBound_4 b; omega

theorem add_le_iterate (h : IsGrowthFunction G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; have := h.lt_apply (G^[i] b); omega

theorem le_iterate (h : IsGrowthFunction G) (i b : ℕ) : b ≤ G^[i] b := le_trans (Nat.le_add_right _ _) (h.add_le_iterate i b)

theorem iterate_mono (h : IsGrowthFunction G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (hb.trans (h.le_iterate k b'))

theorem up (h : IsGrowthFunction G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b := hx.trans (h.iterate_mono hij le_rfl)

theorem powBoundInProof_33 (h : IsGrowthFunction G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (h.2 _)

theorem pow_le_iterate_succ (h : IsGrowthFunction G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x ^ y ≤ G^[i + 1] b :=
  h.powBoundInProof_33 (by omega) (by omega)

theorem powLeExp (h : IsGrowthFunction G) {i b x : ℕ} (hx : x ≤ G^[i] b) : 2 ^ x ≤ G^[i + 1] b :=
  h.powBoundInProof_33 (by omega) (by omega)

theorem mul_le_iterate_succ (h : IsGrowthFunction G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy]) (h.powBoundInProof_33 (i := i) (b := b) (y := 2) le_rfl (by omega))

theorem add_le_iterate_succ (h : IsGrowthFunction G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b :=
  le_trans (by nlinarith) (h.powBoundInProof_33 (i := i) (b := b) (y := 2) le_rfl (by omega))

theorem factorial_le_iterate_succ (h : IsGrowthFunction G) {i b x : ℕ} (hx : x ≤ G^[i] b) : x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (h.pow_le_iterate_succ hx hx)

theorem powBoundInProof_4 (h : IsGrowthFunction G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.1 hx

theorem powBoundInProof_32 (h : IsGrowthFunction G) (k : ℕ) {i b x : ℕ} (hx : x ≤ G^[i] b) : G^[k] x ≤ G^[k + i] b := by
  rw [Function.iterate_add_apply]
  exact h.iterate_mono le_rfl hx

theorem powBoundInProof_7 (h : IsGrowthFunction G) (b : ℕ) : 1000 ≤ G^[2] b := by
  have h₁ : 4 ≤ G^[1] b := le_trans (by norm_num) (h.powBoundInProof_33 (i := 0) (b := b) (x := 2) (y := 2) (by omega) (by omega))
  exact le_trans (by norm_num) (h.powBoundInProof_33 (i := 1) (b := b) (x := 6) (y := 6) (by omega) (by omega))

theorem powBoundInProof_54 (h : IsGrowthFunction G) (b : ℕ) : 10 ^ 9 ≤ G^[3] b :=
  h.pow_le_iterate_succ (le_trans (by norm_num) (h.powBoundInProof_7 b)) (le_trans (by norm_num) (h.powBoundInProof_7 b))

theorem iterate (h : IsGrowthFunction G) {i : ℕ} (hi : 0 < i) : IsGrowthFunction G^[i] :=
  ⟨h.1.iterate i, fun b => (h.2 b).trans (h.iterate_mono (i := 1) hi le_rfl)⟩

theorem powLeJump_2 (h : IsGrowthFunction G) {n b : ℕ} (hn : n ≤ G^[99] b) : G^[n] b ≤ jump G b := h.iterate_mono hn le_rfl

theorem powLeJump (h : IsGrowthFunction G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[99 ^ i] b ≤ jump G b :=
  h.powLeJump_2 (h.up (h.pow_le_iterate_succ (le_trans (by norm_num) (h.powBoundInProof_7 b))
    (le_trans (by omega) (h.powBoundInProof_7 b))) (by norm_num))

theorem xLeJump (h : IsGrowthFunction G) (b : ℕ) : G b ≤ jump G b := h.powLeJump (i := 0) (by norm_num) b

theorem jumpImpl (h : IsGrowthFunction G) : IsGrowthFunction (jump G) :=
  ⟨fun _ _ hb => h.iterate_mono (h.iterate_mono le_rfl hb) hb, fun b => (h.2 b).trans (h.xLeJump b)⟩

theorem valuationConditionEffectiveForm (h : IsGrowthFunction G) (i : ℕ) : IsGrowthFunction (EffectiveForm.jump^[i] G) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.jumpImpl

theorem jump_iterate_le_add (h : IsGrowthFunction G) (i j b : ℕ) : EffectiveForm.jump^[i] G b ≤ EffectiveForm.jump^[i + j] G b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans ((h.valuationConditionEffectiveForm _).xLeJump b)

theorem powBoundInProof_454 (h : IsGrowthFunction G) (k : ℕ) {i b n : ℕ} {x : ℕ → ℕ} (h₀ : x 0 ≤ G^[i] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[k] (x j)) : x n ≤ G^[k * n + i] b := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    refine h.up ((hx n n.lt_succ_self).trans (h.powBoundInProof_32 k (ih fun j hj => hx j (by omega)))) ?_
    rw [Nat.mul_succ]
    omega

theorem powLeEffectiveForm (h : IsGrowthFunction G) {b n : ℕ} {x : ℕ → ℕ} (hn : n ≤ G^[97] b) (h₀ : x 0 ≤ G^[99] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[99] (x j)) : G^[99] (x n) ≤ EffectiveForm.jump G b := by
  refine (h.powBoundInProof_32 99 (h.powBoundInProof_454 99 h₀ hx)).trans (h.powLeJump_2 ?_)
  have h₁ : n + 2 ≤ G^[98] b := h.add_le_iterate_succ hn (h.up (le_trans (by norm_num) (h.powBoundInProof_7 b)) (by norm_num))
  have h₂ : 99 * (n + 2) ≤ G^[99] b := h.mul_le_iterate_succ (h.up (le_trans (by norm_num) (h.powBoundInProof_7 b)) (by norm_num)) h₁
  omega

theorem liftInProof_6 (h : IsGrowthFunction G) (i : ℕ) (hG : ∀ b, G^[99 ^ (i + 1)] b ≤ G' b) : Lift G^[99 ^ i] G' :=
  ⟨h.iterate (by positivity), fun b => by rw [← Function.iterate_mul, ← pow_succ]; exact hG b⟩

theorem factorialBound_2 (h : IsGrowthFunction G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[99 ^ i] b ≤ G^[99 ^ j] b :=
  h.iterate_mono (Nat.pow_le_pow_right (by norm_num) hij) le_rfl
end IsGrowthFunction

theorem Lift.le (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b := (h.1.up hx hi).trans (h.2 b)

theorem JumpLift.lift {i : ℕ} (h : JumpLift (i + 1) G G') : Lift G G' :=
  ⟨h.1, fun b => (h.1.powLeJump (i := 1) (by norm_num) b).trans
    ((h.1.jump_iterate_le_add 1 i b).trans (by rw [Nat.add_comm]; exact h.2 b))⟩

theorem iterateSuccPos : GrowthIterationLaws := fun _ h =>
  ⟨h.lt_apply, fun i => h.iterate i.succ_pos, h.jumpImpl, fun _ _ _ _ => h.iterate_mono, fun _ _ _ _ hx hy =>
    ⟨h.add_le_iterate_succ hx hy, h.mul_le_iterate_succ hx hy, h.pow_le_iterate_succ hx hy, h.powLeExp hx, h.factorial_le_iterate_succ hx, h.powBoundInProof_4 hx⟩, h.powBoundInProof_54,
    fun _ _ _ => h.powLeEffectiveForm, fun i _ hij => h.liftInProof_6 i (h.factorialBound_2 hij), fun _ hi => h.powLeJump hi,
    fun i j => ⟨h, h.jump_iterate_le_add i j⟩, fun _ _ hj => ⟨hj.lift, h.jumpImpl, hj.2⟩⟩

end Arithmetic.V.EffectiveForm
