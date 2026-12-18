import P.TranscendenceValuations.ProjectiveEndomorphisms.TowerLevelBounds
set_option autoImplicit false

namespace EffectiveElimination.Q
def iteratedSquare (k x : ℕ) : ℕ := x ^ 2 ^ k
def IsLarge (R : ℕ) : Prop := 65536 ≤ R
theorem addEqPow (k x : ℕ) : iteratedSquare (k + 1) x = iteratedSquare k x * iteratedSquare k x := by rw [iteratedSquare, iteratedSquare, pow_succ, pow_mul, sq]
theorem addIdentity_19 (a b x : ℕ) : iteratedSquare a (iteratedSquare b x) = iteratedSquare (a + b) x := by rw [iteratedSquare, iteratedSquare, iteratedSquare, ← pow_mul, ← pow_add, add_comm]
theorem monotoneNatOfLeSuccAddBoundLe {a b : ℕ} (h : a ≤ b) (x : ℕ) : iteratedSquare a x ≤ iteratedSquare b x :=
  monotone_nat_of_le_succ (f := fun k => iteratedSquare k x) (fun k => (Nat.le_mul_self _).trans_eq (addEqPow k x).symm) h
theorem xBound (k x : ℕ) : x ≤ iteratedSquare k x := Nat.le_self_pow (by positivity) x
theorem succPowLePowRightLe (k : ℕ) {x y : ℕ} (h : x ≤ y) : iteratedSquare k x ≤ iteratedSquare k y := Nat.pow_le_pow_left h _
theorem IsLarge.mono {R R' : ℕ} (h : IsLarge R) (h' : R ≤ R') : IsLarge R' := le_trans h h'
theorem IsLarge.iteratedSquare {R : ℕ} (h : IsLarge R) (j : ℕ) : IsLarge (iteratedSquare j R) := h.mono (xBound j R)
def Le (j R a : ℕ) : Prop := IsLarge R → a ≤ iteratedSquare j R
namespace Le
variable {j R a b : ℕ}
theorem subInProof_2 (h : a ≤ R) : Le j R a := fun _ => h.trans (xBound j R)
theorem of_le_65536 (h : a ≤ 65536 := by norm_num) : Le j R a := fun hR => (h.trans hR).trans (xBound j R)
theorem of_le_65536' (h : a ≤ 65536) : Le j R a := of_le_65536 h
theorem mul (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a * b) := fun hR =>
  (Nat.mul_le_mul (ha hR) (hb hR)).trans_eq (addEqPow j R).symm
theorem add (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a + b) := fun hR =>
  ((add_le_add (ha hR) (hb hR)).trans_eq (two_mul _).symm).trans
    ((Nat.mul_le_mul_right _ (le_trans (by norm_num) (hR.iteratedSquare j))).trans_eq (addEqPow j R).symm)
theorem sNeMass (ha : Le j R a) : Le (j + 1) R (a ^ 2) := _root_.sq a ▸ ha.mul ha
theorem pow (i : ℕ) (ha : Le j R a) (hb : b ≤ 2 ^ i) : Le (j + i) R (a ^ b) := fun hR => (Nat.pow_le_pow_left (ha hR) b).trans
  ((Nat.pow_le_pow_right (le_trans (by norm_num) (hR.iteratedSquare j)) hb).trans_eq ((addIdentity_19 i j R).trans (by rw [add_comm])))
end Le
def T (k x : ℕ) : ℕ := iteratedSquare k (x + 65536)
theorem isLarge_T (k x : ℕ) : IsLarge (T k x) := (Nat.le_add_left _ _).trans (xBound k _)
theorem xBound_2 (k x : ℕ) : x ≤ T k x := (Nat.le_add_right _ _).trans (xBound k _)
theorem T_mono {j k x y : ℕ} (h : j ≤ k) (h' : x ≤ y) : T j x ≤ T k y :=
  (monotoneNatOfLeSuccAddBoundLe h _).trans (succPowLePowRightLe _ (Nat.add_le_add_right h' _))
theorem boxInProof {a j k x y : ℕ} (h : a ≤ T j x) (hjk : j ≤ k := by omega) (hxy : x ≤ y := by omega) : a ≤ T k y :=
  h.trans (T_mono hjk hxy)
theorem le_T_of_le {a x : ℕ} (k : ℕ) (h : a ≤ x := by omega) : a ≤ T k x := h.trans (xBound_2 k x)
theorem le_T_of_Le_T {a n x : ℕ} (j k : ℕ) (h : Le j (T k x) a) (hn : j + k ≤ n := by omega) : a ≤ T n x :=
  boxInProof ((h (isLarge_T k x)).trans_eq (addIdentity_19 j k _)) hn le_rfl
theorem addBound_16 {j k x y : ℕ} (h : y ≤ T k x) : T j y ≤ T (j + k + 1) x :=
  (succPowLePowRightLe j (le_T_of_Le_T 1 k (Le.add (j := 0) (.subInProof_2 h) .of_le_65536) le_rfl)).trans_eq ((addIdentity_19 _ _ _).trans (by rw [T]; congr 1; omega))
theorem leRflLtPowSelf {j k x y : ℕ} (n : ℕ) (h : y ≤ T k x) (hn : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := boxInProof (addBound_16 h) hn le_rfl
theorem powLeExp_3 (k x : ℕ) : 2 ^ k ≤ T k x := (Nat.lt_pow_self (by omega)).le
theorem toT {a k x : ℕ} (h : a ≤ T k x) : a ≤ EffectiveElimination.T k x := h.trans (by
  clear h
  induction k with
  | zero => exact (pow_one _).le
  | succ k ih => exact ((addEqPow _ _).trans_le (Nat.mul_le_mul ih ih)).trans (EffectiveElimination.mul_self_le_two_pow_of_isLarge (EffectiveElimination.isLarge_T k x)))
theorem powBoundInProof_1349 {k x n : ℕ} (h : k + x + 4 ≤ n) : T k x ≤ 2 ^ 2 ^ n := by
  have a : ∀ y i, y + 2 ^ i ≤ 2 ^ (y + i) := fun y i => by
    rw [pow_add]; nlinarith [Nat.lt_two_pow_self (n := y), Nat.one_le_two_pow (n := i)]
  refine (Nat.pow_le_pow_left ((a x 16).trans (Nat.pow_le_pow_right two_pos (a x 4))) _).trans ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
theorem powLePowLeftPowSucc {a k x n : ℕ} (h : a ≤ T k x) (x2Impl : 2 ≤ x) (hn : k + 5 ≤ n := by omega) : a ≤ x ^ 2 ^ n := by
  have b : 2 ^ 31 ≤ x ^ 31 := Nat.pow_le_pow_left x2Impl 31
  refine h.trans ((Nat.pow_le_pow_left (show x + 65536 ≤ x ^ 2 ^ 5 by rw [show 2 ^ 5 = 31 + 1 from rfl, pow_succ]; nlinarith) _).trans ?_)
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right two_pos (by omega))

end EffectiveElimination.Q
