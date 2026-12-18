module

public import P.Framework.TensorValuations.LabelSpaceGeometry.CellIndicator
public import P.Framework.TensorValuations.LabelSpaceGeometry.TensorValuationComap

@[expose] public section

open Finset

namespace ArithmeticProofFramework

namespace GridTensorNetworks.AlgImpl
variable {g k : ℕ} {Q : Type}

def algInProof_8 (i : Fin 2) (a n : Fin g) : GridCell g := fun t => if t = i then a else n

theorem succIdentity_18 (i : Fin 2) (a n : Fin g) (b : Bool) :
    succCastSucc (algInProof_8 i a n) (i, b) = (i, if b then a.succ else a.castSucc, n) := by
  have hi : i.rev ≠ i := by revert i; decide
  simp [succCastSucc, algInProof_8, hi]

theorem vIdentity_28 (v : GridEdge g) : ∃ s l, succCastSucc s l = v := by
  obtain ⟨i, a, n⟩ := v
  induction a using Fin.lastCases with
  | cast a => exact ⟨algInProof_8 i a n, (i, false), by simp [succIdentity_18]⟩
  | last =>
    obtain _ | g := g
    · exact n.elim0
    · exact ⟨algInProof_8 i (Fin.last g) n, (i, true), by simp [succIdentity_18]⟩

theorem iffSuccSuccIdentity (e : GridEdge g → Q) :
    (∀ s i, e (succCastSucc s (i, true)) = e (succCastSucc s (i, false))) ↔ ∀ i a n, e (i, a, n) = e (i, 0, n) := by
  constructor
  · intro h i a n
    induction a using Fin.induction with
    | zero => rfl
    | succ a ih =>
      have := h (algInProof_8 i a n) i
      simp only [succIdentity_18, ite_true, Bool.false_eq_true, ite_false] at this
      exact this.trans ih
  · intro h s i
    exact (h _ _ _).trans (h _ _ _).symm

variable [Fintype Q] [DecidableEq Q]

theorem cellIndicatorEqEval : gridContraction (fun _ : GridCell g => cellIndicator Q) = evalIdentity_9 g Q := by
  funext x
  have htermImpl : ∀ e : GridEdge g → Q,
      (if ∀ p, e (lastInProof p) = x p then ∏ s : GridCell g, cellIndicator Q (fun l => e (succCastSucc s l)) else 0) =
        if e = fun v => x (v.1, false, v.2.2) then evalIdentity_9 g Q x else 0 := by
    intro e
    simp only [cellIndicator, Fintype.prod_boole, iffSuccSuccIdentity, evalIdentity_9, ← ite_and]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨hp, hc⟩
      have h0 : ∀ i n, e (i, 0, n) = x (i, false, n) := fun i n => hp (i, false, n)
      refine ⟨funext fun v => (hc v.1 v.2.1 v.2.2).trans (h0 _ _), fun i n => ?_⟩
      exact (hp (i, true, n)).symm.trans ((hc _ _ _).trans (h0 _ _))
    · rintro ⟨rfl, hx⟩
      refine ⟨?_, fun _ _ _ => rfl⟩
      rintro ⟨i, _ | _, n⟩
      · rfl
      · exact (hx i n).symm
  simp only [gridContraction, htermImpl, sum_ite_eq', mem_univ, ite_true]

theorem algPolynomialGt {ι : Type} [Fintype ι] [DecidableEq ι] (B : GridCell g → ι → (CellLeg → Q) → ℚ) :
    gridContraction (fun s => ∑ i, B s i) = ∑ i : GridCell g → ι, gridContraction fun s => B s (i s) := by
  funext x
  simp only [gridContraction, Finset.sum_apply, Fintype.prod_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem valueEqZero_772 {B : GridCell g → (CellLeg → Q) → ℚ} {s : GridCell g} (h : B s = 0) : gridContraction B = 0 := by
  funext x
  refine sum_eq_zero fun e _ => ?_
  rw [prod_eq_zero (mem_univ s) (by rw [h]; rfl), ite_self]

theorem iteTrueNotForallGt (c : GridCell g → Prop) [DecidablePred c] (B : GridCell g → (CellLeg → Q) → ℚ) :
    gridContraction (fun s => if c s then B s else 0) = if ∀ s, c s then gridContraction B else 0 := by
  split_ifs with h
  · simp only [h, ite_true]
  · obtain ⟨s, hs⟩ := not_forall.1 h
    exact valueEqZero_772 (s := s) (by simp [hs])

theorem sumBound_25 (B : GridCell g → (CellLeg → Q) → ℚ) (x) : |(gridContraction B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| := by
  have hinj : Function.Injective fun (e : GridEdge g → Q) (s : GridCell g) (l : CellLeg) => e (succCastSucc s l) := by
    intro e e' h
    funext v
    obtain ⟨s, l, rfl⟩ := vIdentity_28 v
    exact congrFun (congrFun h s) l
  calc |(gridContraction B x : ℝ)| ≤ ∑ e : GridEdge g → Q, ∏ s, |(B s (fun l => e (succCastSucc s l)) : ℝ)| := by
        rw [gridContraction, Rat.cast_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
        split_ifs
        · rw [Rat.cast_prod, abs_prod]
        · rw [Rat.cast_zero, abs_zero]; positivity
    _ ≤ ∑ z : GridCell g → CellLeg → Q, ∏ s, |(B s (z s) : ℝ)| := by
        rw [← sum_image (f := fun z : GridCell g → CellLeg → Q => ∏ s, |(B s (z s) : ℝ)|) hinj.injOn]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = ∏ s, ∑ z, |(B s z : ℝ)| := (Fintype.prod_sum fun s z => |(B s z : ℝ)|).symm

theorem pushGt_2 (B : GridCell g → (CellLeg → Q) → ℚ) :
    MaxCondition (push lastInProof (gridContraction B)) (integralInProof fun s => push (succCastSucc s) (B s)) := by
  refine ⟨fun v x y => ∑ q : Q, if y = fun _ _ => q then (if ∀ p, lastInProof p = v → q = x p then 1 else 0) else 0,
    fun x => ?_⟩
  push_cast
  rw [sumIdentity_104 fun (v : GridEdge g) (q : Q) (x : BoundaryEdge g → Q) (y : GridCell g → CellLeg → Q) =>
    if y = fun _ _ => q then (if ∀ p, lastInProof p = v → q = x p then (1 : ℚ) else 0) else 0]
  simp only [push, gridContraction, Finset.sum_apply]
  refine sum_congr rfl fun e _ => ?_
  refine Eq.trans ?_ (prodIdentity_8 (Y := fun _ => GridCell g → CellLeg → Q)
    (fun (v : GridEdge g) (x : BoundaryEdge g → Q) => if ∀ p, lastInProof p = v → e v = x p then (1 : ℚ) else 0)
    (fun v _ _ _ => e v) _ x).symm
  rw [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h v p hp => hp ▸ h p, fun h p => h _ p rfl⟩ rfl rfl

theorem polynomialBound_5 {P : Type} (F : TensorValuation P) (B : GridCell g → (CellLeg → Q) → ℚ) (Φ : GridEdge g → P) :
    F.val (labelledTensor (gridContraction B) (Φ ∘ lastInProof)) ≤ ∑ s, F.val (labelledTensor (B s) (Φ ∘ succCastSucc s)) := by
  by_cases h : ∀ s, B s ≠ 0
  · rw [← F.push']
    refine (F.finrankBound (pushGt_2 B).finrankBound Φ).trans_eq ?_
    rw [F.integralInProof _ fun s => pushNeZero (h s) _]
    exact sum_congr rfl fun s _ => F.push' _ _ _
  · obtain ⟨s, hs⟩ := not_forall.1 h
    rw [valueEqZero_772 (not_not.1 hs), F.zero]
    exact sum_nonneg fun s _ => F.valueNonneg_3 _

omit [Fintype Q] in
theorem evalIdentityIdentity_15 (n : ℕ) (x : BoundaryEdge g → Fin n → Q) :
    tensorPower n (evalIdentity_9 g Q) x = if ∀ i d l, x (d, true, l) i = x (d, false, l) i then 1 else 0 := by
  simp only [tensorPower, evalIdentity_9, Fintype.prod_boole]
  congr

omit [Fintype Q] in
theorem existsTopGt [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ _ : BoundaryEdge (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : BoundaryEdge a → Fin n → Q,
      tensorPower n (evalIdentity_9 a Q) x = tensorPower j (evalIdentity_9 (a * h) (Fin k → Q)) fun e => r e (x (existsTop e)) := by
  obtain ⟨ι⟩ : Nonempty (Fin n ↪ Fin h × Fin j × Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_right_comm, mul_assoc, mul_comm j k] using hn)
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  refine ⟨fun e u j' k' => Function.extend ι u (fun _ => q₀) (e.2.2.modNat, j', k'), fun x => ?_⟩
  rw [evalIdentityIdentity_15, evalIdentityIdentity_15]
  refine if_congr ⟨fun H j' d l => ?_, fun H i d l => ?_⟩ rfl rfl
  · simp only [existsTop]
    rw [show x (d, true, l.divNat) = x (d, false, l.divNat) from funext fun i => H i d _]
  · have := congrFun (H (ι i).2.1 d (finProdFinEquiv (l, (ι i).1))) (ι i).2.2
    have hd : (finProdFinEquiv (l, (ι i).1)).divNat = l :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (l, (ι i).1))
    have hm : (finProdFinEquiv (l, (ι i).1)).modNat = (ι i).1 :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (l, (ι i).1))
    simpa only [existsTop, hd, hm, Prod.mk.eta, ι.injective.extend_apply] using this

end GridTensorNetworks.AlgImpl

end ArithmeticProofFramework
