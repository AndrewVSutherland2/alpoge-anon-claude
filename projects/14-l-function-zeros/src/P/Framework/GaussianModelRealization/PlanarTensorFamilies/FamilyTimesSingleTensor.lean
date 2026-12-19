module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ExNormalizedDiagPairingPi

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
open PlanarTensorFamily
variable {A B : Type} (F : Flat) {R : ℝ}

def endInProof_10 (Y : WeightedLabelledTensor) : PlanarTensorFamily Unit :=
  { L := Y.V, X := Y.X, T := fun _ => Y.T, d := Y.y, wt := Y.wt, weightOffset := Y.weightOffset }

def mulConst (e : PlanarTensorFamily A) (Y : WeightedLabelledTensor) : PlanarTensorFamily A := (e.mul (endInProof_10 Y)).comap (·, ())

theorem totalWeight_mulConst (e : PlanarTensorFamily A) (Y : WeightedLabelledTensor) (z) :
    (mulConst e Y).totalWeight z = e.totalWeight (fun l => z (.inl l)) + Y.totalWeight fun v => z (.inr v) := by
  simp only [mulConst, PlanarTensorFamily.totalWeight, PlanarTensorFamily.mul, PlanarTensorFamily.comap, endInProof_10, WeightedLabelledTensor.totalWeight]; erw [Fintype.sum_sum_type]
  exact add_add_add_comm _ _ _ _

theorem up_mulConst (e : PlanarTensorFamily A) (Y : WeightedLabelledTensor) (c : ℝ) : (mulConst e Y).up c = mulConst (e.up c) Y := by
  simp only [mulConst, PlanarTensorFamily.up, PlanarTensorFamily.mul, PlanarTensorFamily.comap]; congr 1; ring

variable [Fintype A] [Fintype B]

theorem mulConst_mul_zXCondition (e : PlanarTensorFamily A) (Y : WeightedLabelledTensor) (f : PlanarTensorFamily B) :
    ((mulConst e Y).mul f).ZXCondition (mulConst (e.mul f) Y) := by
  refine ZXCondition.of_pullback
    (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (by rintro ((l | v) | l)
        exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr v, rfl⟩, .inr ⟨.inl (.inr l), rfl⟩])
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun ω z => ?_)
    (fun ω z _ => le_of_eq ?_) <;>
    simp only [mulConst, PlanarTensorFamily.totalWeight, PlanarTensorFamily.mul, PlanarTensorFamily.comap, endInProof_10, prod_const_one, one_mul] <;>
    repeat erw [Fintype.sum_sum_type]
  all_goals ring

theorem mul_mulConst_zXCondition (f : PlanarTensorFamily B) (e : PlanarTensorFamily A) (Y : WeightedLabelledTensor) :
    (f.mul (mulConst e Y)).ZXCondition (mulConst (f.mul e) Y) := by
  refine ZXCondition.of_pullback
    (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr v => .inr (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (by rintro (l | l | v)
        exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩, .inr ⟨.inr v, rfl⟩])
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun ω z => ?_)
    (fun ω z _ => le_of_eq ?_) <;>
    simp only [mulConst, PlanarTensorFamily.totalWeight, PlanarTensorFamily.mul, PlanarTensorFamily.comap, endInProof_10, prod_const_one, one_mul] <;>
    repeat erw [Fintype.sum_sum_type]
  all_goals ring

theorem mulConstZXCondition_2 {e e' : PlanarTensorFamily A} (h : e.ZXCondition e') (Y : WeightedLabelledTensor) : (mulConst e Y).ZXCondition (mulConst e' Y) :=
  (h.mul (ZXCondition.reflImpl _)).comap _

theorem pairing_mulConst_zXCondition (s : ℝ) (t : PlanarTensorFamily B) (Y : WeightedLabelledTensor) (u : PlanarTensorFamily A) (k : B → A → ℚ) :
    (kernelPairing s (mulConst t Y) u k).ZXCondition ((kernelPairing s t u k).mul (Y.shift !₂[0, s])) := by
  refine WeightedLabelledTensor.ZXCondition.of_pullback
    (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun z => ?_)
    (fun z _ => le_of_eq ?_)
  · simp [kernelPairing, WeightedLabelledTensor.mul, WeightedLabelledTensor.shift, WeightedLabelledTensor.withLabelsAndWeights, mulConst, PlanarTensorFamily.mul, PlanarTensorFamily.comap, endInProof_10, Finset.sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · simp only [kernelPairing, WeightedLabelledTensor.totalWeight, WeightedLabelledTensor.mul, WeightedLabelledTensor.shift, WeightedLabelledTensor.withLabelsAndWeights, mulConst, PlanarTensorFamily.mul, PlanarTensorFamily.comap, endInProof_10]
    repeat erw [Fintype.sum_sum_type]
    exact (fun a b c p q r => by ring : ∀ a b c p q r : ℝ,
      a + b + c + (p + q + r) = a + c + b + (p + r + q)) _ _ _ _ _ _

theorem aevalIdentityIdentity_24 (ω : A) (z) : (subInProof_9 A).T ω z = aevalIdentity_3 (z () = ω) := rfl

theorem valueEqZero_542 (z) : (subInProof_9 A).totalWeight z = 0 := by simp [PlanarTensorFamily.totalWeight, subInProof_9]

theorem aevalIdentityEqInr_2 (s : ℝ) (τ : PlanarTensorFamily A) (z) : (kernelPairing s τ (subInProof_9 A) fun β α => aevalIdentity_3 (β = α)).T z =
    τ.T (z (.inr ())) fun l => z (.inl l) := by
  simp only [kernelPairing, aevalIdentityIdentity_24, mul_assoc, aevalIdentityIdentity_7]
  exact (Fintype.sum_eq_single (α := A) (z (.inr ())) fun β h => by
    rw [aevalIdentityEqZero_3 fun e => h e.symm, mul_zero]).trans
    ((congrArg (_ * ·) (aevalIdentityEqOne rfl)).trans (mul_one _))

theorem shiftGtAevalIdentity (s : ℝ) (τ : PlanarTensorFamily A) :
    (τ.shift !₂[0, s]).Loc (mulConst (subInProof_9 A) (kernelPairing s τ (subInProof_9 A) fun β α => aevalIdentity_3 (β = α))) := by
  let n : A → (A × ∀ l, τ.X l) → ∀ l,
      (mulConst (subInProof_9 A) (kernelPairing s τ (subInProof_9 A) fun β α => aevalIdentity_3 (β = α))).X l :=
    fun ω p l => match l with
      | Sum.inl () => ω | Sum.inr (Sum.inl l) => p.2 l | Sum.inr (Sum.inr ()) => p.1
  refine Loc.locInProof_5 (P := fun _ => A × ∀ l, τ.X l) n (fun _ p => τ.T p.1 p.2) (fun ω x' => ?_)
    (K := fun x x' => aevalIdentity_3 (x' (Sum.inl ()) = x' (Sum.inr (Sum.inr ())) ∧
      ∀ l, x' (Sum.inr (Sum.inl l)) = x l)) ?_ (fun ω x => ?_) ?_
  · have hn : ∀ p, x' = n ω p ↔ x' (Sum.inl ()) = ω ∧
        p = (x' (Sum.inr (Sum.inr ())), fun l => x' (Sum.inr (Sum.inl l))) := by
      refine fun p => ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h, hp⟩ => ?_⟩
      subst hp; funext v; rcases v with ⟨⟩ | l | ⟨⟩
      exacts [h, rfl, rfl]
    rw [Fintype.sum_eq_single ((x' (Sum.inr (Sum.inr ())), fun l => x' (Sum.inr (Sum.inl l))) :
      A × ∀ l, τ.X l) fun p hp => by rw [aevalIdentityEqZero_3 fun h => hp ((hn p).1 h).2, zero_mul]]
    simp only [hn]
    exact congrArg₂ (· * ·) (congrArg aevalIdentity_3 (propext (and_iff_left rfl))).symm
      (aevalIdentityEqInr_2 s τ fun v => x' (Sum.inr v))
  · refine aevalIdentityMemSubmonoid (J := Option τ.L) (fun | none => 0 | some l => τ.d l + !₂[0, s])
      (X' := (mulConst (subInProof_9 A) (kernelPairing s τ (subInProof_9 A) fun β α => aevalIdentity_3 (β = α))).X)
      (fun j x x' => match j with
        | none => x' (Sum.inl ()) = x' (Sum.inr (Sum.inr ()))
        | some l => x' (Sum.inr (Sum.inl l)) = x l)
      (fun j => ?_) (fun x x' => ?_)
    · rcases j with _ | l <;> intro x₁ x₂ x₁' x₂' h h'
      · simp only [h' (Sum.inl ()) rfl, h' (Sum.inr (Sum.inr ())) rfl]
      · simp only [h' (Sum.inr (Sum.inl l)) rfl, h l rfl]
    · simp [Option.forall]
  · erw [Fintype.sum_eq_single (ω, x) fun p hp => ?_]
    · show τ.T ω x = aevalIdentity_3 (ω = ω ∧ ∀ l, x l = x l) * τ.T ω x
      rw [aevalIdentityEqOne (show ω = ω ∧ ∀ l, x l = x l from ⟨rfl, fun _ => rfl⟩), one_mul]
    · exact mul_eq_zero_of_left (aevalIdentityEqZero_3 fun h => hp (Prod.ext h.1.symm (funext h.2))) _
  · rintro ω x ⟨p1, p2⟩ - hK
    obtain ⟨rfl, h⟩ : ω = p1 ∧ ∀ l, p2 l = x l := aevalIdentityIffP.1 hK
    obtain rfl := funext h
    refine le_of_eq ?_
    rw [totalWeight_mulConst]
    simp only [WeightedLabelledTensor.totalWeight, kernelPairing, PlanarTensorFamily.totalWeight, PlanarTensorFamily.shift, subInProof_9]; erw [Fintype.sum_sum_type]
    simp [n]; rfl

theorem zXConditionShift (s s' : ℝ) (t u : PlanarTensorFamily A) :
    (normalizedDiagPairing (s + s') t u).ZXCondition ((normalizedDiagPairing s (subInProof_9 A) u).mul ((normalizedDiagPairing s' t (subInProof_9 A)).shift !₂[0, s])) := by
  have hl : (kernelPairing (s + s') t u fun β α => aevalIdentity_3 (β = α)) =
      kernelPairing s (t.shift !₂[0, s']) u fun β α => aevalIdentity_3 (β = α) := by
    have : !₂[0, s + s'] = !₂[0, s'] + !₂[0, s] := by ext i; fin_cases i <;> simp [add_comm]
    simp only [kernelPairing, PlanarTensorFamily.shift, this, add_assoc]; rfl
  have h := (((shiftUncurry (shiftGtAevalIdentity s' t) (Loc.reflImpl u) fun β α => aevalIdentity_3 (β = α)).evalDistinct).trans
    (pairing_mulConst_zXCondition s (subInProof_9 A) _ u _)).up (-((s + s') * Real.log (Fintype.card A)))
  rw [← hl] at h
  rw [withLpIdentity, withLpIdentity, withLpIdentity]
  convert h using 1
  simp only [WeightedLabelledTensor.mul, WeightedLabelledTensor.up, WeightedLabelledTensor.shift, WeightedLabelledTensor.withLabelsAndWeights]; congr 1; ring

theorem pderivEqAeval (τ : PlanarTensorFamily A) (hR : 0 ≤ R) (hτ : ∀ l, ‖τ.d l‖ ≤ R) :
    ∃ Y : WeightedLabelledTensor, Y.T ≠ 0 ∧ Y.flatValue F = τ.flatValue F ∧
    (∀ v, ‖Y.y v‖ ≤ R) ∧ τ.ZXCondition (mulConst (subInProof_9 A) Y) := by
  have h0 : (!₂[0, 0] : EuclideanPlane) = 0 := by ext i; fin_cases i <;> simp
  by_cases hT : (kernelPairing 0 τ (subInProof_9 A) fun β α => aevalIdentity_3 (β = α)).T = 0
  · have hMulBound_29 : ∀ ω x, τ.T ω x = 0 := fun ω x => by
      simpa [aevalIdentityEqInr_2] using congrFun hT (fun | Sum.inl l => x l | Sum.inr () => ω)
    refine ⟨(WeightedLabelledTensor.mvPolynomialIdentity Unit τ.d).up (τ.flatValue F), ?_, ?_, hτ,
      Loc.evalDistinct ?_ fun l => .inr ⟨.inr l, rfl⟩⟩
    · intro h; have := congrFun h fun _ => (); simp [WeightedLabelledTensor.mvPolynomialIdentity, WeightedLabelledTensor.up] at this
      exact one_ne_zero this
    · rw [WeightedLabelledTensor.zModIdentity_21, WeightedLabelledTensor.zModEqVleft]; simp
    · exact ⟨_, submonoidMembership 0, fun ω x => by simp [hMulBound_29], fun _ _ _ _ h => absurd rfl h⟩
  · refine ⟨_, hT, by simp [PlanarTensorFamily.flatValue, withLpIdentity, WeightedLabelledTensor.zModIdentity_21], ?_, ?_⟩
    · rintro (l | ⟨⟩)
      · simpa [kernelPairing, h0] using hτ l
      · show ‖(0 : EuclideanPlane)‖ ≤ R; simpa using hR
    · have hs : τ.shift !₂[0, 0] = τ := by cases τ; simp [PlanarTensorFamily.shift, h0]
      exact (hs ▸ shiftGtAevalIdentity 0 τ).evalDistinct fun  l =>
        .inr ⟨.inr (.inl l), show τ.d l + !₂[0, 0] = τ.d l by rw [h0, add_zero]⟩

end ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
