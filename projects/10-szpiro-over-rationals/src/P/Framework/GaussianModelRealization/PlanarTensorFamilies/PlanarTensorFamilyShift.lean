module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.SupIdentity

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] (F : Flat)

theorem WeightedLabelledTensor.addIdentity_55 (a : WeightedLabelledTensor) (c : ℝ) (x) : (a.up c).totalWeight x = a.totalWeight x + c := (add_assoc _ _ _).symm

theorem WeightedLabelledTensor.ZXCondition.up {a b : WeightedLabelledTensor} (h : a.ZXCondition b) (c : ℝ) : (a.up c).ZXCondition (b.up c) :=
  Relation.ReflTransGen.lift (WeightedLabelledTensor.up · c) (fun a b ⟨S, hT, hw⟩ => ⟨S, hT, fun x x' h h' =>
    (a.addIdentity_55 c x).trans_le ((add_le_add_left (hw x x' h h') c).trans_eq (b.addIdentity_55 c x').symm)⟩) _ _ h

theorem WeightedLabelledTensor.zXConditionEq (G : ℝ) (a : WeightedLabelledTensor) (wt : ∀ v, a.X v → ℝ) (argumentInProof_399 : ℝ) (h : ∀ x, (a.withLabelsAndWeights a.y wt argumentInProof_399).totalWeight x = a.totalWeight x) :
    (a.withLabelsAndWeights a.y wt argumentInProof_399).ex F G = a.ex F G :=
  WeightedLabelledTensor.notNotIteTrueEq F G
    (WeightedLabelledTensor.ZXCondition.of_pullback id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun _ => by simp; rfl) fun z _ => (h z).le)
    (WeightedLabelledTensor.ZXCondition.of_pullback id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun _ => by simp; rfl) fun z _ => (h z).ge)

theorem WeightedLabelledTensor.shiftIdentity_6 (G : ℝ) (a : WeightedLabelledTensor) (c : EuclideanPlane) : (a.shift c).ex F G = a.ex F G := by
  by_cases h : a.T = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact (ite_eq_right h).trans ((congrArg (fun r => Real.exp (r / G)) (a.shiftEqZMod F h c)).trans
      (ite_eq_right h).symm)

theorem WeightedLabelledTensor.reflTransGenEq {F F' : Flat} (h : ExpMulCondition F F') (G : ℝ) (a : WeightedLabelledTensor) : a.ex F' G = a.reflectLabels.ex F G := by
  rw [WeightedLabelledTensor.ex, WeightedLabelledTensor.zModIdentity_65 h]
  rfl

theorem WeightedLabelledTensor.valueEqZero_84 (G : ℝ) {a : WeightedLabelledTensor} (h : a.T = 0) : a.ex F G = 0 := ite_eq_left h

def PlanarTensorFamily.shift (e : PlanarTensorFamily A) (p : EuclideanPlane) : PlanarTensorFamily A := { e with d := fun l => e.d l + p }

omit [Fintype A] in
theorem PlanarTensorFamily.Loc.shift {e e' : PlanarTensorFamily A} (h : e.Loc e') (p : EuclideanPlane) : (e.shift p).Loc (e'.shift p) :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, submonoidMembership_2 hK (· + p) id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, hw⟩

theorem inlIdentity_5 (s : ℝ) (t : PlanarTensorFamily B) (u : PlanarTensorFamily A) (k : B → A → ℚ) (z) :
    (kernelPairing s t u k).totalWeight z = t.totalWeight (fun l => z (.inl l)) + u.totalWeight fun l => z (.inr l) := PlanarTensorFamily.inlIdentity_4 t u z

private theorem shiftIdentity_18 (s : ℝ) (t : PlanarTensorFamily B) (u : PlanarTensorFamily A) (k : B → A → ℚ) (z) :
    (kernelPairing s t u k).T z = (((t.shift !₂[0, s]).mul u).natDegreeNeEval fun _ : Unit => Function.uncurry k).T () z :=
  (Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun _ _ => mul_assoc ..)

theorem shiftUncurry {s : ℝ} {t t' : PlanarTensorFamily B} {u u' : PlanarTensorFamily A} (h : t.Loc t') (h' : u.Loc u') (k : B → A → ℚ) :
    (kernelPairing s t u k).MatrixTranslateIsSymmPhaseCases (kernelPairing s t' u' k) := by
  obtain ⟨K, hK, hT, hw⟩ := ((h.shift !₂[0, s]).mul h').natDegreeNeEval fun _ : Unit => Function.uncurry k
  exact WeightedLabelledTensor.iffSubmonoid hK (fun x => (shiftIdentity_18 s t u k x).trans ((hT () x).trans
    (sum_congr rfl fun x' _ => congrArg _ (shiftIdentity_18 s t' u' k x').symm)))
    fun x x' h₀ => hw () x x' ((shiftIdentity_18 s t' u' k x').symm.trans_ne h₀)

theorem zXCondition_4 {s : ℝ} {t t' : PlanarTensorFamily B} {u u' : PlanarTensorFamily A} (h : t.ZXCondition t') (h' : u.ZXCondition u') (k : B → A → ℚ) :
    (kernelPairing s t u k).ZXCondition (kernelPairing s t' u' k) :=
  WeightedLabelledTensor.ZXCondition.trans (Relation.ReflTransGen.lift (kernelPairing s · u k)
      (fun _ _ h => shiftUncurry (PlanarTensorFamily.locIff.1 h).2 (PlanarTensorFamily.Loc.reflImpl u) k) _ _ h)
    (Relation.ReflTransGen.lift (kernelPairing s t' · k)
      (fun _ _ h => shiftUncurry (PlanarTensorFamily.Loc.reflImpl t') (PlanarTensorFamily.locIff.1 h).2 k) _ _ h')

theorem comapIdentity_10 (s : ℝ) (t : PlanarTensorFamily B) (u : PlanarTensorFamily A) (φ : B' → B) (ψ : A' → A) {k' : B' → A' → ℚ} {k : B → A → ℚ}
    (h : ∀ f : B → A → ℚ, ∑ β, ∑ α, k' β α * f (φ β) (ψ α) = ∑ β, ∑ α, k β α * f β α) :
    kernelPairing s (t.comap φ) (u.comap ψ) k' = kernelPairing s t u k := by
  refine congrArg (kernelPairing s t u k).withTensor (funext fun z => ?_)
  simp only [mul_assoc]
  exact h fun β α => t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)

theorem aevalIdentityIdentity_82 (s : ℝ) (t : PlanarTensorFamily B) (u : PlanarTensorFamily A) (k : B → A → ℚ) :
    kernelPairing s t u k = kernelPairing s t (u.natDegreeNeEval k) fun β β' => aevalIdentity_3 (β = β') := by
  refine congrArg (kernelPairing s t u k).withTensor (funext fun z => sum_congr rfl fun β _ => ?_)
  refine Eq.trans ?_ ((sum_congr rfl fun _ _ => mul_assoc ..).trans (aevalIdentityIdentity_7 β _)).symm
  exact ((mul_sum ..).trans (sum_congr rfl fun _ _ => (mul_left_comm ..).trans (mul_assoc ..).symm)).symm

theorem shiftUncurryLoc {s : ℝ} (t : PlanarTensorFamily B) {u : PlanarTensorFamily A} {u' : PlanarTensorFamily A'} {k : B → A → ℚ} {k' : B → A' → ℚ}
    (h : (u.natDegreeNeEval k).Loc (u'.natDegreeNeEval k')) : (kernelPairing s t u k).MatrixTranslateIsSymmPhaseCases (kernelPairing s t u' k') := by
  rw [aevalIdentityIdentity_82 s t u, aevalIdentityIdentity_82 s t u']
  exact shiftUncurry (PlanarTensorFamily.Loc.reflImpl t) h _

theorem addIdentity_217 (s : ℝ) (t : PlanarTensorFamily B) (u : PlanarTensorFamily A) (k : B → A → ℚ) (c c' : ℝ) :
    kernelPairing s (t.up c) (u.up c') k = (kernelPairing s t u k).up (c + c') :=
  congrArg ((kernelPairing s t u k).withLabelsAndWeights (kernelPairing s t u k).y (kernelPairing s t u k).wt) (add_add_add_comm ..)

theorem zXConditionGt (s : ℝ) (t : PlanarTensorFamily B) (u : PlanarTensorFamily A) (c : ℚ) (k : B → A → ℚ) :
    (kernelPairing s t u fun β α => c * k β α).ZXCondition (kernelPairing s t u k) := by
  refine (shiftUncurryLoc t (PlanarTensorFamily.Loc.locInProof_10 (e := u.natDegreeNeEval fun β α => c * k β α) (e' := u.natDegreeNeEval k) id
    (fun l _ _ h => h l rfl) (fun _ => c) (submonoidMembership c) (fun β x => ?_) fun _ _ _ => le_rfl)).evalDistinct
  exact (sum_congr rfl fun _ _ => mul_assoc ..).trans (mul_sum univ (fun α => k β α * u.T α x) c).symm

private theorem shiftGt_5 (s : ℝ) (t : PlanarTensorFamily B) (u : PlanarTensorFamily A) (k : B → A → ℚ) (p q : EuclideanPlane)
    (h : !₂[0, s] + p = q) (h' : p = !₂[0, -s] + q) :
    ((kernelPairing s t u k).shift p).ZXCondition ((kernelPairing (-s) u t fun α β => k β α).shift q) := by
  refine WeightedLabelledTensor.ZXCondition.of_pullback Sum.swap ?_ (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_) fun z _ => ?_
  · rintro (l | l)
    · exact (add_assoc ..).trans (congrArg _ h'.symm)
    · exact ((add_assoc ..).trans (congrArg _ h)).symm
  · rw [prod_const_one, one_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm ..)
  · refine ((inlIdentity_5 s t u k z).trans (Eq.symm ((inlIdentity_5 (-s) u t (fun α β => k β α) _).trans ?_))).le
    exact add_comm _ _

theorem addZeroFinCasesGt (G s : ℝ) (t : PlanarTensorFamily B) (u : PlanarTensorFamily A) (k : B → A → ℚ) :
    (kernelPairing s t u k).ex F G = (kernelPairing (-s) u t fun α β => k β α).ex F G := by
  have h : (!₂[0, s] : EuclideanPlane) + 0 = !₂[0, s] := add_zero _
  have h' : (0 : EuclideanPlane) = !₂[0, -s] + !₂[0, s] := by
    ext i
    fin_cases i <;> simp
  have h₂ := shiftGt_5 (-s) u t (fun α β => k β α) _ _ h'.symm (by rw [neg_neg, h])
  rw [neg_neg] at h₂
  rw [← WeightedLabelledTensor.shiftIdentity_6 F G _ 0, WeightedLabelledTensor.notNotIteTrueEq F G (shiftGt_5 s t u k _ _ h h') h₂, WeightedLabelledTensor.shiftIdentity_6]

theorem finCasesAddCommEq (s : ℝ) (t : PlanarTensorFamily B) (u : PlanarTensorFamily A) (k : B → A → ℚ) :
    (kernelPairing s t u k).reflectLabels = kernelPairing (-s) t.reflectLabels u.reflectLabels k := by
  refine congrArg (fun y => (kernelPairing s t u k).withLabelsAndWeights y (kernelPairing s t u k).wt (kernelPairing s t u k).weightOffset) (funext ?_)
  rintro (l | l)
  · change recInProof_2 (t.d l + !₂[0, s]) = recInProof_2 (t.d l) + !₂[0, -s]
    ext i
    fin_cases i <;> simp [recInProof_2, add_comm]
  · rfl

end ArithmeticProofFramework.FlatRealization
