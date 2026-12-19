module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.SupIdentity

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] (F : Flat)

theorem WeightedLabelledTensor.addIdentity_55 (a : WeightedLabelledTensor) (c : ℝ) (x) : (a.up c).totalWeight x = a.totalWeight x + c := by
  exact (add_assoc _ _ _).symm

theorem WeightedLabelledTensor.ZXCondition.up {a b : WeightedLabelledTensor} (h : a.ZXCondition b) (c : ℝ) : (a.up c).ZXCondition (b.up c) :=
  Relation.ReflTransGen.lift (fun a : WeightedLabelledTensor => a.up c)
    (fun _ _ ⟨S, hT, hw⟩ => ⟨S, hT, fun x x' h0 hz => by
      rw [WeightedLabelledTensor.addIdentity_55, WeightedLabelledTensor.addIdentity_55]; linarith [hw x x' h0 hz]⟩) _ _ h

theorem WeightedLabelledTensor.zXConditionEq (G : ℝ) (a : WeightedLabelledTensor) (wt : ∀ v, a.X v → ℝ) (argumentInProof_399 : ℝ)
    (h : ∀ x, (a.withLabelsAndWeights a.y wt argumentInProof_399).totalWeight x = a.totalWeight x) : (a.withLabelsAndWeights a.y wt argumentInProof_399).ex F G = a.ex F G :=
  notNotIteTrueEq F G
    (ZXCondition.of_pullback id (fun _ => rfl) (fun _ _ => 1) (fun _ x => x) (fun _ => by simp [withLabelsAndWeights])
      fun x _ => (h x).le)
    (ZXCondition.of_pullback id (fun _ => rfl) (fun _ _ => 1) (fun _ x => x) (fun _ => by simp [withLabelsAndWeights])
      fun x _ => (h x).ge)

theorem WeightedLabelledTensor.shiftIdentity_6 (G : ℝ) (a : WeightedLabelledTensor) (c : EuclideanPlane) : (a.shift c).ex F G = a.ex F G := by
  show (if a.T = 0 then _ else _) = _; unfold ex; split_ifs with h; rfl; rw [shiftEqZMod F a h]

theorem WeightedLabelledTensor.reflTransGenEq {F F' : Flat} (h : ExpMulCondition F F') (G : ℝ) (a : WeightedLabelledTensor) :
    a.ex F' G = a.reflectLabels.ex F G := by
  unfold ex; show _ = if a.T = 0 then _ else _; split_ifs; rfl; rw [zModIdentity_65 h a]

theorem WeightedLabelledTensor.valueEqZero_84 (G : ℝ) {a : WeightedLabelledTensor} (h : a.T = 0) : a.ex F G = 0 :=
  valueEqZero_147 F G h

def PlanarTensorFamily.shift (e : PlanarTensorFamily A) (p : EuclideanPlane) : PlanarTensorFamily A := { e with d := fun l => e.d l + p }

omit [Fintype A] in
theorem PlanarTensorFamily.Loc.shift {e e' : PlanarTensorFamily A} (h : e.Loc e') (p : EuclideanPlane) : (e.shift p).Loc (e'.shift p) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  exact ⟨K, submonoidMembership_2 hK (· + p) id id (fun v _ _ h => h v rfl) (fun v _ _ h => h v rfl), hT, hw⟩

theorem inlIdentity_5 (s : ℝ) (t : PlanarTensorFamily B) (u : PlanarTensorFamily A) (k : B → A → ℚ) (z) :
    (kernelPairing s t u k).totalWeight z = t.totalWeight (fun l => z (.inl l)) + u.totalWeight fun l => z (.inr l) :=
  PlanarTensorFamily.inlIdentity_4 t u z

private theorem shiftIdentity_18 (s : ℝ) (t : PlanarTensorFamily B) (u : PlanarTensorFamily A) (k : B → A → ℚ) (z) :
    (kernelPairing s t u k).T z =
      (((t.shift !₂[0, s]).mul u).natDegreeNeEval fun _ : Unit => Function.uncurry k).T () z := by
  simp only [kernelPairing, PlanarTensorFamily.natDegreeNeEval, PlanarTensorFamily.mul, PlanarTensorFamily.shift, Fintype.sum_prod_type, Function.uncurry_apply_pair,
    mul_assoc]

theorem shiftUncurry {s : ℝ} {t t' : PlanarTensorFamily B} {u u' : PlanarTensorFamily A} (h : t.Loc t') (h' : u.Loc u')
    (k : B → A → ℚ) : (kernelPairing s t u k).MatrixTranslateIsSymmPhaseCases (kernelPairing s t' u' k) := by
  obtain ⟨K, hK, hT, hw⟩ := ((h.shift !₂[0, s]).mul h').natDegreeNeEval fun _ : Unit => Function.uncurry k
  exact WeightedLabelledTensor.iffSubmonoid hK (fun x => by simp only [shiftIdentity_18]; exact hT () x)
    fun x x' h0 => hw () x x' (by simpa only [shiftIdentity_18] using h0)

theorem zXCondition_4 {s : ℝ} {t t' : PlanarTensorFamily B} {u u' : PlanarTensorFamily A} (h : t.ZXCondition t') (h' : u.ZXCondition u')
    (k : B → A → ℚ) : (kernelPairing s t u k).ZXCondition (kernelPairing s t' u' k) :=
  (Relation.ReflTransGen.lift (kernelPairing s · u k)
    (fun _ _ hs => shiftUncurry (PlanarTensorFamily.locIff.1 hs).2 (.reflImpl u) k) _ _ h).trans
  (Relation.ReflTransGen.lift (kernelPairing s t' · k)
    (fun _ _ hs => shiftUncurry (.reflImpl t') (PlanarTensorFamily.locIff.1 hs).2 k) _ _ h')

theorem comapIdentity_10 (s : ℝ) (t : PlanarTensorFamily B) (u : PlanarTensorFamily A) (φ : B' → B) (ψ : A' → A)
    {k' : B' → A' → ℚ} {k : B → A → ℚ}
    (h : ∀ f : B → A → ℚ, ∑ β, ∑ α, k' β α * f (φ β) (ψ α) = ∑ β, ∑ α, k β α * f β α) :
    kernelPairing s (t.comap φ) (u.comap ψ) k' = kernelPairing s t u k := by
  show (kernelPairing s t u k).withTensor _ = (kernelPairing s t u k).withTensor (kernelPairing s t u k).T
  congr 1; funext z
  simpa only [kernelPairing, PlanarTensorFamily.comap, mul_assoc] using
    h fun β α => t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)

theorem aevalIdentityIdentity_82 (s : ℝ) (t : PlanarTensorFamily B) (u : PlanarTensorFamily A) (k : B → A → ℚ) :
    kernelPairing s t u k = kernelPairing s t (u.natDegreeNeEval k) fun β β' => aevalIdentity_3 (β = β') := by
  show (kernelPairing s t u k).withTensor (kernelPairing s t u k).T = (kernelPairing s t u k).withTensor _
  congr 1; funext z
  simp only [kernelPairing, PlanarTensorFamily.natDegreeNeEval, mul_assoc, aevalIdentityIdentity_7]
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem shiftUncurryLoc {s : ℝ} (t : PlanarTensorFamily B) {u : PlanarTensorFamily A} {u' : PlanarTensorFamily A'} {k : B → A → ℚ}
    {k' : B → A' → ℚ} (h : (u.natDegreeNeEval k).Loc (u'.natDegreeNeEval k')) : (kernelPairing s t u k).MatrixTranslateIsSymmPhaseCases (kernelPairing s t u' k') := by
  rw [aevalIdentityIdentity_82 s t u k, aevalIdentityIdentity_82 s t u' k']; exact shiftUncurry (.reflImpl t) h _

theorem addIdentity_217 (s : ℝ) (t : PlanarTensorFamily B) (u : PlanarTensorFamily A) (k : B → A → ℚ) (c c' : ℝ) :
    kernelPairing s (t.up c) (u.up c') k = (kernelPairing s t u k).up (c + c') := by
  simp only [kernelPairing, PlanarTensorFamily.up, WeightedLabelledTensor.up]; congr 1; ring

theorem zXConditionGt (s : ℝ) (t : PlanarTensorFamily B) (u : PlanarTensorFamily A) (c : ℚ) (k : B → A → ℚ) :
    (kernelPairing s t u fun β α => c * k β α).ZXCondition (kernelPairing s t u k) :=
  WeightedLabelledTensor.MatrixTranslateIsSymmPhaseCases.evalDistinct <| shiftUncurryLoc t <| PlanarTensorFamily.Loc.locInProof_10 id (fun l _ _ hx => hx l rfl) (fun _ => c)
    (submonoidMembership c) (fun _ _ => by simp only [PlanarTensorFamily.natDegreeNeEval, Finset.mul_sum, mul_assoc, id])
    fun _ _ _ => le_rfl

private theorem shiftGt_5 (s : ℝ) (t : PlanarTensorFamily B) (u : PlanarTensorFamily A) (k : B → A → ℚ) (p q : EuclideanPlane)
    (h : !₂[0, s] + p = q) (h' : p = !₂[0, -s] + q) :
    ((kernelPairing s t u k).shift p).ZXCondition ((kernelPairing (-s) u t fun α β => k β α).shift q) := by
  refine WeightedLabelledTensor.ZXCondition.of_pullback Sum.swap (fun v => ?_) (fun _ _ => 1)
    (fun | .inl _, x => x | .inr _, x => x) (fun z => ?_) fun z _ => ?_
  · rcases v with l | l
    · simp [WeightedLabelledTensor.shift, WeightedLabelledTensor.withLabelsAndWeights, kernelPairing, h', add_assoc]
    · simp [WeightedLabelledTensor.shift, WeightedLabelledTensor.withLabelsAndWeights, kernelPairing, ← h, add_assoc]
  · rw [prod_const_one, one_mul]; dsimp only [WeightedLabelledTensor.shift, WeightedLabelledTensor.withLabelsAndWeights, kernelPairing, Sum.swap_inl, Sum.swap_inr]
    rw [Finset.sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · refine le_of_eq (Eq.trans ?_ (inlIdentity_5 (-s) u t (fun α β => k β α) _).symm)
    exact (inlIdentity_5 s t u k z).trans (add_comm _ _)

theorem addZeroFinCasesGt (G s : ℝ) (t : PlanarTensorFamily B) (u : PlanarTensorFamily A) (k : B → A → ℚ) :
    (kernelPairing s t u k).ex F G = (kernelPairing (-s) u t fun α β => k β α).ex F G := by
  have h₁ := shiftGt_5 s t u k 0 !₂[0, s] (by simp) (by ext i; fin_cases i <;> simp)
  have h₂ := shiftGt_5 (-s) u t (fun α β => k β α) !₂[0, s] 0
    (by ext i; fin_cases i <;> simp) (by simp)
  rw [neg_neg] at h₂
  rw [← WeightedLabelledTensor.shiftIdentity_6 F G (kernelPairing s t u k) 0,
    ← WeightedLabelledTensor.shiftIdentity_6 F G (kernelPairing (-s) u t fun α β => k β α) !₂[0, s]]
  exact WeightedLabelledTensor.notNotIteTrueEq F G h₁ h₂

theorem finCasesAddCommEq (s : ℝ) (t : PlanarTensorFamily B) (u : PlanarTensorFamily A) (k : B → A → ℚ) :
    (kernelPairing s t u k).reflectLabels = kernelPairing (-s) t.reflectLabels u.reflectLabels k := by
  simp only [WeightedLabelledTensor.reflectLabels, WeightedLabelledTensor.withLabelsAndWeights, kernelPairing, PlanarTensorFamily.reflectLabels]; congr 1; funext v
  rcases v with l | l <;> simp [recInProof_2]
  ext i; fin_cases i <;> simp [add_comm]

end ArithmeticProofFramework.FlatRealization
