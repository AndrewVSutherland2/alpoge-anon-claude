module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.Comap
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.AdjoinIdentityEqComap
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.Pi

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdUnivSuccAboveSumUnivSuccAboveTheory
open Flat (Vleft)

variable (F : Flat) {A : Type} [Fintype A]

theorem keyProdIteZero {a b : WeightedLabelledTensor} (ψ : (∀ v, a.X v) → ∀ v, b.X v)
    (hψ : ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → ψ x₁ v' = ψ x₂ v') (hT : ∀ x, a.T x = b.T (ψ x))
    (hw : ∀ x, a.T x ≠ 0 → a.totalWeight x ≤ b.totalWeight (ψ x)) : a.ZXCondition b := by
  refine (WeightedLabelledTensor.iffSubmonoid (K := fun x x' => aevalIdentity_3 (x' = ψ x)) (aevalIdentityMemSubmonoid b.y (fun v x x' => x' v = ψ x v)
    (fun v _ _ _ _ h h' => by simp only [hψ v _ _ h, h' v rfl]) fun _ _ => funext_iff) (fun x => ?_)
    fun x x' h h' => ?_).evalDistinct
  · rw [aevalIdentityIdentity_8, hT]
  · obtain rfl : x' = ψ x := aevalIdentityIffP.1 h'
    exact hw x (hT x ▸ h)

theorem zModBound_17 (a : WeightedLabelledTensor) (h0 : a.T ≠ 0) (v : a.V) (y : a.V → EuclideanPlane) (hy : ∀ u, u ≠ v → y u = a.y u) :
    (a.withLabelsAndWeights y a.wt a.weightOffset).flatValue F ≤ a.flatValue F + dist (a.y v) (y v) * Real.log (Fintype.card (a.X v)) := by
  have h := updateLeSSup F.toTensorValuation h0 a.y a.wt v (y v) univ fun _ _ => mem_univ _
  rw [F.d_eq_dist, card_univ, ← Function.eq_update_iff.2 ⟨rfl, hy⟩] at h
  change (polynomialGNonneg F.toTensorValuation y).sSupInProof_2 a.T a.wt + a.weightOffset ≤ (polynomialGNonneg F.toTensorValuation a.y).sSupInProof_2 a.T a.wt + a.weightOffset + _
  linarith

private theorem zModBound_36 {a b : WeightedLabelledTensor} (ha : a.T ≠ 0) (hb : b.T ≠ 0) {s : ℝ}
    (h : a.ex F 1 ≤ b.ex F 1 * Real.exp (s / 1)) : a.flatValue F ≤ b.flatValue F + s := by
  rw [WeightedLabelledTensor.expIdentity_20 F 1 ha, WeightedLabelledTensor.expIdentity_20 F 1 hb, ← Real.exp_add, Real.exp_le_exp] at h
  simpa only [div_one] using h

theorem recGtLeZMod {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : WeightedLabelledTensor) (h0 : a.T ≠ 0) (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → EuclideanPlane) {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) :
    (a.recGt v₀ c q).flatValue F ≤ a.flatValue F + Real.pi * R * Real.log (Fintype.card M) :=
  zModBound_36 F ((WeightedLabelledTensor.evalDistinct_6 a v₀ c q).lamNeZero h0) h0 (WeightedLabelledTensor.recGtLeExp F a v₀ c q hR hq one_pos)

theorem zModBound_12 (a : WeightedLabelledTensor) (h0 : a.T ≠ 0) (y y' : a.V → EuclideanPlane) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.withLabelsAndWeights (s • y + t • y') (s • w + t • w') (s * c + t * c')).flatValue F ≤
      s * (a.withLabelsAndWeights y w c).flatValue F + t * (a.withLabelsAndWeights y' w' c').flatValue F := by
  have h := (sSupGt F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  change (polynomialGNonneg F.toTensorValuation (s • y + t • y')).sSupInProof_2 a.T (s • w + t • w') ≤
    s * (polynomialGNonneg F.toTensorValuation y).sSupInProof_2 a.T w + t * (polynomialGNonneg F.toTensorValuation y').sSupInProof_2 a.T w' at h
  change (polynomialGNonneg F.toTensorValuation (s • y + t • y')).sSupInProof_2 a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((polynomialGNonneg F.toTensorValuation y).sSupInProof_2 a.T w + c) + t * ((polynomialGNonneg F.toTensorValuation y').sSupInProof_2 a.T w' + c')
  linarith

theorem eqUpdateIffEq (a : WeightedLabelledTensor) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.withLabelsAndWeights y w c = a.withLabelsAndWeights y' w' c' := by rw [hy, hw, hc]

theorem addIdentity_172 (s t : ℝ) : (!₂[0, s] : EuclideanPlane) + !₂[0, t] = !₂[0, s + t] := by
  ext i
  fin_cases i <;> simp

theorem mulIdentity_333 (s t : ℝ) : s • (!₂[0, t] : EuclideanPlane) = !₂[0, s * t] := by
  ext i
  fin_cases i <;> simp

theorem mulEqZero_9 : (!₂[0, 0] : EuclideanPlane) = 0 := by
  ext i
  fin_cases i <;> simp

theorem normEqS {s : ℝ} (hs : 0 ≤ s) : ‖(!₂[0, s] : EuclideanPlane)‖ = s := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]

def submoduleMatrixSubmodule (s : ℝ) (t u : PlanarTensorFamily A) : WeightedLabelledTensor := kernelPairing s t u fun β α => aevalIdentity_3 (β = α)

theorem zModIdentity_69 (s : ℝ) (t u : PlanarTensorFamily A) :
    (normalizedDiagPairing s t u).flatValue F + s * Real.log (Fintype.card A) = (submoduleMatrixSubmodule s t u).flatValue F :=
  (congrArg (· + _) (WeightedLabelledTensor.zModIdentity_21 F (submoduleMatrixSubmodule s t u) _)).trans (neg_add_cancel_right ..)

theorem inlIdentity_32 (s : ℝ) (t u : PlanarTensorFamily A) (z) :
    (submoduleMatrixSubmodule s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) :=
  sum_congr rfl fun β _ => (sum_congr rfl fun _ _ => mul_assoc ..).trans (aevalIdentityIdentity_7 β _)

theorem aevalIdentityIdentity_24 (ω : A) (z) : (PlanarTensorFamily.subInProof_9 A).T ω z = aevalIdentity_3 (z () = ω) := (aevalIdentityIdentity_5 1).trans (mul_one _)

theorem valueEqZero_217 (z) : (PlanarTensorFamily.subInProof_9 A).totalWeight z = 0 := (add_zero _).trans sum_const_zero

theorem valueNeZero_43 [Nonempty A] : ∃ ω, (PlanarTensorFamily.subInProof_9 A).T ω ≠ 0 :=
  ⟨Classical.arbitrary A, Function.ne_iff.2
    ⟨fun _ => Classical.arbitrary A, (aevalIdentityIdentity_24 ..).trans_ne (aevalIdentityIffP.2 rfl)⟩⟩

def cutOutInWeightGt (s : ℝ) (u : PlanarTensorFamily A) (ω : A) (x : ∀ v, u.X v) : ∀ v, (submoduleMatrixSubmodule s (PlanarTensorFamily.subInProof_9 A) u).X v := Sum.rec (fun _ => ω) x

theorem inlIdentitySumCongrEq (s : ℝ) (u : PlanarTensorFamily A) (ω x) : (submoduleMatrixSubmodule s (PlanarTensorFamily.subInProof_9 A) u).T (cutOutInWeightGt s u ω x) = u.T ω x :=
  (inlIdentity_32 ..).trans ((sum_congr rfl fun _ _ => congrArg (· * _) (aevalIdentityIdentity_24 ..)).trans (aevalIdentityIdentity_7 _ _))

theorem inlIdentityZeroAddEq (s : ℝ) (u : PlanarTensorFamily A) (ω x) : (submoduleMatrixSubmodule s (PlanarTensorFamily.subInProof_9 A) u).totalWeight (cutOutInWeightGt s u ω x) = u.totalWeight x :=
  (inlIdentity_5 ..).trans ((congrArg (· + _) (valueEqZero_217 _)).trans (zero_add _))

theorem valueNeZero_56 (s : ℝ) {u : PlanarTensorFamily A} (hu : ∃ ω, u.T ω ≠ 0) : (submoduleMatrixSubmodule s (PlanarTensorFamily.subInProof_9 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  exact Function.ne_iff.2 ⟨cutOutInWeightGt s u ω x, (inlIdentitySumCongrEq ..).trans_ne hx⟩

section cutAndInteriorCoordinates
variable (s : ℝ) (u : PlanarTensorFamily A) (m : ℕ)

def indexNodePow : WeightedLabelledTensor := IteNeRightIffFlatTheory.pi fun _ : Fin m => submoduleMatrixSubmodule s (PlanarTensorFamily.subInProof_9 A) u

variable {m} in
def indexNodePowCoords (ω : Fin m → A) (x : Fin m → ∀ v, u.X v) : ∀ v, (indexNodePow s u m).X v :=
  fun p => cutOutInWeightGt s u (ω p.1) (x p.1) p.2

theorem indexNodePowEqProd (ω x) : (indexNodePow s u m).T (indexNodePowCoords s u ω x) = ∏ p, u.T (ω p) (x p) :=
  Fintype.prod_congr (fun p => (submoduleMatrixSubmodule s (PlanarTensorFamily.subInProof_9 A) u).T (cutOutInWeightGt s u (ω p) (x p))) _ fun p => inlIdentitySumCongrEq s u (ω p) (x p)

theorem indexNodePowEqSum (ω x) : (indexNodePow s u m).totalWeight (indexNodePowCoords s u ω x) = ∑ p, u.totalWeight (x p) :=
  (IteNeRightIffFlatTheory.totalWeight_pi ..).trans (sum_congr rfl fun p _ => inlIdentityZeroAddEq s u (ω p) (x p))

variable {u}
theorem indexNodePowNeZero (hu : ∃ ω, u.T ω ≠ 0) : (indexNodePow s u m).T ≠ 0 := IteNeRightIffFlatTheory.T_pi_ne_zero fun _ => valueNeZero_56 s hu

theorem flatValue_indexNodePow (hu : ∃ ω, u.T ω ≠ 0) : (indexNodePow s u m).flatValue F = m * (submoduleMatrixSubmodule s (PlanarTensorFamily.subInProof_9 A) u).flatValue F := by
  rw [indexNodePow, IteNeRightIffFlatTheory.val_pi F _ fun _ => valueNeZero_56 s hu, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
end cutAndInteriorCoordinates

theorem zModEqLog [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (submoduleMatrixSubmodule s (PlanarTensorFamily.subInProof_9 A) (PlanarTensorFamily.subInProof_9 A)).flatValue F = s * Real.log (Fintype.card A) := by
  have h := oneIdentity_13 (A := A) F hs 1
  rw [WeightedLabelledTensor.expIdentity_20 F 1 (a := normalizedDiagPairing s _ _) (valueNeZero_56 s valueNeZero_43), div_one, Real.exp_eq_one_iff] at h
  rw [← zModIdentity_69, h, zero_add]

end ArithmeticProofFramework.FlatRealization.ProdUnivSuccAboveSumUnivSuccAboveTheory
