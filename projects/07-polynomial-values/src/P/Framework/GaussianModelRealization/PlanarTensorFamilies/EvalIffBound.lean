module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory

variable {A : Type} [Fintype A] (F : Flat)

omit [Fintype A] in
theorem evalIffIdentity (e : PlanarTensorFamily A) (a b : ℝ) : (e.rescale a).rescale b = e.rescale (b * a) := by
  simp only [PlanarTensorFamily.rescale, smul_smul, mul_assoc]

omit [Fintype A] in
theorem onePointIdentity_2 (e : PlanarTensorFamily A) : e.up 0 = e := by
  simp only [PlanarTensorFamily.up, add_zero]

omit [Fintype A] in
theorem evalIffIdentity_14 (e : PlanarTensorFamily A) (c t : ℝ) : (e.up c).rescale t = (e.rescale t).up (t * c) := by
  simp only [PlanarTensorFamily.up, PlanarTensorFamily.rescale, mul_add]
  rfl

theorem evalIffIdentity_6 (t : ℝ) : (PlanarTensorFamily.subInProof_9 A).rescale t = PlanarTensorFamily.subInProof_9 A := by
  simp only [PlanarTensorFamily.subInProof_9, PlanarTensorFamily.rescale, smul_zero, mul_zero]

theorem idealMembershipEqZero : (PlanarTensorFamily.subInProof_9 A).labelRadius = 0 := by
  simp [PlanarTensorFamily.subInProof_9, PlanarTensorFamily.labelRadius]

theorem pi_up {P : Type} [Fintype P] {B : P → Type} (e : ∀ p, PlanarTensorFamily (B p)) (c : P → ℝ) :
    (PlanarTensorFamily.pi fun p => (e p).up (c p)) = (PlanarTensorFamily.pi e).up (∑ p, c p) := by
  simp only [PlanarTensorFamily.pi, PlanarTensorFamily.up, sum_add_distrib]
  rfl

theorem valueNeZero_43 [Nonempty A] : ∃ ω, (PlanarTensorFamily.subInProof_9 A).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty A›
  refine ⟨ω, fun h => ?_⟩
  have h1 : (PlanarTensorFamily.subInProof_9 A).T ω (fun _ => ω) = 0 := congrFun h _
  simp [PlanarTensorFamily.subInProof_9] at h1

theorem valueNeZero_156 (s : ℝ) {u : PlanarTensorFamily A} (hu : ∃ ω, u.T ω ≠ 0) : (normalizedDiagPairing s (PlanarTensorFamily.subInProof_9 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  refine fun h => hx ?_
  have h1 : (normalizedDiagPairing s (PlanarTensorFamily.subInProof_9 A) u).T (Sum.rec (fun _ => ω) x) = 0 := congrFun h _
  simp only [normalizedDiagPairing, kernelPairing, WeightedLabelledTensor.up, PlanarTensorFamily.subInProof_9, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at h1
  rw [sum_eq_single ω (fun β _ hβ => by simp [hβ.symm]) (by simp), sum_eq_single ω
    (fun β _ hβ => by simp [hβ.symm]) (by simp)] at h1
  simpa using h1

theorem evalIffIdentity_11 (s t : ℝ) (τ u : PlanarTensorFamily A) : normalizedDiagPairing (t * s) (τ.rescale t) (u.rescale t) = (normalizedDiagPairing s τ u).rescale t := by
  simp only [normalizedDiagPairing, kernelPairing, WeightedLabelledTensor.up, WeightedLabelledTensor.rescale, WeightedLabelledTensor.withLabelsAndWeights, PlanarTensorFamily.rescale]
  congr 1
  · funext v
    cases v with
    | inl l => ext i; fin_cases i <;> simp
    | inr l => rfl
  · funext v
    cases v <;> rfl
  · ring

theorem evalIffEqZMod (hF : F.IsPositivelyHomogeneous) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (τ u : PlanarTensorFamily A) :
    (normalizedDiagPairing (t * s) (τ.rescale t) (u.rescale t)).flatValue F = t * (normalizedDiagPairing s τ u).flatValue F := by
  rw [evalIffIdentity_11, WeightedLabelledTensor.evalIffEqZMod_2 F hF _ ht]

theorem zModIdentity_86 (s c : ℝ) (τ u : PlanarTensorFamily A) : (normalizedDiagPairing s (τ.up c) u).flatValue F = (normalizedDiagPairing s τ u).flatValue F + c := by
  rw [← WeightedLabelledTensor.zModIdentity_21]
  congr 1
  simp only [normalizedDiagPairing, kernelPairing, WeightedLabelledTensor.up, PlanarTensorFamily.up]
  congr 1
  ring

theorem evalIffEqMvPolynomial (hF : F.IsPositivelyHomogeneous) {t : ℝ} (ht : 0 ≤ t) (τ : PlanarTensorFamily A) : (τ.rescale t).flatValue F = t * τ.flatValue F := by
  have h := evalIffEqZMod F hF 0 ht τ (PlanarTensorFamily.subInProof_9 A)
  rwa [mul_zero, evalIffIdentity_6] at h

theorem mvPolynomialIdentity_114 (c : ℝ) (τ : PlanarTensorFamily A) : (τ.up c).flatValue F = τ.flatValue F + c := zModIdentity_86 F 0 c τ _

theorem expIdentity_7 {a : WeightedLabelledTensor} (h : a.T ≠ 0) (G : ℝ) : a.ex F G = Real.exp (a.flatValue F / G) := by simp [WeightedLabelledTensor.ex, h]

theorem zModEqZero_6 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) : (normalizedDiagPairing s (PlanarTensorFamily.subInProof_9 A) (PlanarTensorFamily.subInProof_9 A)).flatValue F = 0 := by
  have h := oneIdentity_13 (A := A) F hs 1
  rwa [expIdentity_7 F (valueNeZero_156 s valueNeZero_43), div_one, Real.exp_eq_one_iff] at h

theorem zModBound_11 (s : ℝ) {τ u : PlanarTensorFamily A} (h : (normalizedDiagPairing s τ u).T ≠ 0) (hu : ∃ ω, u.T ω ≠ 0)
    (hτ : (normalizedDiagPairing 0 τ (PlanarTensorFamily.subInProof_9 A)).T ≠ 0) :
    (normalizedDiagPairing s τ u).flatValue F ≤ (normalizedDiagPairing s (PlanarTensorFamily.subInProof_9 A) u).flatValue F + τ.flatValue F := by
  have cut := WeightedLabelledTensor.ZXCondition.zModBound F (zXConditionShift_2 s τ u) h
  rwa [WeightedLabelledTensor.submatrixIdentity_7 F (valueNeZero_156 s hu) (by exact hτ), WeightedLabelledTensor.shiftEqZMod F _ hτ] at cut

theorem zModBound_12 (a : WeightedLabelledTensor) (h : a.T ≠ 0) (y y' : a.V → EuclideanPlane) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (a.withLabelsAndWeights ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).flatValue F ≤
      (1 - θ) * (a.withLabelsAndWeights y w c).flatValue F + θ * (a.withLabelsAndWeights y' w' c').flatValue F := by
  have key := WeightedLabelledTensor.addLePow_11 F a y y' w w' c c' hθ one_pos
  rw [expIdentity_7 F (by exact h), expIdentity_7 F (by exact h), expIdentity_7 F (by exact h), ← Real.exp_mul, ← Real.exp_mul,
    ← Real.exp_add, Real.exp_le_exp] at key
  simpa only [div_one, mul_comm] using key

theorem evalIffBound_3 {τ u : PlanarTensorFamily A} (h : (normalizedDiagPairing 0 τ u).T ≠ 0) (s s' a a' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (normalizedDiagPairing ((1 - θ) * s + θ * s') τ (u.rescale ((1 - θ) * a + θ * a'))).flatValue F ≤
      (1 - θ) * (normalizedDiagPairing s τ (u.rescale a)).flatValue F + θ * (normalizedDiagPairing s' τ (u.rescale a')).flatValue F := by
  refine le_of_eq_of_le ?_ (zModBound_12 F (normalizedDiagPairing 0 τ u) h (normalizedDiagPairing s τ (u.rescale a)).y (normalizedDiagPairing s' τ (u.rescale a')).y
    (normalizedDiagPairing s τ (u.rescale a)).wt (normalizedDiagPairing s' τ (u.rescale a')).wt (normalizedDiagPairing s τ (u.rescale a)).weightOffset (normalizedDiagPairing s' τ (u.rescale a')).weightOffset hθ)
  congr 1
  simp only [normalizedDiagPairing, kernelPairing, WeightedLabelledTensor.up, WeightedLabelledTensor.withLabelsAndWeights, PlanarTensorFamily.rescale]
  congr 1
  · funext v
    cases v with
    | inl l =>
      change _ = (1 - θ) • (τ.d l + !₂[0, s]) + θ • (τ.d l + !₂[0, s'])
      ext i
      fin_cases i <;> simp <;> ring
    | inr l =>
      change _ = (1 - θ) • a • u.d l + θ • a' • u.d l
      simp [add_smul, smul_smul]
  · funext v x
    cases v with
    | inl l =>
      change τ.wt l x = (1 - θ) * τ.wt l x + θ * τ.wt l x
      ring
    | inr l =>
      change _ * u.wt l x = (1 - θ) * (a * u.wt l x) + θ * (a' * u.wt l x)
      ring
  · ring

end ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory
