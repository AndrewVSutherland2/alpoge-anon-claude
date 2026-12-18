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
  simp only [PlanarTensorFamily.rescale, PlanarTensorFamily.up, mul_add]
  rfl

theorem evalIffIdentity_6 (t : ℝ) : (PlanarTensorFamily.subInProof_9 A).rescale t = PlanarTensorFamily.subInProof_9 A := by
  simp only [PlanarTensorFamily.subInProof_9, PlanarTensorFamily.rescale, smul_zero, mul_zero]

theorem idealMembershipEqZero : (PlanarTensorFamily.subInProof_9 A).labelRadius = 0 := by
  simp only [PlanarTensorFamily.labelRadius, PlanarTensorFamily.subInProof_9, norm_zero, ciSup_const]

theorem pi_up {P : Type} [Fintype P] {B : P → Type} (e : ∀ p, PlanarTensorFamily (B p)) (c : P → ℝ) :
    (PlanarTensorFamily.pi fun p => (e p).up (c p)) = (PlanarTensorFamily.pi e).up (∑ p, c p) := by
  simp only [PlanarTensorFamily.pi, PlanarTensorFamily.up, sum_add_distrib]
  rfl

theorem valueNeZero_43 [Nonempty A] : ∃ ω, (PlanarTensorFamily.subInProof_9 A).T ω ≠ 0 :=
  ⟨Classical.arbitrary A, fun h => one_ne_zero (α := ℚ) <| by
    have := congrFun h fun _ => Classical.arbitrary A
    simp only [PlanarTensorFamily.subInProof_9, ite_true] at this
    exact this⟩

theorem valueNeZero_156 (s : ℝ) {u : PlanarTensorFamily A} (hu : ∃ ω, u.T ω ≠ 0) :
    (normalizedDiagPairing s (PlanarTensorFamily.subInProof_9 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  intro h0
  have := congrFun h0 (Sum.rec (fun _ => ω) x)
  simp only [normalizedDiagPairing, kernelPairing, WeightedLabelledTensor.up, PlanarTensorFamily.subInProof_9] at this
  classical
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true] at this
  exact hx this

theorem evalIffIdentity_11 (s t : ℝ) (τ u : PlanarTensorFamily A) :
    normalizedDiagPairing (t * s) (τ.rescale t) (u.rescale t) = (normalizedDiagPairing s τ u).rescale t := by
  unfold normalizedDiagPairing kernelPairing WeightedLabelledTensor.up WeightedLabelledTensor.rescale WeightedLabelledTensor.withLabelsAndWeights PlanarTensorFamily.rescale
  congr 1
  · funext v
    rcases v with l | l
    · ext i
      fin_cases i <;> simp
    · rfl
  · funext v
    rcases v <;> rfl
  · dsimp only
    ring

theorem evalIffEqZMod (hF : F.IsPositivelyHomogeneous) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (τ u : PlanarTensorFamily A) :
    (normalizedDiagPairing (t * s) (τ.rescale t) (u.rescale t)).flatValue F = t * (normalizedDiagPairing s τ u).flatValue F := by
  rw [evalIffIdentity_11, WeightedLabelledTensor.evalIffEqZMod_2 F hF _ ht]

theorem zModIdentity_86 (s c : ℝ) (τ u : PlanarTensorFamily A) :
    (normalizedDiagPairing s (τ.up c) u).flatValue F = (normalizedDiagPairing s τ u).flatValue F + c := by
  rw [← WeightedLabelledTensor.zModIdentity_21]
  congr 1
  unfold normalizedDiagPairing kernelPairing WeightedLabelledTensor.up PlanarTensorFamily.up
  congr 1
  dsimp only
  ring

theorem evalIffEqMvPolynomial (hF : F.IsPositivelyHomogeneous) {t : ℝ} (ht : 0 ≤ t) (τ : PlanarTensorFamily A) :
    (τ.rescale t).flatValue F = t * τ.flatValue F := by
  simpa only [PlanarTensorFamily.flatValue, mul_zero, evalIffIdentity_6] using evalIffEqZMod F hF 0 ht τ (PlanarTensorFamily.subInProof_9 A)

theorem mvPolynomialIdentity_114 (c : ℝ) (τ : PlanarTensorFamily A) : (τ.up c).flatValue F = τ.flatValue F + c :=
  zModIdentity_86 F 0 c τ (PlanarTensorFamily.subInProof_9 A)

theorem expIdentity_7 {a : WeightedLabelledTensor} (h : a.T ≠ 0) (G : ℝ) : a.ex F G = Real.exp (a.flatValue F / G) :=
  WeightedLabelledTensor.expIdentity_20 F G h

theorem zModEqZero_6 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (normalizedDiagPairing s (PlanarTensorFamily.subInProof_9 A) (PlanarTensorFamily.subInProof_9 A)).flatValue F = 0 := by
  have h := oneIdentity_13 (A := A) F hs 1
  rwa [expIdentity_7 F (valueNeZero_156 s (valueNeZero_43 (A := A))), Real.exp_eq_one_iff, div_one] at h

theorem zModBound_11 (s : ℝ) {τ u : PlanarTensorFamily A} (h : (normalizedDiagPairing s τ u).T ≠ 0) (hu : ∃ ω, u.T ω ≠ 0)
    (hτ : (normalizedDiagPairing 0 τ (PlanarTensorFamily.subInProof_9 A)).T ≠ 0) :
    (normalizedDiagPairing s τ u).flatValue F ≤ (normalizedDiagPairing s (PlanarTensorFamily.subInProof_9 A) u).flatValue F + τ.flatValue F := by
  refine (WeightedLabelledTensor.ZXCondition.zModBound F (zXConditionShift_2 s τ u) h).trans_eq ?_
  rw [WeightedLabelledTensor.submatrixIdentity_7 F (b := (normalizedDiagPairing 0 τ _).shift !₂[0, s]) (valueNeZero_156 s hu) hτ,
    WeightedLabelledTensor.shiftEqZMod F _ hτ]
  rfl

private theorem zModBound_33 (a : WeightedLabelledTensor) (h0 : a.T ≠ 0) (y y' : a.V → EuclideanPlane) (w w' : ∀ v, a.X v → ℝ)
    (c c' : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.withLabelsAndWeights (s • y + t • y') (s • w + t • w') (s * c + t * c')).flatValue F ≤
      s * (a.withLabelsAndWeights y w c).flatValue F + t * (a.withLabelsAndWeights y' w' c').flatValue F := by
  have := (sSupGt F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
  show (polynomialGNonneg F.toTensorValuation (s • y + t • y')).sSupInProof_2 a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((polynomialGNonneg F.toTensorValuation y).sSupInProof_2 a.T w + c) + t * ((polynomialGNonneg F.toTensorValuation y').sSupInProof_2 a.T w' + c')
  linarith

private theorem eqUpdateIffEq (a : WeightedLabelledTensor) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.withLabelsAndWeights y w c = a.withLabelsAndWeights y' w' c' := by
  subst hy hw hc
  rfl

theorem evalIffBound_3 {τ u : PlanarTensorFamily A} (h : (normalizedDiagPairing 0 τ u).T ≠ 0) (s s' a a' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (normalizedDiagPairing ((1 - θ) * s + θ * s') τ (u.rescale ((1 - θ) * a + θ * a'))).flatValue F ≤
      (1 - θ) * (normalizedDiagPairing s τ (u.rescale a)).flatValue F + θ * (normalizedDiagPairing s' τ (u.rescale a')).flatValue F := by
  refine (congrArg (WeightedLabelledTensor.flatValue F) ?_).trans_le <| zModBound_33 F (normalizedDiagPairing 0 τ u) h
    (normalizedDiagPairing s τ (u.rescale a)).y (normalizedDiagPairing s' τ (u.rescale a')).y (normalizedDiagPairing s τ (u.rescale a)).wt
    (normalizedDiagPairing s' τ (u.rescale a')).wt (normalizedDiagPairing s τ (u.rescale a)).weightOffset (normalizedDiagPairing s' τ (u.rescale a')).weightOffset
    (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  refine eqUpdateIffEq (normalizedDiagPairing 0 τ u) ?_ ?_ ?_
  · funext v
    rcases v with l | l
    · change τ.d l + !₂[0, (1 - θ) * s + θ * s'] =
        (1 - θ) • (τ.d l + !₂[0, s]) + θ • (τ.d l + !₂[0, s'])
      ext i
      fin_cases i <;> simp <;> ring
    · change ((1 - θ) * a + θ * a') • u.d l = (1 - θ) • (a • u.d l) + θ • (a' • u.d l)
      rw [smul_smul, smul_smul, add_smul]
  · funext v x
    rcases v with l | l
    · change τ.wt l x = (1 - θ) * τ.wt l x + θ * τ.wt l x
      ring
    · change ((1 - θ) * a + θ * a') * u.wt l x = (1 - θ) * (a * u.wt l x) + θ * (a' * u.wt l x)
      ring
  · dsimp only [normalizedDiagPairing, kernelPairing, WeightedLabelledTensor.up, PlanarTensorFamily.rescale]
    ring

end ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory
