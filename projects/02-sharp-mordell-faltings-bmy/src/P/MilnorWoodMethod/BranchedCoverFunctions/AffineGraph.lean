import P.MilnorWoodMethod.RemovableSingularities.ExpEqDetIdentity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

variable {n : ℕ}

def affineGraph (a : Space (n + 1)) (z : Space n) : Space (n + 1) := Fin.cons (a 0 + ∑ i : Fin n, a i.succ * z i) z

theorem tailEqZ (a : Space (n + 1)) (z : Space n) : Fin.tail (affineGraph a z) = z := by
  simp [affineGraph]

theorem differentiableInProof_3 (a : Space (n + 1)) : Differentiable ℂ (affineGraph a) := by
  refine differentiable_pi.2 (Fin.cases ?_ fun i => ?_)
  · simp only [affineGraph, Fin.cons_zero]; fun_prop
  · simp only [affineGraph, Fin.cons_succ]; fun_prop

theorem differentiableGt_4 (z : Space n) : Differentiable ℂ fun a : Space (n + 1) => affineGraph a z := by
  refine differentiable_pi.2 (Fin.cases ?_ fun i => ?_)
  · simp only [affineGraph, Fin.cons_zero]; fun_prop
  · simp only [affineGraph, Fin.cons_succ]; fun_prop

theorem singleIdentity_65 (ξ : Space (n + 1)) : affineGraph (Pi.single 0 (ξ 0)) (Fin.tail ξ) = ξ := by
  simp [affineGraph]

theorem addEqCons (a : Space (n + 1)) (u v : Space n) (s : ℂ) : affineGraph a (u + s • v) =
    affineGraph a u + s • (Fin.cons (∑ i : Fin n, a i.succ * v i) v : Space (n + 1)) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [affineGraph, mul_add, Finset.sum_add_distrib, Finset.mul_sum, add_assoc, mul_left_comm]
  · simp [affineGraph]

theorem detIdentityBound_6 (a : Space (n + 1)) (z : Space n) : detIdentity z ≤ detIdentity (affineGraph a z) := by
  simp [affineGraph, detIdentity, Fin.sum_univ_succ]

theorem detIdentityBound_7 (a : Space (n + 1)) : ∃ K ≥ (1 : ℝ), ∀ z, 1 + detIdentity (affineGraph a z) ≤ K * (1 + detIdentity z) := by
  refine ⟨1 + detIdentity a, by linarith [valueNonneg_9 a], fun z => ?_⟩
  have h1 : ‖a 0 + ∑ i : Fin n, a i.succ * z i‖ ≤
      ∑ j : Fin (n + 1), ‖a j‖ * (Fin.cons 1 fun i => ‖z i‖ : Fin (n + 1) → ℝ) j := by
    rw [Fin.sum_univ_succ]
    refine (norm_add_le _ _).trans ?_
    simpa using (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_mul_le (a (Fin.succ i)) (z i))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖a j‖)
    (Fin.cons 1 fun i => ‖z i‖ : Fin (n + 1) → ℝ)
  have h3 : ∑ j, (Fin.cons 1 fun i => ‖z i‖ : Fin (n + 1) → ℝ) j ^ 2 = 1 + detIdentity z := by
    simp [detIdentity, Fin.sum_univ_succ]
  have h4 : detIdentity (affineGraph a z) = ‖a 0 + ∑ i : Fin n, a i.succ * z i‖ ^ 2 + detIdentity z := by
    simp [affineGraph, detIdentity, Fin.sum_univ_succ]
  have h5 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  rw [h3] at h5
  rw [h4]
  change _ ≤ detIdentity a * _ at h5
  linarith

variable {X : Type} (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (a : Space (n + 1))

theorem mvPolynomialIdentity_41 (z : Space n) : MvPolynomial.eval z (U.slice a).Δ = MvPolynomial.eval (affineGraph a z) U.Δ := by
  have : ∀ j, MvPolynomial.eval z ((Fin.cons (MvPolynomial.C (a 0) + ∑ i : Fin n,
      MvPolynomial.C (a i.succ) * MvPolynomial.X i) MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) j) =
      affineGraph a z j := Fin.cases (by simp [affineGraph]) (by simp [affineGraph])
  change MvPolynomial.eval z (MvPolynomial.aeval _ U.Δ) = _
  induction U.Δ using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X, this]

theorem sliceIff (x : X) : x ∈ (U.slice a).Ω ↔ x ∈ U.Ω ∧ affineGraph a ((U.slice a).p x) = U.p x := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => (congrFun h 0).symm⟩
  have : affineGraph a ((U.slice a).p x) = Fin.cons (U.p x 0) (Fin.tail (U.p x)) := by
    rw [h]; rfl
  rw [this, Fin.cons_self_tail]

theorem sliceEqCons (z : Space n) : (U.slice a).detLogIff z = U.detLogIff (affineGraph a z) := by
  ext x
  simp only [SpaceMvPolynomialIsCoveringMapOnData.detLogIff, mem_inter_iff, sliceIff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨⟨h, h'⟩, rfl⟩
    exact ⟨h, h'.symm⟩
  · rintro ⟨h, h'⟩
    have : (U.slice a).p x = z := by
      change Fin.tail (U.p x) = z
      rw [h', tailEqZ]
    exact ⟨⟨h, by rw [this, h']⟩, this⟩

theorem sliceInProof_7 [TopologicalSpace X] {O : Set (Space (n + 1))} {σ : Space (n + 1) → X} (h : U.IsOpenDifferentiableOnCondition O σ) :
    (U.slice a).IsOpenDifferentiableOnCondition (affineGraph a ⁻¹' O) (σ ∘ affineGraph a) := by
  have hc := (differentiableInProof_3 a).continuous
  refine ⟨h.1.preimage hc, h.2.1.comp hc.continuousOn fun _ hz => hz, fun z hz => ?_⟩
  have : σ (affineGraph a z) ∈ (U.slice a).detLogIff z := by
    rw [sliceEqCons]
    exact h.2.2 _ hz
  exact this

end Arithmetic.MilnorWood.BranchedCoverAnalysis
