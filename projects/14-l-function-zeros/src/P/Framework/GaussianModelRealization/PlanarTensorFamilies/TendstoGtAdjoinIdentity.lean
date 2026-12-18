module

public import P.Framework.GaussianModelRealization.FlatEvaluations.MatrixGeneralLinearGroup
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.CardLeN

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory

variable {F : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {j : ℕ}

theorem valuationBoundFilter (I : Finset BinaryIndex) : ∀ᶠ j in (elimDistinct : Filter ℕ), Nonempty (UniformDyadicSample I j) :=
  Nat.hyperfilter_le_atTop ((eventually_ge_atTop _).mono fun _ => UniformDyadicSample.nonempty_of_isPushforward)

theorem valueNeZero_76 [Nonempty (UniformDyadicSample I j)] (x : PartitionPath BinaryIndex) : ∃ ω, (sampleFamily I j x).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty (UniformDyadicSample I j)›
  exact ⟨ω, fun h => by
    simpa [sampleFamily, sampleFamilyAtLevels] using congrFun h fun t => Option.rec ω (fun e => UniformDyadicSample.lab (x e) ω) t⟩

theorem tendstoGtEvalIff (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun j => ((sampleFamily I j x).rescale a).labelRadius) atTop (𝓝 0) := by
  simp_rw [PlanarTensorFamily.evalIffEqMul_3 _ ha]
  simpa using (tendstoGtAtTop_12 I x).const_mul a

theorem tendstoGtEvalIff_3 (hF : F.IsPositivelyHomogeneous) (hx : x.IsFinitelySupportedFiltration) (hvImpl : FlatTendstoElimDistinctUltrafilter F I x) {s a : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) :
    Tendsto (fun j => (normalizedDiagPairing s (PlanarTensorFamily.subInProof_9 _) ((sampleFamily I j x).rescale (s * a))).ex F s) elimDistinct
      (𝓝 (Real.exp (a ^ 2 * valuationBound_22 I x ^ 2 / 2))) := by
  refine (hvImpl.one a ha).congr fun j => ?_
  have h := WeightedLabelledTensor.evalIffIdentity_4 F (G := 1) hF (normalizedDiagPairing 1 (PlanarTensorFamily.subInProof_9 _) ((sampleFamily I j x).rescale a)) hs
  rw [← evalIffIdentity_11, evalIffIdentity_6, evalIffIdentity, mul_one] at h; rw [h]
  exact le_antisymm (WeightedLabelledTensor.ZXCondition.sumLeCard F (matrixInProof_132 (.reflImpl _) (eqvEvalIff hx ha).1) one_pos)
    (WeightedLabelledTensor.ZXCondition.sumLeCard F (matrixInProof_132 (.reflImpl _) (eqvEvalIff hx ha).2) one_pos)

theorem tendstoGtEvalIff_2 (hF : F.IsPositivelyHomogeneous) (hx : x.IsFinitelySupportedFiltration) (hvImpl : FlatTendstoElimDistinctUltrafilter F I x) {s a : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) :
    Tendsto (fun j => (normalizedDiagPairing s (PlanarTensorFamily.subInProof_9 _) ((sampleFamily I j x).rescale (s * a))).flatValue F) elimDistinct
      (𝓝 (s * (a ^ 2 * valuationBound_22 I x ^ 2 / 2))) := by
  have h := tendstoGtEvalIff_3 hF hx hvImpl hs ha
  rw [← Real.log_exp (a ^ 2 * valuationBound_22 I x ^ 2 / 2)]
  refine ((h.log (Real.exp_pos _).ne').const_mul s).congr' ?_
  filter_upwards [h.eventually (lt_mem_nhds (Real.exp_pos _))] with j hj
  simp only [WeightedLabelledTensor.ex] at hj ⊢
  split_ifs at hj ⊢ <;> [exact absurd hj (lt_irrefl 0); (rw [Real.log_exp]; field_simp)]

theorem tendstoGtAdjoinIdentity (hF : F.IsPositivelyHomogeneous) (hx : x.IsFinitelySupportedFiltration) (hvImpl : FlatTendstoElimDistinctUltrafilter F I x) {s a : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) (β : ℝ) :
    Tendsto (fun j => (adjoinIdentity_5 s ((sampleFamily I j x).rescale (s * a)) (s * β)).ex F s) elimDistinct
      (𝓝 (expMax (a * valuationBound_22 I x) β 0)) := by
  refine (hvImpl.two a ha β).congr fun j => ?_
  have h := evalIffIdentity_3 F hF hs 1 1 (fun _ : Unit => PlanarTensorFamily.subInProof_9 (UniformDyadicSample I j))
    (fun o : Bool => if o then ((sampleFamily I j x).rescale a).up β else PlanarTensorFamily.subInProof_9 _) fun _ _ => 1
  simp only [apply_ite (PlanarTensorFamily.rescale · s), evalIffIdentity_14, evalIffIdentity, evalIffIdentity_6, mul_one] at h
  rw [adjoinIdentity_5, h]
  have e := @eqvEvalIff I x j hx a ha
  refine le_antisymm (WeightedLabelledTensor.ZXCondition.sumLeCard F (zXCondition_adjoinIdentity (fun _ => .reflImpl _) ?_ _) one_pos)
    (WeightedLabelledTensor.ZXCondition.sumLeCard F (zXCondition_adjoinIdentity (fun _ => .reflImpl _) ?_ _) one_pos) <;> intro o <;> cases o
  exacts [.reflImpl _, e.1.up le_rfl, .reflImpl _, e.2.up le_rfl]

end ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory
