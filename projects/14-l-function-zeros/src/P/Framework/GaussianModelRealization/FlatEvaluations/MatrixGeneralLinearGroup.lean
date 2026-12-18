module

public import P.Framework.GaussianModelRealization.FlatEvaluations.SelfSumOfIsEmpty
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap
public import P.Framework.GaussianModelRealization.PartitionPaths.UniformSampleSplitting
public import P.Framework.GaussianModelRealization.GaussianModels.GramRead
import P.Framework.GaussianModelRealization.FlatEvaluations.TagKroneckerMap

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

variable {I I' : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {j : ℕ}

theorem singleIdentity_16 (hx : x.IsFinitelySupportedFiltration) : JumpsWithin x (singleIdentity_5 x) :=
  FlatRecTheory.singleIdentity_16 hx
theorem eInclusion {E : Finset ℝ} (h : JumpsWithin x E) : singleIdentity_5 x ⊆ E :=
  FlatRecTheory.eInclusion h
theorem aevalIff_13 : (sampleFamily I j PartitionPath.zero).MvPolynomialLenData :=
  FlatRecTheory.aevalIff_13
theorem eqvEvalIff (hx : x.IsFinitelySupportedFiltration) {y : ℝ} (hy : 0 ≤ y) :
    (sampleFamily I j (aevalIffEvalIff x y)).Eqv ((sampleFamily I j x).rescale y) :=
  FlatRecTheory.eqvEvalIff hx hy
theorem eqvInProof_12 : (sampleFamily I j x).reflectLabels.Eqv (sampleFamily I j x) :=
  FlatRecTheory.eqvInProof_12
theorem tendstoGtAtTop_12 (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) :
    Tendsto (fun j => (sampleFamily I j x).labelRadius) atTop (𝓝 0) :=
  FlatRecTheory.tendstoGtAtTop_12 I x
theorem atTopLeB (F : Flat) {x y : PartitionPath BinaryIndex} (hx : TagCondition I x) (hy : TagCondition I y)
    {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (normalizedDiagPairing s (sampleFamily I j y) (sampleFamily I j x)).ex F s ≤ B :=
  FlatRecTheory.atTopLeB F hx hy hs

theorem atTopInProof_2 (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, TagCondition I (b k).c.1 ∧ TagCondition I' (b k).c.2)
    (ha : ∀ i, TagCondition I (a i).c.1 ∧ TagCondition I' (a i).c.2) {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (adjoinIdentity 1 (fun k => (sampleFamily (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (sampleFamily (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (adjoinIdentity 1 (fun k => ((sampleFamily I j (b k).c.1).mul (sampleFamily I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((sampleFamily I j (a i).c.1).mul (sampleFamily I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P :=
  FlatRecTheory.atTopInProof_2 F hd b a m hb ha hη

theorem existsUltrafilterOfLe (F : Flat) : ∃ r, TagMatrixCondition_4 F r ∧ r.LocSubmoduleCondition_2 :=
  FlatRecTheory.existsUltrafilterOfLe F

theorem TagMatrixCondition_4.matrixGeneralLinearGroup {F F' : Flat} (hm : ExpMulCondition F F') {r} (h : TagMatrixCondition_4 F r) :
    TagMatrixCondition_4 F' r.matrixGeneralLinearGroup :=
  FlatRecTheory.tagTranspose_3 hm h

end ArithmeticProofFramework.FlatRealization
