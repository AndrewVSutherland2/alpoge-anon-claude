module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

class GaussianGeometry.IsDense {K : Type} [Field K] (W : GaussianGeometry K) : Prop where
  dense : ∀ (ι : Type) [Fintype ι], W.M.genClosure W.stepSubspaces ι = Set.univ
  exists_ne_zero_ne_one : ∃ α : K, α ≠ 0 ∧ α ≠ 1

namespace ResidueGeometry
variable {K : Type} [Field K] (W : GaussianGeometry K) {Γ Δ : Type}

theorem sMulCommClassGe : ∀ (g : mixedRenamingGroup) (c : ℝ≥0) (y : W.M.F), g • c • y = c • g • y :=
  W.subgroupEquivNatAbsEq
instance : SMulCommClass mixedRenamingGroup ℝ≥0 W.M.F := ⟨sMulCommClassGe W⟩

def entropyFiltration (Z : MixedSampleSpace → Γ) : W.M.F := W.F (PartitionPath.F (Setoid.ker Z))
def negCoordinateFiltration (I : Finset MixedAlphabetIndex) : W.M.F := W.F (PartitionPath.negativeStep ⊤ I)
def RenamedBlock.top (B : RenamedBlock) : W.M.F := W.F (PartitionPath.F B.movedCoordinatePartition)
def RenamedBlock.smulNegCoordinateFiltration (B : RenamedBlock) : W.M.F := B.g • negCoordinateFiltration W B.I
def StepSubCondition (y : W.M.F) : Prop := ∀ t, y.step t ∈ W.M.genClosure W.stepSubspaces Unit
def subInProof_66 (I : Finset MixedAlphabetIndex) : Set (W.M.Sub Unit) :=
  {U | ∃ I', Disjoint I I' ∧ U ∈ stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F I'}
def MemDisjointStepClosure (I : Finset MixedAlphabetIndex) {ι : Type} [Fintype ι] (S : W.M.Sub ι) : Prop :=
  S ∈ W.M.genClosure (subInProof_66 W I) ι
def StepsMemDisjointStepClosure (I : Finset MixedAlphabetIndex) (y : W.M.F) : Prop := ∀ t, MemDisjointStepClosure W I (y.step t)
def RenamedBlock.InvSmulStepsMemDisjointStepClosure (B : RenamedBlock) (y : W.M.F) : Prop := StepsMemDisjointStepClosure W B.I (B.g⁻¹ • y)
def IntegrableDoubleFactorialCondition {L : Type} [CompleteRankLattice L] (x : L2Filtration L) : Prop :=
  ∀ k : ℕ, Integrable (fun t : ℝ => t ^ (2 * k)) x.rankMeasure ∧
  ∫ t, t ^ (2 * k) ∂x.rankMeasure ≤ (Nat.doubleFactorial (2 * k - 1) : ℝ) * radius x ^ (2 * k)

end ResidueGeometry
end ArithmeticProofFramework
