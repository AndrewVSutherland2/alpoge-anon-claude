module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.NeZeroIco

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.RLeIndicatorTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

def iocExp (g : TendstoFinsetSumCondition) (i₀ kl argumentInProof_413 : ℕ) : Set ℝ := ⋃ i ∈ Finset.Ico (i₀ - kl) (i₀ + argumentInProof_413), g.tendstoGtElimDistinct i

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

def famInProof_10 {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {i₀ kl argumentInProof_413 κ m : ℕ} {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (Jb : ∀ i, w.AtTopMeasureCondition sc (Q' i) (Cone.coneInProof_2 m ((iocExp g i₀ kl argumentInProof_413).indicator 1))) (ϖ : ℝ≥0) (R' : ℕ) :
    FamImpl w (AffineHeightSubfieldCondition (κ := κ) Q') :=
  FamilyOperations.univCard (5 * m) (famInProof_3 ϖ R' (famInProof_7 (κ := κ) Jb))

end ArtinLSeries.Filter.RLeIndicatorTheory
