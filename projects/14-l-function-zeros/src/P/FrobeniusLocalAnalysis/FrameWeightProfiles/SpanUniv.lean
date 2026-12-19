module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardInfinitePlaceCondition

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.LocalResolutionData

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : LocalResolutionData L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def univFilter_19 (argumentInProof_458 : κ → ι) (f : κ → MvPolynomialSubringCondition L) (b : ι) : MvPolynomialSubringCondition L :=
  fun τ j => ∑ k ∈ Finset.univ.filter (fun k => argumentInProof_458 k = b), f k τ j

def spanUniv_21 (argumentInProof_458 : κ → ι) (f : κ → MvPolynomialSubringCondition L) (q' : ℕ) [NeZero q'] (Xb : ι → MixedSampleSpace → expIdentity E.w.D q') : E.w.W.M.F :=
  boxSum Finset.univ fun b => E.ℛ.fractionRingAlgebraMap (E.idealInclusion (univFilter_19 argumentInProof_458 f b)) q' (Xb b)

end ArtinLSeries.LocalResolutionData

end
