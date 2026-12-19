module

public import P.GaloisReductionEstimates.LiftingModels.ExpIdentitySpanCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.GaloisPrimeEstimates.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.ResIsGaloisTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.GaloisPrimeEstimates ZeroFreeHalfPlane.Field.GaloisPrimeEstimates.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.GaloisPrimeEstimates.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem posEqRes {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {argumentInProof_130 : ν → ℕ} [∀ γ, NeZero (argumentInProof_130 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ}
    {Λ : w.FamImpl sc ν argumentInProof_130 a bindInProof} {X : ∀ γ, MixedSampleSpace → expIdentity w.D (argumentInProof_130 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → MixedSampleSpace → expIdentity w.D ω} (hG : ValuationSubringAlgebraicNumbersNe K argumentInProof_130 a Λ X pos ω W) {k : mixedRenamingGroup}
    (hk : ∀ γ, moveVar k (X γ) = submoduleExpIdentity w X pos W γ) (t : κ → ℝ≥0) :
    k • resInProof_3 w p X pos t = normLeBoundedContinuousFunction (w.A.res p.1.P) (fun α => submoduleInProof_48 p (submoduleExpIdentity w X pos W (pos α))) t := by
  unfold resInProof_3 normLeBoundedContinuousFunction
  rw [spanIdentity_2]
  congr 1
  funext α
  have hloc : Loc (submoduleInProof_48 p (X (pos α))) := by
    obtain ⟨I, hI⟩ := hG.hGt_2.1
    exact ⟨I, fun a b h => congrArg (fun z => p.1.ι (lieLeNorm (w.linearIndependentMemSubmodule 1) z)) (congrFun (hI h) (pos α))⟩
  rw [smul_comm, locIdentity k hloc]
  beta_reduce
  rw [← hk (pos α)]
  rfl

end ZeroFreeHalfPlane.Field.GaloisPrimeEstimates.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.ResIsGaloisTheory_2
