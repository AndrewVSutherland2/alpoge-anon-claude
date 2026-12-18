module
public import P.GaloisReductionEstimates.LiftingModels.RangeLeCard

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.GaloisPrimeEstimates.FrobeniusPrimeWitnesses.ValuationSubringAlgebraicNumbersNe_2.PiSplitAtPowLeftInjTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.GaloisPrimeEstimates ZeroFreeHalfPlane.Field.GaloisPrimeEstimates.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem locIdentity_8 (w : PairMemDomUpperData L) {ν : Type} [Fintype ν] [DecidableEq ν] {argumentInProof_130 : ν → ℕ} [∀ γ, NeZero (argumentInProof_130 γ)]
    (X : ∀ γ, MixedSampleSpace → expIdentity w.D (argumentInProof_130 γ)) (hX : IsUniformLocal fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (u : 𝓞 L) :
    ∃ g : mixedRenamingGroup, moveVar g (X x) = w.submoduleSubfieldZMod 1 (X x) (fun o => u * w.submoduleInProof_5 1 (X y) o) ∧
      ∀ γ, γ ≠ x → moveVar g (X γ) = X γ := by
  let Z : MixedSampleSpace → (∀ γ : {γ // γ ≠ x}, expIdentity w.D (argumentInProof_130 γ)) := fun o γ => X γ o
  have hsplit : IsUniformLocal (pairVariables (X x) Z) := submoduleIndep hX (Equiv.piSplitAt x fun γ => expIdentity w.D (argumentInProof_130 γ))
  obtain ⟨hXIdentity_6, -, hind⟩ := indepIff.1 hsplit
  let e : (∀ γ : {γ // γ ≠ x}, expIdentity w.D (argumentInProof_130 γ)) → expIdentity w.D (argumentInProof_130 x) ≃ expIdentity w.D (argumentInProof_130 x) := fun z =>
    Equiv.addRight (expIdentity_2 (w.linearIndependentMemSubmodule 1) (argumentInProof_130 x) (u * lieLeNorm (w.linearIndependentMemSubmodule 1) (z ⟨y, hxy.symm⟩)))
  obtain ⟨g, hg1, hg2⟩ := locIdentity_5 hXIdentity_6 hind e
  refine ⟨g, by rw [hg1]; rfl, fun γ hγ => ?_⟩
  funext o
  exact congrFun (congrFun hg2 o) ⟨γ, hγ⟩

theorem isUniformLocal_of_pi (w : PairMemDomUpperData L) {ν : Type} [Fintype ν] [DecidableEq ν] {argumentInProof_130 : ν → ℕ} [∀ γ, NeZero (argumentInProof_130 γ)]
    (X : ∀ γ, MixedSampleSpace → expIdentity w.D (argumentInProof_130 γ)) (hX : IsUniformLocal fun o γ => X γ o) (x : ν) : IsUniformLocal (X x) :=
  (indepIff.1 (submoduleIndep hX (Equiv.piSplitAt x fun γ => expIdentity w.D (argumentInProof_130 γ)))).1

theorem matrixIdentityPowLeftInjEq {w : PairMemDomUpperData L} (g : mixedRenamingGroup) (y : w.W.M.F) : radius (g • y) = radius y := by
  have h := matrixIdentity_11 g y y
  rw [matrixEqPow, matrixEqPow] at h
  exact (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 h

end ZeroFreeHalfPlane.Field.GaloisPrimeEstimates.FrobeniusPrimeWitnesses.ValuationSubringAlgebraicNumbersNe_2.PiSplitAtPowLeftInjTheory
