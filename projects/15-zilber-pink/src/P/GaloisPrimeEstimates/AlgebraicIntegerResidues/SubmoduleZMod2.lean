module
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.NoneSome

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NumberField
namespace ZeroFreeHalfPlane.Field.GaloisPrimeEstimates.IsGaloisNeZeroTheory_6
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.GaloisPrimeEstimates

def submoduleMatrixProjectiveVarieties (N : ℕ) {σ : Type} (argumentInProof_130 : σ → ℕ) : Option σ → ℕ := fun α => α.elim N argumentInProof_130

instance instNeZeroAlgebraicNumbers (N : ℕ) [NeZero N] {σ : Type} (argumentInProof_130 : σ → ℕ) [∀ γ, NeZero (argumentInProof_130 γ)] (α : Option σ) :
    NeZero (submoduleMatrixProjectiveVarieties N argumentInProof_130 α) := by
  cases α with
  | none => exact (inferInstance : NeZero N)
  | some γ => exact (inferInstance : NeZero (argumentInProof_130 γ))

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
  {N : ℕ} [NeZero N] {argumentInProof_130 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (argumentInProof_130 γ)] (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N argumentInProof_130)

def submoduleZMod_4 (v : ℤ) : MixedSampleSpace → expIdentity w.D N :=
  w.submoduleSubfieldZMod 1 divisorsImage.X fun o => (v : 𝓞 L) * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o

def submoduleZMod_13 (v : ℤ) : ∀ α : Option (σ₀ ⊕ σ₁), MixedSampleSpace → expIdentity w.D (submoduleMatrixProjectiveVarieties N argumentInProof_130 α) := fun α =>
  Option.rec (motive := fun α => MixedSampleSpace → expIdentity w.D (submoduleMatrixProjectiveVarieties N argumentInProof_130 α)) (submoduleZMod_4 divisorsImage v) (fun γ => divisorsImage.U γ) α

def submoduleZMod_64 {m : ℕ} (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod m) (s : ZMod m) :
    Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod m := fun i o =>
  Option.elim i.1 (E i o + s * E (some (.inr divisorsImage.j), i.2) o) fun _ => E i o

end ZeroFreeHalfPlane.Field.GaloisPrimeEstimates.IsGaloisNeZeroTheory_6
