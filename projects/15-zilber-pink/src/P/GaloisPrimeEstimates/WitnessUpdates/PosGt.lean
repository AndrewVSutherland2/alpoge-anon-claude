module
public import P.GaloisPrimeEstimates.WitnessUpdates.SubmoduleExpIdentity
public import P.GaloisPrimeEstimates.WitnessUpdates.ExpIdentity2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.GaloisPrimeEstimates.FrobeniusPrimeWitnesses.ProdCongrCastCastTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.GaloisPrimeEstimates ZeroFreeHalfPlane.Field.GaloisPrimeEstimates.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.GaloisPrimeEstimates.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory_4

theorem posGt {D : Type} [Fintype D] [DecidableEq D] {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] (argumentInProof_130 : ν → ℕ) [∀ γ, NeZero (argumentInProof_130 γ)] (pos : κ → ν) (hpos : Function.Injective pos)
    (X : ∀ γ, MixedSampleSpace → expIdentity D (argumentInProof_130 γ)) (h : IsUniformLocal (fun o γ => X γ o)) : IsUniformLocal (fun o α => X (pos α) o) := by
  let f : (∀ γ, expIdentity D (argumentInProof_130 γ)) →+ (∀ α, expIdentity D (argumentInProof_130 (pos α))) :=
    { toFun := fun x α => x (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro y
    refine ⟨fun γ => if hγ : ∃ a, pos a = γ then
      cast (congrArg (fun γ => expIdentity D (argumentInProof_130 γ)) hγ.choose_spec) (y hγ.choose) else 0, ?_⟩
    funext α
    have key : ∀ (a : κ) (e : pos a = pos α),
        cast (congrArg (fun γ => expIdentity D (argumentInProof_130 γ)) e) (y a) = y α := by
      intro a e
      obtain rfl := hpos e
      rfl
    show (if hγ : ∃ a, pos a = pos α then
      cast (congrArg (fun γ => expIdentity D (argumentInProof_130 γ)) hγ.choose_spec) (y hγ.choose) else 0) = y α
    have hα : ∃ a, pos a = pos α := ⟨α, rfl⟩
    rw [dif_pos hα]
    exact key _ hα.choose_spec
  exact IsUniformLocal.comp h (cardEqFintypeCardCardSubtype f hf)

end ZeroFreeHalfPlane.Field.GaloisPrimeEstimates.FrobeniusPrimeWitnesses.ProdCongrCastCastTheory
