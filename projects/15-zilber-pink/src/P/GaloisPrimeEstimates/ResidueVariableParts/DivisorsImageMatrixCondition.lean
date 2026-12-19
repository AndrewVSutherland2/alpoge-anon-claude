module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MeasurableConditionAlgebraic
public import P.GaloisPrimeEstimates.ResidueVariableParts.PartGram
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.Reindex
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SubmoduleExpIdentity
public import P.GaloisReductionEstimates.FiltrationReduction.ErrToF
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.GaloisPrimeEstimates.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.GaloisPrimeEstimates ZeroFreeHalfPlane.Field.GaloisPrimeEstimates.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

abbrev TopGoodCutEqnData (x y : ν) : Type := {γ : ν // γ ≠ x ∧ γ ≠ y}

def matrixInProof_57 (x y : ν) (hxy : x ≠ y) : Option (TopGoodCutEqnData x y ⊕ Unit) ≃ ν where
  toFun := fun i => i.elim x (Sum.elim Subtype.val fun _ => y)
  invFun := fun γ => if h : γ = x then none else if h' : γ = y then some (.inr ()) else some (.inl ⟨γ, h, h'⟩)
  left_inv := by
    rintro (_ | (⟨γ, h, h'⟩ | ⟨⟩))
    · simp
    · simp [h, h']
    · simp [hxy.symm]
  right_inv := by
    intro γ
    by_cases h : γ = x
    · simp [h]
    · by_cases h' : γ = y
      · subst h'; simp [hxy.symm]
      · simp [h, h']

abbrev rowIdealSpan (argumentInProof_130 : ν → ℕ) (x y : ν) : TopGoodCutEqnData x y ⊕ Unit → ℕ := Sum.elim (fun γ => argumentInProof_130 γ.1) fun _ => argumentInProof_130 y

instance instNeZeroAlgebraicNumbers_2 (argumentInProof_130 : ν → ℕ) [∀ γ, NeZero (argumentInProof_130 γ)] (x y : ν) : ∀ i, NeZero (rowIdealSpan argumentInProof_130 x y i)
  | .inl γ => inferInstanceAs (NeZero (argumentInProof_130 γ.1))
  | .inr _ => inferInstanceAs (NeZero (argumentInProof_130 y))

abbrev ExpIdentityAlgebraicNumbersCarrier (w : PairMemDomUpperData L) (argumentInProof_130 : ν → ℕ) (x y : ν) : Type := ∀ γ : TopGoodCutEqnData x y, expIdentity w.D (argumentInProof_130 γ.1)

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {argumentInProof_130 : ν → ℕ} [∀ γ, NeZero (argumentInProof_130 γ)]

def DivisorsImageMatrixCondition {c : ℕ} (x y : ν) (hxy : x ≠ y) (X : ∀ γ, MixedSampleSpace → expIdentity w.D (argumentInProof_130 γ)) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (τ : L ≃ₐ[ℚ] L) (matrixInProof_19 : ℝ)
    (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c (TopGoodCutEqnData x y) Unit (ExpIdentityAlgebraicNumbersCarrier w argumentInProof_130 x y) (expIdentity w.D (argumentInProof_130 y)) (argumentInProof_130 x) (rowIdealSpan argumentInProof_130 x y)) :
    Prop :=
  divisorsImage.τ = τ ∧ divisorsImage.matrixInProof_19 = matrixInProof_19 ∧ divisorsImage.X = X x ∧ (divisorsImage.T₀ = fun o (γ : TopGoodCutEqnData x y) => X γ.1 o) ∧ divisorsImage.T₁ = X y ∧
    divisorsImage.U (.inr ()) = X y ∧ (∀ γ, divisorsImage.U (.inl γ) = X γ.1) ∧ ∀ i, divisorsImage.a i = a (matrixInProof_57 x y hxy i.1, i.2)

end ZeroFreeHalfPlane.Field.GaloisPrimeEstimates.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory
