module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.HdescHtwist
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ThetaFiberIsLatticeCosetTwo
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ThetaFunctionDifferentiable

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix MvPolynomial Complex

def ThetaImageCutOutByFormsTwo : Prop :=
  ∀ g : ℕ, ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ y : CharZeroDerivationRankGermData g 2 → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (CharZeroDerivationRankGermData g 2) ℂ, G.IsHomogeneous k →
        (∀ z, eval (expInProof_9 2 τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • expInProof_9 2 τ z

def ThetaTorsionMatchExtendsTwo : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → SiegelImpl τ' →
      (∀ p q, ExpCondition_8 2 τ τ' (elimCexp τ M p q) (elimCexp τ' M p q)) →
        ∀ z, ∃ z', ExpCondition_8 2 τ τ' z z'

def ArithmeticAbelianHeightsCondition_58 : Prop :=
  MatrixMvPolynomialCondition_13 → ThetaVectorNeZeroEven → ThetaImageCutOutByFormsTwo → ThetaTorsionMatchExtendsTwo

def ThetaMatchAffineTwo : Prop :=
  ∀ (g : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ → SiegelImpl τ' →
    (∀ z, ∃ z', ExpCondition_8 2 τ τ' z z') →
      ∃ (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), ∀ z, ExpCondition_8 2 τ τ' z (R *ᵥ z + b)

def AffineThetaMatchExpQuadraticTwo : Prop :=
  ∀ (g : ℕ) (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), SiegelImpl τ → SiegelImpl τ' →
    (∀ z, ExpCondition_8 2 τ τ' z (R *ᵥ z + b)) →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
        expInProof_9 2 τ' (R *ᵥ z + b) =
          Complex.exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) • expInProof_9 2 τ z

def ArithmeticAbelianHeightsCondition_84 : Prop :=
  ThetaFunctionDifferentiable → ThetaVectorNeZeroEven → ThetaFiberIsLatticeCosetTwo →
    MatrixIsSymmCondition → NonvanishingQuasiPeriodicIsExpQuadratic → AffineThetaMatchExpQuadraticTwo

def AffineThetaMatchSymplecticTwo : Prop :=
  ∀ (g M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ), 0 < M → 2 ∣ M → SiegelImpl τ → SiegelImpl τ' →
    (∀ z, ExpCondition_8 2 τ τ' z (R *ᵥ z + b)) →
    (∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ elimCexp τ M p q + b = elimCexp τ' M p q + ((2 : ℕ) : ℂ) • toAffinePoint_3 τ' p' q') →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      ArithmeticAbelianHeightsCondition_3 (M * 2) γ ∧ τ' = matrixInProof_64 γ τ

def ArithmeticAbelianHeightsCondition_87 : Prop :=
  MatrixIsSymmCondition → ThetaVectorNeZeroEven → AffineThetaMatchExpQuadraticTwo →
    AffineThetaMatchSymplecticTwo

def ExistsCongruentThetaNullNeZeroTwo : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M), 0 < M → 2 ∣ M →
    SiegelImpl τ → ∃ c', ArithmeticAbelianHeightsCondition_10 M 2 c c' ∧ expInProof M τ c' ≠ 0

def ArithmeticAbelianHeightsCondition_64 : Prop :=
  ThetaVectorNeZeroEven → ExistsCongruentThetaNullNeZeroTwo

def ThetaNullFiberInCongruenceOrbit : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → 2 * K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → SiegelImpl τ' → ExpCondition_9 M τ τ' →
      ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
        ArithmeticAbelianHeightsCondition_3 (M * 2) γ ∧ τ' = matrixInProof_64 γ τ

def ArithmeticAbelianHeightsCondition_66 : Prop :=
  MatrixIsSymmCondition_2 → ThetaTorsionMatchExtendsTwo → ThetaMatchAffineTwo →
    ThetaFiberIsLatticeCosetTwo → AffineThetaMatchSymplecticTwo → ThetaNullFiberInCongruenceOrbit

def ArithmeticAbelianHeightsCondition_76 : Prop :=
  ThetaNullFiberInCongruenceOrbit → MatrixSymplecticGroupCondition_5 → ExistsCongruentThetaNullNeZeroTwo →
    ThetaProportionalOfNullsProportional

def ArithmeticAbelianHeightsCondition_77 : Prop :=
  ThetaNullFiberInCongruenceOrbit → MatrixSymplecticGroupCondition_5 → ExistsCongruentThetaNullNeZeroTwo →
    ThetaVectorNeZeroEven → ThetaFiberIsLatticeCosetEven → MatrixSymplecticGroupCondition_11 →
      ScaledThetaJacobianWellDefined

def ArithmeticAbelianHeightsCondition_52 : Prop :=
  ThetaNullFiberInCongruenceOrbit → ThetaFiberIsLatticeCosetEven → MatrixSymplecticGroupCondition_16 →
    ExistsCongruentThetaNullNeZeroTwo → ThetaMapFiberNearbyParams

def ArithmeticAbelianHeightsCondition_57 : Prop :=
  ThetaFiberIsLatticeCosetEven → ThetaVectorNeZeroEven → MatrixSymplecticGroupCondition_2

def ArithmeticAbelianHeightsCondition_86 : Prop :=
  ZeroLocusEvalCondition → ExistsQuarterCharThetaNullProdNeZero → CoprimeToEmbeddingCondition → ThetaVectorNeZeroEven →
    ThetaProportionalOfNullsProportional → ExpModLtCondition →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      CoprimeMatrixCondition g M hM → CoprimeMatrixCondition_4 g M hM

def ArithmeticAbelianHeightsCondition_31 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → PolynomialMvPolynomialCondition_10 g M

end Arithmetic.AbelianHeights
