module
public import P.FaltingsHeightBounds.ThetaAffineCharts.SubalgebraSubalgebraRangeCondition
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition8
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition7
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition7
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.MatrixSymplecticGroupCondition2
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition3
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition3
public import P.FaltingsHeightBounds.SiegelReductionConstants.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaEmbeddingBounds

open MvPolynomial Matrix

def ThetaMapLocalImmersion (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), SiegelImpl τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : arithmeticAbelianHeights g → ℂ, ‖t‖ < ε → SiegelImpl (matrixInProof_77 τ t)) ∧
    ContDiffOn ℂ 1 (elimMatrix M τ) (Metric.ball 0 ε ×ˢ Set.univ) ∧
    Function.Injective (fderiv ℂ (elimMatrix M τ) (0, z₀, 1, 1))

def ZeroLocusLocallyInThetaImage (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), SiegelImpl τ →
    (∃ c, expInProof_2 M τ z₀ c ≠ 0) →
    ∀ U ∈ nhds ((0, z₀, 1, 1) : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ),
      ∃ O ∈ nhds (elimInProof_14 M τ z₀),
        zeroLocus ℂ (idealMvPolynomial_10 g M) ∩ O ⊆ elimMatrix M τ '' U

def ThetaMapCompactLocalPreimage (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), SiegelImpl τ →
    (∃ c, expInProof_2 M τ z₀ c ≠ 0) →
    ∃ K : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ), IsCompact K ∧
      (∀ p ∈ K, SiegelImpl p.1) ∧ ∃ O ∈ nhds (elimInProof_14 M τ z₀),
        ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), SiegelImpl τ' →
          elimInProof_13 M τ' z s r ∈ O →
          ∃ p ∈ K, elimInProof_13 M p.1 p.2.1 p.2.2.1 p.2.2.2 = elimInProof_13 M τ' z s r

def ThetaMapFiberNearbyParams (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), SiegelImpl τ →
    (∃ c, expInProof_2 M τ z₀ c ≠ 0) →
    ∀ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ, SiegelImpl p.1 →
      elimInProof_13 M p.1 p.2.1 p.2.2.1 p.2.2.2 = elimInProof_14 M τ z₀ →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ q in nhds p, SiegelImpl q.1 →
        ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), SiegelImpl τ'' ∧
          elimInProof_13 M τ'' z' s' r' = elimInProof_13 M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
          (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
          ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def ReducedThetaConstBoundsFrom (g : ℕ) (c : ℝ) (M₁ : ℕ) : Prop :=
  ∀ M : ℕ, M₁ ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → MinCondition c τ →
      (∃ c' : CharZeroDerivationRankGermData g M, δ ≤ ‖expInProof M τ c'‖) ∧
      (∀ c' : CharZeroDerivationRankGermData g M, ‖expInProof M τ c'‖ ≤ C) ∧
      ∀ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T →
        ‖eval (expInProof_4 M τ) (mvPolynomialInProof_24 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def ThetaMatchOnTorsionExtendsOfDvd (g N K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → SiegelImpl τ' →
      (∀ p q, ExpCondition_8 N τ τ' (elimCexp τ M p q) (elimCexp τ' M p q)) →
        ∀ z, ∃ z', ExpCondition_8 N τ τ' z z'

def MatrixSymplecticGroupCondition_23 (g N K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      ArithmeticAbelianHeightsCondition_3 (M * N) γ → ∃ ε : CharZeroDerivationRankGermData g M → ℂ,
        (∀ c c', ArithmeticAbelianHeightsCondition_10 M N c c' → ε c = ε c') ∧
        ∀ τ, SiegelImpl τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, expInProof_2 M (matrixInProof_64 γ τ) (A *ᵥ z) c = h z * ε c * expInProof_2 M τ z c

def MatrixSymplecticGroupCondition_4 (g N K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      ArithmeticAbelianHeightsCondition_3 (M * N) γ →
      ∃ (ε : CharZeroDerivationRankGermData g M → ℂ) (A : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
        (h : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ),
        (∀ c c', ArithmeticAbelianHeightsCondition_10 M N c c' → ε c = ε c') ∧ ContinuousOn A {τ | SiegelImpl τ} ∧
        ContinuousOn h {x | SiegelImpl x.1} ∧
        ∀ τ, SiegelImpl τ → ∀ z, h (τ, z) ≠ 0 ∧
          ∀ c, expInProof_2 M (matrixInProof_64 γ τ) (A τ *ᵥ z) c =
            h (τ, z) * ε c * expInProof_2 M τ z c

def MatrixSymplecticGroupCondition_3 (g K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      ArithmeticAbelianHeightsCondition_3 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, expInProof_2 M (matrixInProof_64 γ τ) (A *ᵥ z) c = h z * expInProof_2 M τ z c) →
            h 0 ^ 2 * A.det = 1

def ArithmeticAbelianHeightsCondition_126 : Prop :=
  (∀ g M : ℕ, ThetaJacobianIdentityCyclotomic g M) →
    ∀ g M : ℕ, 0 < M → ThetaEmbeddingBounds.ThetaJacobianIsFraction g M → ThetaJacobianIsCyclotomicFraction g M

def RangeConditionCondition_3 : Prop :=
  (∀ (g M : ℕ) (hM : 0 < M), CoprimeMvPolynomialCondition_2 g M hM) → MvPolynomialIntermediateField → MvPolynomialTopFormModelCondition_3 →
    ThetaQuotientsTranscendenceBasis → ThetaFunctionNeZero → RangeCondition_15 → IsPrimitiveRootExpCondition →
    NumberFieldCondition_17 → ExistsQuarterCharThetaNullProdNeZero →
    ∀ (g M : ℕ) (hM : 0 < M), 4 ∣ M → ThetaJacobianIsCyclotomicFraction g M → ThetaRelationIdealDefinedOverBase g M →
      ThetaEmbeddingBounds.ExistsThetaJacobianNeZero g M → ExistsThetaModelNormalizedAtConjugates g M hM

def ArithmeticAbelianHeightsCondition_181 : Prop :=
  ExistsQuarterCharThetaNullProdNeZero → IsPrimeCondition → IdealMvPolynomialCondition_50 →
    ∀ g M : ℕ, 0 < M → 4 ∣ M → ThetaMapLocalImmersion g M → ThetaEmbeddingBounds.ZeroLocusLocallyInThetaImage g M →
      ExistsChartAtThetaPoint g M

def ArithmeticAbelianHeightsCondition_93 : Prop :=
  MatrixSiegelCondition_6 → ∀ g M : ℕ, 0 < M → ExistsFrameDetNeZero g M →
    ThetaEmbeddingBounds.ExistsThetaJacobianNeZero g M → ThetaMapLocalImmersion g M

def ArithmeticAbelianHeightsCondition_97 : Prop :=
  ExistsQuarterCharThetaNullProdNeZero → ∀ g M : ℕ, 0 < M → 4 ∣ M → ZeroLocusEvalCondition_3 g M →
    ExistsNearbyThetaPreimage g M → ThetaEmbeddingBounds.ZeroLocusLocallyInThetaImage g M

def ArithmeticAbelianHeightsCondition_90 : Prop :=
  ContinuousOnMatrixCondition → ∀ g M : ℕ, 0 < M → ThetaEmbeddingBounds.ThetaMapCompactLocalPreimage g M →
    ThetaEmbeddingBounds.ThetaMapFiberNearbyParams g M → ExistsNearbyThetaPreimage g M

def ArithmeticAbelianHeightsCondition_153 : Prop :=
  ContinuousOnMatrixCondition → MatrixSymplecticGroupCondition_5 → ThetaVectorNeZeroEven →
    ∀ (g : ℕ) (c : ℝ), 0 < c → MatrixSiegelCondition_146 g c → ∀ M₁ : ℕ, ReducedThetaConstBoundsFrom g c M₁ →
      ∀ M : ℕ, 0 < M → 4 ∣ M → M₁ ≤ M → ThetaEmbeddingBounds.ThetaMapCompactLocalPreimage g M

def ArithmeticAbelianHeightsCondition_450 : Prop :=
  MatrixIsSymmCondition_2 → ThetaMatchHolomorphicLift → ThetaMatchLiftQuasiPeriodic → QuasiPeriodicEntireMapIsAffine → ThetaFiberIsLatticeCoset →
    AffineThetaMatchSymplectic → ExistsCongruentThetaNullNeZero →
    ∀ g K K₂ : ℕ, 0 < K → 0 < K₂ → ThetaMatchOnTorsionExtendsOfDvd g 2 K →
      MatrixSymplecticGroupCondition_4 g 2 K₂ →
      ∀ M : ℕ, 0 < M → 2 * K * K₂ ∣ M → ThetaEmbeddingBounds.ThetaMapFiberNearbyParams g M

def ArithmeticAbelianHeightsCondition_448 : Prop :=
  MatrixIsSymmCondition_2 → ThetaMatchHolomorphicLift → ThetaMatchLiftQuasiPeriodic → QuasiPeriodicEntireMapIsAffine → ThetaFiberIsLatticeCoset →
    AffineThetaMatchSymplectic → ExistsCongruentThetaNullNeZero → ThetaVectorNeZero →
    ∀ g K₁ K₂ K₃ : ℕ, 0 < K₁ → 0 < K₂ → 0 < K₃ → ThetaMatchOnTorsionExtendsOfDvd g 2 K₁ →
      MatrixSymplecticGroupCondition_23 g 2 K₂ → MatrixSymplecticGroupCondition_3 g K₃ →
      ∀ M : ℕ, 0 < M → 2 * K₁ * K₂ * K₃ ∣ M → ThetaEmbeddingBounds.ScaledThetaJacobianWellDefined g M

end Arithmetic.AbelianHeights.ThetaEmbeddingBounds
