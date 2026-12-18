module
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition3

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial

variable {g : ℕ}

def matrixElim (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → CharZeroDerivationRankGermData g M) : ℂ :=
  (Matrix.of fun s t : Option (Fin g) =>
    t.elim (expInProof_2 M τ z (I s)) fun j =>
      fderiv ℂ (fun w => expInProof_2 M τ w (I s)) z (Pi.single j 1)).det

def universalThetaCone (g M : ℕ) : Set (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ ∧ ∃ (z : Fin g → ℂ) (s r : ℂ),
    x = Sum.elim (s • expInProof_4 M τ) (r • fun c => expInProof_2 M τ z c)}

def idealMvPolynomial_10 (g M : ℕ) : Ideal (MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) :=
  vanishingIdeal ℂ (universalThetaCone g M)

def ZeroLocusEvalCondition : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (idealMvPolynomial_10 g M),
      (∃ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T ∧
        eval (fun c => x (Sum.inl c)) (mvPolynomialInProof_24 T) ≠ 0) →
      (∃ c : CharZeroDerivationRankGermData g M, x (Sum.inr c) ≠ 0) → x ∈ universalThetaCone g M

def MatrixSiegelCondition_6 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : arithmeticAbelianHeights g → ℂ, ‖t‖ < ε → SiegelImpl (matrixInProof_77 τ t)) ∧
    ∀ c : CharZeroDerivationRankGermData g M,
      ContDiffOn ℂ 1 (fun p : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) =>
        expInProof_2 M (matrixInProof_77 τ p.1) p.2 c) (Metric.ball 0 ε ×ˢ Set.univ)

def ExistsThetaJacobianNeZeroOfReduced : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → MinCondition c τ →
      ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → CharZeroDerivationRankGermData g M, matrixElim M τ z I ≠ 0

def ExistsThetaJacobianNeZero : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → CharZeroDerivationRankGermData g M, matrixElim M τ z I ≠ 0

def ArithmeticAbelianHeightsCondition_207 : Prop :=
  MatrixSymplecticGroupCondition → MatrixSiegelCondition_8 → SymplecticGroupToEmbeddingCondition → MatrixSiegelCondition_6 →
    ExistsThetaJacobianNeZeroOfReduced → ExistsThetaJacobianNeZero

def UniversalThetaConeRelClosed : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (universalThetaCone g M),
      (∃ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T ∧
        eval (fun c => x (Sum.inl c)) (mvPolynomialInProof_24 T) ≠ 0) →
      (∃ c : CharZeroDerivationRankGermData g M, x (Sum.inr c) ≠ 0) → x ∈ universalThetaCone g M

def ArithmeticAbelianHeightsCondition_132 : Prop :=
  MatrixSymplecticGroupCondition → MatrixSiegelCondition_8 → SymplecticGroupToEmbeddingCondition → MatrixSiegelCondition_6 →
    ThetaConstBoundsOnReduced → ExistsLevelTwoThetaNeZero → UniversalThetaConeRelClosed

def IsPrimeCondition_3 : Prop :=
  ∀ g M : ℕ, (idealMvPolynomial_10 g M).IsPrime

def ArithmeticAbelianHeightsCondition_98 : Prop :=
  MatrixSiegelCondition_6 → IsPrimeCondition_3

def MvPolynomialAevalCondition_15 : Prop :=
  ∀ (g M : ℕ)
    (q : Fin (g * (g + 1) / 2 + g + 3) → MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + g + 3)) ℂ, R ≠ 0 ∧ aeval q R ∈ idealMvPolynomial_10 g M

def ArithmeticAbelianHeightsCondition_107 : Prop :=
  IsPrimeCondition_3 → MvPolynomialAevalCondition_15 → ExistsThetaFrameDetNeZero →
    ExistsThetaJacobianNeZero → MatrixSiegelCondition_5 → MatrixSiegelCondition_6 → UniversalThetaConeRelClosed →
      IdealMvPolynomialCondition_20 → IdealMvPolynomialCondition_24 → PolynomialMvPolynomialCondition_6 →
        IdealMvPolynomialCondition_15 → ZeroLocusEvalCondition

end Arithmetic.AbelianHeights
