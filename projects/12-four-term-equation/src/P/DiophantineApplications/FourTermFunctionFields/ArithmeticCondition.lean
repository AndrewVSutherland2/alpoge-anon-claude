import P.DiophantineApplications.FourTermFunctionFields.Lam
import P.DiophantineApplications.TwoAdicResidueFields.ArithmeticCondition

noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.ValuationComplexes Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven

def GenusTranscendentalCondition : Prop := ∀ (L : Type) [Field L] [Algebra ℂ L] (u : Fin 4 → L), IsCurveFunctionField ℂ L → functionFieldGenus ℂ L ≤ 1 →
  ∑ i, u i = 0 → (∀ i, u i ≠ 0) → (∀ i j, i ≠ j → u i + u j ≠ 0) → (∃ i j, Transcendental ℂ (u i / u j)) →
  PlacePrimrecSuccCondition ℂ u (fun _ e => e = 0 ∨ 7 ≤ e) → TwoAdicEighthPowers.IsExceptionalEighthPowers fun i => algebraMap L (AlgebraicClosure L) (u i)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) (S : DirectionalSystem 2 K F D)
def PlacePrimrecSuccCondition_2 (q : F → F) (T : Set F) (d : S.Dir) (v : Valuation F Γ) : Prop := PlaceImpl K v ∧ (∃ t, ord (v t) = 1) ∧
  (∀ g, D g ≠ 0 → (0 ≤ ord (v g) → 0 ≤ ord (v (D g))) ∧ -1 ≤ ord (v (D g)) - ord (v g)) ∧
  (∀ g, v (S.δ d g) ≤ v g ∧ v (q g) ≤ v g ^ 2) ∧ ∀ g ∈ T, ord (S.w d g) = ord (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1)
def ValuationSubringMvPolynomial {B : Set F} {T : (F → F) → (F → F) → Set F} (C : ValuationEvalCondition D B T) : Prop :=
  (∃ l : K → K, ∀ x d c, (C.S x).δ d (algebraMap K F c) = algebraMap K F (l c)) ∧
  ∀ v, PlaceImpl K v → (∃ g ∈ B, ord (v g) ≠ 0) → ∃ x d v', (∀ g, v g ≤ 1 ↔ v' g ≤ 1) ∧
    PlacePrimrecSuccCondition_2 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v'
variable (D) in
def ProjectiveVarietiesCondition_9 : Prop := ∀ (B : Set F) (T : (F → F) → (F → F) → Set F), B.Finite → (∀ δ q, (T δ q).Finite) →
  ∃ C : ValuationEvalCondition D B T, ValuationSubringMvPolynomial C
def PrimrecSuccOneCondition (L Θ : Γ) : Prop := L ≠ 0 ∧ ord L = 0 ∧ Θ ≠ 0 ∧ ord Θ = 0 ∧ Θ < 1 ∧ One D S.baseValuation S.δ0 u L Θ ∧
  ∀ d, One D (S.w d) (S.δ d) u L Θ
def IsNeronIsProperCondition (L Θ : Γ) : Prop := smallerPairValuationRatio S.baseValuation u = 1 → S.baseValuation (gam D u) ^ 7 ≤ S.baseValuation 2 ^ 7 * Θ ^ 4 * L ^ 7
def DirPrimrecSuccCondition (Θ : Γ) : Prop := zzImpl D S.baseValuation u ≤ S.baseValuation 2 ^ 4 * Θ ^ 2 ∧ ∀ d, zzImpl D (S.w d) u ≤ S.baseValuation 2 ^ 4 * Θ ^ 2
def PrimrecSuccCondition (Θ : Γ) (d : S.Dir) : Prop := ∀ b ∈ [sumIdentityUnfoldEq (S.w d) u, swapCoordinatePairs (sumIdentityUnfoldEq (S.w d) u)],
  ord (S.w d (b 0 / b 1)) = 8 → S.w d (b 0 * b 1 * (tA D b ^ 2 / 8) ^ 4 / b 3 ^ 2) ≤ S.baseValuation 8 ^ 4 * Θ ^ 2
end

def LieRingLieAlgebraCondition (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    DirectionalSystem 2 K F D → Γ → Prop) : Prop :=
  submonoidEnd_2 fun {K F} _ _ _ D u => ∀ (S : DirectionalSystem 2 K F D) L Θ, PrimrecSuccOneCondition u S L Θ → P u S Θ

def SubmonoidEndOverCondition : Prop := submonoidEnd_2 fun {K F} _ _ _ D u => PairSpaceCondition D → IsCurveFunctionField K F → ProjectiveVarietiesCondition_9 D →
  PlacePrimrecSuccCondition K u (fun _ e => e = 0 ∨ 7 ≤ e) → PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ e = 8
def DerivationPlaceCondition_2 : Prop := Over fun p _ _ _ _ D => p = 2 → ∀ l (A : GenIndexLocRedData l D), A.AtTopMeasureCondition → PairSpaceCondition D → ProjectiveVarietiesCondition_9 D
def PadicAlgClLevelSevenCondition : Prop := AbsoluteValueCastCondition fun p _ F _ _ D => p = 2 → PairSpaceCondition D ∧ IsCurveFunctionField (PadicAlgCl p) F ∧ ProjectiveVarietiesCondition_9 D
def ENNRealOfRealCondition : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C => ∀ x, LevelSeven.pairedWronskianRatio D (C.S x).baseValuation u < LevelSeven.maxWronskianRatio D (C.S x).baseValuation u →
  ∃ L Θ, ∀ y, PrimrecSuccOneCondition u (C.S y) L Θ ∧ IsNeronIsProperCondition u (C.S y) L Θ
def MatrixPrimrecSuccCondition : Prop := LieRingLieAlgebraCondition fun {_ _} _ _ _ {D} u S Θ => DirPrimrecSuccCondition u S Θ → (MatrixAlgCondition u S → S.baseValuation 2 ^ 4 * Θ ^ 2 ≤ matrixInProof_43 D S.baseValuation S.δ0 u) ∧
  ∃ Y, Y ≠ 0 ∧ ord Y = 0 ∧ Y < max (matrixInProof_43 D S.baseValuation S.δ0 u) (S.baseValuation 2 ^ 4 * Θ ^ 2) ∧ ∀ d, ∀ b ∈ [u, swapCoordinatePairs u],
    logSize (max (maxMatrix D (S.w d) (S.δ d) b) Y) = logSize (max (maxMatrix D S.baseValuation S.δ0 b) Y)
def MaxMatrixMatrixCondition : Prop := LieRingLieAlgebraCondition fun {_ _} _ _ _ {D} u S Θ => DirPrimrecSuccCondition u S Θ → MatrixCondition_34 u S Θ → ¬ MatrixAlgCondition u S → ∀ b ∈ [u, swapCoordinatePairs u],
  maxMatrix D S.baseValuation S.δ0 b = matrixInProof_43 D S.baseValuation S.δ0 u → ∀ d, maxMatrix D (S.w d) (S.δ d) b = matrixInProof_43 D S.baseValuation S.δ0 u
def MaxMatrixMatrixCondition_2 : Prop := LieRingLieAlgebraCondition fun {_ _} _ _ _ {D} u S Θ => DirPrimrecSuccCondition u S Θ → MatrixCondition_34 u S Θ → MatrixAlgCondition u S →
  ∃ b ∈ [u, swapCoordinatePairs u], ∃ d, S.w d (b 1) < S.w d (b 3) ∧ maxMatrix D (S.w d) (S.δ d) b = matrixInProof_43 D S.baseValuation S.δ0 u
def PrimrecSuccMaxCondition : Prop := LieRingLieAlgebraCondition fun {K _} _ _ _ {D} u S _ => PlacePrimrecSuccCondition K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d q,
  ValuationPlaceCondition S q (univImageUniv_2 D (S.δ d) u) d → ∀ b ∈ [sumIdentityUnfoldEq (S.w d) u, swapCoordinatePairs (sumIdentityUnfoldEq (S.w d) u)],
    ord (S.w d (b 1 / b 3)) = 0 ∧ 0 ≤ ord (maxInProof D (S.w d) (S.δ d) b) ∧
    (8 ∣ ord (S.w d (b 0 / b 1)) → 0 ≤ ord (S.w d (b 0 / b 1 * tA D b ^ 8)) ∧
      0 ≤ ord (S.w d (b 0 / b 1 * mvPolynomialInProof_56 D (S.δ d) b ^ 8))) ∧ (ord (S.w d (b 0 / b 1)) ≠ 0 →
    maxInProof D (S.w d) (S.δ d) b ≠ 0 → ord (maxInProof D (S.w d) (S.δ d) b) = 0 → ord (S.w d (b 0 / b 1)) = 8 ∧
      maxInProof D (S.w d) (S.δ d) b = S.w d (b 0 * b 1 * (tA D b * mvPolynomialInProof_56 D (S.δ d) b / 4) ^ 4 / b 3 ^ 2))
def SubmonoidEndEdgeCondition : Prop := submonoidEnd_2 fun {K _} _ _ _ D u => PlacePrimrecSuccCondition K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, subringIdentityPderivDivisibility D u ⊆ B →
  ∀ (C : ValuationEvalCondition D B fun δ _ => univImageUniv_2 D δ u) L Θ, ¬ ∀ x, PrimrecSuccOneCondition u (C.S x) L Θ ∧ DirPrimrecSuccCondition u (C.S x) Θ ∧
    ∀ d, (∃ e', C.Edge ⟨x, d⟩ e') ∨ PrimrecSuccCondition u (C.S x) Θ d
def UniformlyEncardCondition : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (u : Fin 4 → F) (v : Valuation F Γ), IsCurveFunctionField K F → PairSpaceCondition D → (∀ i, u i ≠ 0) → u 0 = 1 →
  PlacePrimrecSuccCondition K u (fun _ e => 8 ∣ e) → PlaceImpl K v → (∃ t, ord (v t) ≠ 0) →
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (j : F →ₐ[K] L) (a : Fin 4 → L), IsCurveFunctionField K L ∧ functionFieldGenus K L ≤ 1 ∧
    (∀ i, a i ^ 8 = j (u i)) ∧ ∃ O ∈ pointsImpl K L, ∀ g, j g ∈ O ↔ v g ≤ 1

def DerivationConditionCondition_2 : Prop := OverBaseCondition → SubmoduleConditionDetCondition → AevalIdentityCondition_3 → DerivationPlaceCondition_2
def ModelValConditionCondition : Prop := PrimePadicAlgClCondition → ModelInProof → OverValuationConditionCondition → OverMaxConditionCondition_2 → OverMaxConditionCondition → DerivationPlaceCondition_2 → PadicAlgClLevelSevenCondition
def ValCondition_4 : Prop := placeMax → PrimCondition → ENNRealOfRealCondition
def PlaceMaxCondition_5 : Prop := MatrixPrimrecSuccCondition → MaxMatrixMatrixCondition → MaxMatrixMatrixCondition_2 → PrimrecSuccMaxCondition → SubmonoidEndEdgeCondition
def PlaceMaxCondition_6 : Prop := placeMax → PrimCondition → ENNRealOfRealCondition → PrimrecSuccMaxCondition → SubmonoidEndEdgeCondition → SubmonoidEndOverCondition
def ArithmeticCondition_339 : Prop := BinaryPolynomialNatDegreeCondition → NumberFieldFinrankCondition_16 → PadicAlgClLevelSevenCondition → SubmonoidEndOverCondition → UniformlyEncardCondition → TwoAdicEighthPowers.CharZeroIsAlgClosedCondition_33 → GenusTranscendentalCondition

end Arithmetic.FourTermFunctionFields
