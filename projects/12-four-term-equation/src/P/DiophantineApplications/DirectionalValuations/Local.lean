import P.DiophantineApplications.PadicValuationGraphs.EighthPowerSolution
import P.DiophantineApplications.PadicValuationGraphs.IsCurveFunctionField

noncomputable section
namespace Arithmetic.FourTermEighthPowers
open Classical Arithmetic.ValuationComplexes Arithmetic.PadicValuationGraphs IntermediateField

def OddUnivCondition : Prop := ∀ c : Fin 4 → ℤ, (∀ i, Odd (c i)) →
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ ∑ i, c i * y i ^ 8 = 0 ∧ (∀ i, y i ≠ 0) ∧
    ∀ i j, i ≠ j → c i * y i ^ 8 + c j * y j ^ 8 ≠ 0}.Finite
def EighthPowerEquationsFinite : Prop :=
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ y 0 ^ 8 + y 1 ^ 8 = y 2 ^ 8 + y 3 ^ 8 ∧
    y 0 ^ 8 ≠ y 2 ^ 8 ∧ y 0 ^ 8 ≠ y 3 ^ 8}.Finite ∧
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ y 0 ^ 8 + y 1 ^ 8 + y 2 ^ 8 = y 3 ^ 8}.Finite

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalSystem 2 K F D)
  (a : Fin 4 → F) (ζ : F) (X : Γ)
def MatrixAlgCondition : Prop := ∃ i j, S.baseValuation (a i) = maxCoordinateValuation S.baseValuation a ∧ ∀ c : K, ¬ S.baseValuation (a j / a i - algebraMap K F c) < 1
def Xi2LeSq : Prop := X ≠ 0 ∧ ord X = 0 ∧ xi2 D S.baseValuation S.δ0 a ζ ≤ X ^ 2 ∧ ∀ d, xi2 D (S.w d) (S.δ d) a ζ ≤ X ^ 2
def Top : Prop := Xi2LeSq S a ζ X ∧ xi2 D S.baseValuation S.δ0 a ζ = X ^ 2 ∧ secondaryRatio D S.baseValuation S.δ0 a ζ ≤ S.baseValuation 2 * X ∧
  ∀ d, secondaryRatio D (S.w d) (S.δ d) a ζ ≤ S.w d 2 * X
def Flat : Prop := X ≠ 0 ∧ ord X = 0 ∧ FlatAt D S.baseValuation S.δ0 a X ∧ ∀ d, FlatAt D (S.w d) (S.δ d) a X
def EtaleCoordinatesCondition_4 (L : Γ) : Prop := wronskianToPairRatio D S.baseValuation a = L ∧ (∀ d, wronskianToPairRatio D (S.w d) a = L) ∧
  (S.baseValuation (a 0) = S.baseValuation (a 1) → S.baseValuation (a 2) = S.baseValuation (a 3) →
    ∃ κ : K, S.baseValuation (lam D a - algebraMap K F κ) < S.baseValuation (algebraMap K F κ))
def PrimrecSuccPlaceCondition (d : S.Dir) : Prop := IsSmallEighthPowerGap (S.w d) a ∧ ord (firstPairValuationRatio (S.w d) a) < 0
def PlaceMaxCondition (K : Type) [Field K] [Algebra K F] (a : Fin 4 → F) : Prop :=
  ∀ u, PlaceImpl K u → ∀ i j, i ≠ j → max (u (a i)) (u (a j)) = maxCoordinateValuation u a
end

def ForAllDataInProof (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F},
    DirectionalSystem 2 K F D → (Fin 4 → F) → F → Γ → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ), z ^ 8 = -1 → EighthPowerSolution D a → P S a (algebraMap K F z) X

def ValuationSubmonoidCondition : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (w : Valuation F Γ) (δ : F → F), w 2 < 1 → IsApproximateDerivation 2 w δ →
  (∀ a : Fin 4 → F, a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 →
    w (4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) +
      (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ w 2 * maxCoordinateValuation w a ^ 8) ∧
  ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
    max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))
def ForAllDataValCondition : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} S a ζ _ => xi2 D S.baseValuation S.δ0 a ζ ≠ 0 ∧ ∀ d,
  xi2 D (S.w d) (S.δ d) a ζ ≠ 0 ∧ logSize (xi2 D (S.w d) (S.δ d) a ζ) = logSize (xi2 D S.baseValuation S.δ0 a ζ) ∧
  ∀ i, (∃ s, WronskianValuationBounds D S.baseValuation S.δ0 (orientedPairingTuple a ζ (i, s))) → ∃ s, WronskianValuationBounds D (S.w d) (S.δ d) (orientedPairingTuple a ζ (i, s))
def Choice : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F), w 2 < 1 → IsApproximateDerivation 2 w δ →
  ζ ^ 8 = -1 → EighthPowerSolution D a → ∀ q, EighthPowerSolution D (orientedPairingTuple a ζ q) ∧ (WronskianValuationBounds D w δ (orientedPairingTuple a ζ q) →
    xi2 D w δ a ζ = maxNonnegative_3 D w δ (orientedPairingTuple a ζ q) ∧ secondaryRatio D w δ a ζ = maxNonnegativeNonnegative D w δ (orientedPairingTuple a ζ q) ∧
    ∀ q', WronskianValuationBounds D w δ (orientedPairingTuple a ζ q') → q'.1 = q.1)
def ForAllDataMaxCondition : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} S a ζ X => Xi2LeSq S a ζ X → ∀ d,
  logSize (max (secondaryRatio D (S.w d) (S.δ d) a ζ) (S.baseValuation 2 * X)) = logSize (max (secondaryRatio D S.baseValuation S.δ0 a ζ) (S.baseValuation 2 * X))
def ForAllDataCondition_5 : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} S a ζ X => Xi2LeSq S a ζ X → S.baseValuation 2 * X < secondaryRatio D S.baseValuation S.δ0 a ζ →
  (∀ d, secondaryRatio D (S.w d) (S.δ d) a ζ ≤ secondaryRatio D S.baseValuation S.δ0 a ζ) →
  ¬ MatrixAlgCondition S a ∧ ∀ d, secondaryRatio D (S.w d) (S.δ d) a ζ = secondaryRatio D S.baseValuation S.δ0 a ζ
def ForAllDataValuationIdentityCondition : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} S a ζ _ => ∀ d B, baseSet D a ⊆ B → S.HasStableSubalgebra B d →
  0 ≤ ord (xi2 D (S.w d) (S.δ d) a ζ) ∧ 0 ≤ ord (secondaryRatio D (S.w d) (S.δ d) a ζ) ∧ ∀ g ∈ baseSet D a, ord (S.w d g) = 0
def SubmonoidEndPlaceCondition : Prop := ForAllDataInProof fun {K _} _ _ _ {D} S a ζ _ => PlaceMaxCondition K a → ∀ d n, 0 ≤ n →
  S.HasComparisonValuation (boundedTestProducts D (S.δ d) a ζ) n d → 0 ≤ ord (xi2 D (S.w d) (S.δ d) a ζ) ∧ 0 ≤ ord (secondaryRatio D (S.w d) (S.δ d) a ζ) ∧
  0 ≤ ord (maxWronskianRatio D (S.w d) a) ∧ ∀ q, ord (firstPairValuationRatio (S.w d) (orientedPairingTuple a ζ q)) = 0 ∧ 0 ≤ ord (pairedWronskianRatio D (S.w d) (orientedPairingTuple a ζ q)) ∧
    0 ≤ ord (eighthPowerGapRatio (S.w d) (orientedPairingTuple a ζ q))
def SubmonoidEndCondition_2 : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w w' : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F), ζ ^ 8 = -1 → EighthPowerSolution D a →
  (∀ g ∈ boundedTestProducts D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1)) →
  (∀ f ∈ ({fun v => xi2 D v δ a ζ, fun v => secondaryRatio D v δ a ζ, fun v => maxWronskianRatio D v a} : Set (Valuation F Γ → Γ)),
    ∃ g ∈ boundedTestProducts D δ a ζ, f w = w g ∧ f w' = w' g) ∧
  ∀ q, (WronskianValuationBounds D w δ (orientedPairingTuple a ζ q) ↔ WronskianValuationBounds D w' δ (orientedPairingTuple a ζ q)) ∧ (IsSmallEighthPowerGap w (orientedPairingTuple a ζ q) ↔ IsSmallEighthPowerGap w' (orientedPairingTuple a ζ q)) ∧
    ∀ f ∈ ({fun v => firstPairValuationRatio v (orientedPairingTuple a ζ q), fun v => smallerPairValuationRatio v (orientedPairingTuple a ζ q), fun v => pairedWronskianRatio D v (orientedPairingTuple a ζ q),
      fun v => eighthPowerGapRatio v (orientedPairingTuple a ζ q)} : Set (Valuation F Γ → Γ)), ∃ g ∈ boundedLaurentMonomials 20 (testGenerators D δ a ζ), f w = w g ∧ f w' = w' g
def NoBoundedPairingInAllDirections : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → NoBoundedPairingAt D S.baseValuation S.δ0 a ζ X →
  ∀ d, NoBoundedPairingAt D (S.w d) (S.δ d) a ζ X
def ForAllDataTopCondition_2 : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → ∀ i,
  FlatAt D S.baseValuation S.δ0 (pairingTuple ζ i a) X → Flat S (pairingTuple ζ i a) X
def ForAllDataTopCondition : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → ∀ i,
  MaxNonnegativeFullCondition D S.baseValuation S.δ0 (pairingTuple ζ i a) X → ¬ FlatAt D S.baseValuation S.δ0 (pairingTuple ζ i a) X → ¬ MatrixAlgCondition S a ∧
  (∀ d, ¬ FlatAt D (S.w d) (S.δ d) (pairingTuple ζ i a) X) ∧
  ((∀ d, xi2 D (S.w d) (S.δ d) a ζ = X ^ 2 → 0 ≤ ord (smallerPairValuationRatio (S.w d) (pairingTuple ζ i a) * maxWronskianRatio D (S.w d) a)) →
    ∀ d, xi2 D (S.w d) (S.δ d) a ζ = X ^ 2 ∧ ord (smallerPairValuationRatio (S.w d) (pairingTuple ζ i a) * maxWronskianRatio D (S.w d) a) = 0)
def ForAllDataFlatCondition : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} S a _ X => Flat S a X →
  (∀ d, wronskianToPairRatio D (S.w d) a ≤ wronskianToPairRatio D S.baseValuation a) → EtaleCoordinatesCondition_4 S a (wronskianToPairRatio D S.baseValuation a)
def ValuationBoundUltrafilterCarrier : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} S a _ X => ∀ L, Flat S a X → EtaleCoordinatesCondition_4 S a L →
  (IsSmallEighthPowerGap S.baseValuation a → S.baseValuation (scaledLamSq D a) < X ∨ ∀ d, S.w d (scaledLamSq D a) = X) ∧
  (X < S.baseValuation 2 * L ^ 2 → smallerPairValuationRatio S.baseValuation a = 1 → IsSmallEighthPowerGap S.baseValuation a ∧ (MatrixAlgCondition S a → S.baseValuation (scaledLamSq D a) < X ∧
    (∃ d, firstPairValuationRatio (S.w d) a < 1) ∧ ∃ d, firstPairValuationRatio (S.w d) (swapCoordinatePairs a) < 1))
def AddSubgroupSubmoduleCondition : Prop := ForAllDataInProof fun S a _ X => ∀ L, Flat S a X → EtaleCoordinatesCondition_4 S a L →
  Flat S (swapCoordinatePairs a) X ∧ EtaleCoordinatesCondition_4 S (swapCoordinatePairs a) L
def IsAlgClosedCharZeroCondition_11 : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} S a _ X => ∀ L d0, Flat S a X → EtaleCoordinatesCondition_4 S a L → firstPairValuationRatio S.baseValuation a < 1 →
  ¬ IsSmallEighthPowerGap S.baseValuation a → IsSmallEighthPowerGap (S.w d0) a → X = S.baseValuation 2 * firstPairValuationRatio S.baseValuation a ^ 4 * L ^ 2 ∧
  ((∃ d, PrimrecSuccPlaceCondition S a d ∧ S.w d (scaledLamSq D a) = X) ∨
    (∃ d d', d ≠ d' ∧ PrimrecSuccPlaceCondition S a d ∧ PrimrecSuccPlaceCondition S a d') ∧ ∀ d, ord (eighthPowerGapRatio (S.w d) a) = 0)
def ArithmeticCarrier_5 : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} S a _ X => ∀ L d1 d2, Flat S a X → EtaleCoordinatesCondition_4 S a L →
  X < S.baseValuation 2 * L ^ 2 → smallerPairValuationRatio S.baseValuation a = 1 → MeasureSubgroupEquivCondition S d1 → 0 < ord (S.w d1 (a 1 / a 3)) →
  (∀ d, d ≠ d1 → d ≠ d2 → ord (S.w d (a 1 / a 3)) = 0) → (∀ d, pairedWronskianRatio D (S.w d) a ≤ pairedWronskianRatio D S.baseValuation a) →
  eighthPowerGapRatio S.baseValuation a ≤ S.baseValuation 16 ∧ (ord (eighthPowerGapRatio (S.w d1) a) ≤ 2 * ord (S.w d1 (a 1 / a 3)) ∨
    ord (eighthPowerGapRatio (S.w d2) a) ≤ 2 * ord (S.w d1 (a 1 / a 3)))
def ValuationSubringCondition : Prop := ForAllDataInProof fun {_ F} _ _ _ {_} S _ _ _ => ∀ (A : F) (m : ℤ) d1 d2, 0 < m →
  S.baseValuation (A ^ 8 - 1) = S.baseValuation 8 → (∀ d, d ≠ d1 → 0 ≤ ord (S.w d (A ^ 8 - 1))) →
  -8 * m ≤ ord (S.w d1 (A ^ 8 - 1)) → 6 * m ≤ ord (S.w d2 (A ^ 8 - 1)) → False
def PlacePrimrecSuccCondition_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F)
    (u : Valuation F Γ) : Prop := PlaceImpl K u ∧ ∃ (c : Fin 4 → K) (n r : Fin 4 → ℚ) (κ : K), κ ≠ 0 ∧
  Function.Injective r ∧ n 0 ≠ n 1 ∧ n 0 ≠ n 2 ∧ n 0 + n 3 ≠ 0 ∧ ∀ i, n i ≠ 0 ∧ 8 ∣ padicValRat 2 (n i) ∧
    c i ^ 8 = n i ∧ u (a i - algebraMap K F (c i)) < 1 ∧ u (D (a i) / a i - algebraMap K F (κ * r i)) < 1
def PointImpl : Prop := ForAllDataInProof fun {K _} _ _ _ {D} S a ζ X => ∀ d u, X ≠ 0 → PlacePrimrecSuccCondition_3 D a u →
  generatorsCondition 2 K (boundedTestProducts D (S.δ d) a ζ) (S.w d) (S.δ d) u → ¬ NoBoundedPairingAt D (S.w d) (S.δ d) a ζ X ∧
  ∀ i, FlatAt D (S.w d) (S.δ d) (pairingTuple ζ i a) X → X < S.w d 2 * wronskianToPairRatio D (S.w d) (pairingTuple ζ i a) ^ 2

def SubmonoidEndCondition (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {V : Type},
    (V → DirectionalSystem 2 K F D) → (Fin 4 → F) → F → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F) (C : Complex 2 K F D B fun δ => boundedTestProducts D δ a (algebraMap K F z)),
    z ^ 8 = -1 → EighthPowerSolution D a → PlaceMaxCondition K a → baseSet D a ⊆ B → Core C → P C.S a (algebraMap K F z)
def TopPermConditionCondition : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {D _} S a ζ => (∃ x, MatrixAlgCondition (S x) a) ∧ ∃ X, (∃ x, Top (S x) a ζ X) ∧
  ∀ x, xi2 D (S x).baseValuation (S x).δ0 a ζ = X ^ 2 → Top (S x) a ζ X
def PermCondition : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {D _} S a ζ => ∃ X, X ≠ 0 ∧
  ((∀ x d, NoBoundedPairingAt D ((S x).w d) ((S x).δ d) a ζ X) ∨
    ∃ i L, ∀ x, Flat (S x) (pairingTuple ζ i a) X ∧ EtaleCoordinatesCondition_4 (S x) (pairingTuple ζ i a) L)
def SubWordMatrixWordData : Prop := SubmonoidEndCondition fun S a ζ => ∀ X i L, (∀ x, Flat (S x) (pairingTuple ζ i a) X ∧ EtaleCoordinatesCondition_4 (S x) (pairingTuple ζ i a) L) →
  ∀ x, (S x).baseValuation 2 * L ^ 2 ≤ X
def FrameGenusCondition : Prop := ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
  (c : Fin 4 → K) (a : Fin 4 → F), PairSpaceCondition D → (∀ i, c i ≠ 0 ∧ a i ≠ 0) → ∑ i, algebraMap K F (c i) * a i ^ 8 = 0 →
  (∀ i j, i ≠ j → algebraMap K F (c i) * a i ^ 8 + algebraMap K F (c j) * a j ^ 8 ≠ 0) → (∃ i j, coordinateWronskian D a i j ≠ 0) →
  (∀ i j, i ≠ j → coordinateWronskian D a i j ≠ 0) ∧ PlaceMaxCondition K a ∧ ∀ u, PlaceImpl K u → ∃ g, u g ≤ 1 ∧ u (D g) = 1
def CharZeroDerivationCondition_12 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (t : L), IsCurveFunctionField k L →
  k⟮t⟯ = ⊤ → ∃ (D : Derivation k L L) (u : Valuation L Γ), PairSpaceCondition D ∧ PlaceImpl k u ∧ ∀ g, u g ≤ 1 → u (D g) < 1
def NoEighthRootResiduePlace : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (a : Fin 4 → F) (u : Valuation F Γ), PairSpaceCondition D → SubgroupSubalgebraCondition 2 D → EighthPowerSolution D a → ¬ PlacePrimrecSuccCondition_3 D a u

def GivenValuationInputs (P : Prop) : Prop := ValuationSubmonoidCondition → Choice → ForAllDataValCondition → P
def ChoicePermConditionCondition : Prop := ForAllDataValCondition → ForAllDataMaxCondition → ForAllDataCondition_5 → ForAllDataValuationIdentityCondition → SubmonoidEndPlaceCondition → SubmonoidEndCondition_2 → TopPermConditionCondition
def PlaceMaxPermConditionCondition : Prop := Choice → ForAllDataValCondition → ForAllDataValuationIdentityCondition → SubmonoidEndPlaceCondition → SubmonoidEndCondition_2 → TopPermConditionCondition → NoBoundedPairingInAllDirections → ForAllDataTopCondition_2 →
  ForAllDataTopCondition → ForAllDataFlatCondition → PermCondition
def ChoicePermConditionCondition_2 : Prop := Choice → ForAllDataValuationIdentityCondition → SubmonoidEndPlaceCondition → SubmonoidEndCondition_2 → TopPermConditionCondition → ValuationBoundUltrafilterCarrier → AddSubgroupSubmoduleCondition → IsAlgClosedCharZeroCondition_11 → ArithmeticCarrier_5 → ValuationSubringCondition → SubWordMatrixWordData
def NoEighthRootReductionOfCases : Prop := FrameGenusCondition → PermCondition → SubWordMatrixWordData → PointImpl → NoEighthRootResiduePlace
def FilterConditionLocalCondition : Prop := MvPolynomialPolynomialConstBallData → FilterCondition_3 → TopologicalSpaceNcardCondition → FrameGenusCondition → CharZeroDerivationCondition_12 → NoEighthRootResiduePlace → OddUnivCondition
def ChoiceCondition : Prop := ValuationSubmonoidCondition → Choice
def AlgPlaceMaxCondition : Prop := ValuationSubmonoidCondition → Choice → ForAllDataValCondition
def ArithmeticCondition_280 : Prop := OddUnivCondition → EighthPowerEquationsFinite

theorem subgroupDecayLog_2 (e1 : MvPolynomialPolynomialConstBallData) (e2 : FilterCondition_3) (e3Impl : TopologicalSpaceNcardCondition) (r : ValuationSubmonoidCondition) (c : ChoiceCondition)
    (t : AlgPlaceMaxCondition) (h1 : GivenValuationInputs ForAllDataMaxCondition) (h2 : GivenValuationInputs ForAllDataCondition_5) (h3 : ForAllDataValuationIdentityCondition) (h4 : SubmonoidEndPlaceCondition) (h5 : SubmonoidEndCondition_2)
    (h6Impl : GivenValuationInputs NoBoundedPairingInAllDirections) (h7 : GivenValuationInputs ForAllDataTopCondition_2) (h8Impl : GivenValuationInputs ForAllDataTopCondition) (h9Impl : GivenValuationInputs ForAllDataFlatCondition) (h10Impl : GivenValuationInputs ValuationBoundUltrafilterCarrier)
    (depInProof_131 : AddSubgroupSubmoduleCondition) (h11Impl : GivenValuationInputs IsAlgClosedCharZeroCondition_11) (h12 : GivenValuationInputs ArithmeticCarrier_5) (h13 : ValuationSubringCondition) (depCondition_6 : GivenValuationInputs PointImpl) (g1 : ChoicePermConditionCondition) (g2 : PlaceMaxPermConditionCondition)
    (continuousLinearMapInProof : ChoicePermConditionCondition_2) (subgroupInProof_2 : FrameGenusCondition) (decayLog : CharZeroDerivationCondition_12) (liftExistsNatGe : NoEighthRootReductionOfCases) (impLieMem : FilterConditionLocalCondition) : OddUnivCondition :=
  have c := c r
  have t := t r c
  have e := g1 t (h1 r c t) (h2 r c t) h3 h4 h5
  impLieMem e1 e2 e3Impl subgroupInProof_2 decayLog (liftExistsNatGe subgroupInProof_2 (g2 c t h3 h4 h5 e (h6Impl r c t) (h7 r c t) (h8Impl r c t) (h9Impl r c t))
    (continuousLinearMapInProof c h3 h4 h5 e (h10Impl r c t) depInProof_131 (h11Impl r c t) (h12 r c t) h13) (depCondition_6 r c t))

end Arithmetic.FourTermEighthPowers
