import P.DiophantineApplications.PadicValuationGraphs.FourTermSolution
import P.DiophantineApplications.PadicValuationGraphs.IsCurveFunctionField

noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.ValuationComplexes Arithmetic.PadicValuationGraphs

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalSystem 2 K F D)

def FieldCharZeroCharZeroQuotData (t : F) : Prop := MaxCondition_4 S.baseValuation t ∧ ∀ g, S.baseValuation (D g * t) ≤ S.baseValuation g * S.baseValuation (D t)
def PrimrecSuccBaseCondition (X : Set S.Dir) : Prop := ∃ t, FieldCharZeroCharZeroQuotData S t ∧ D t ≠ 0 ∧ ∀ g, g ≠ 0 → S.baseValuation (D g * t) = S.baseValuation g * S.baseValuation (D t) →
  ∀ d, ord (S.w d g) - 1 ≤ ord (S.w d (D g)) ∧ (0 ≤ ord (S.w d g) → 0 ≤ ord (S.w d (D g))) ∧
    (d ∈ X → ord (S.w d g) ≤ ord (S.w d (D g)))
def SubalgebraBaseCondition (q : F → F) (base : Set F) (d : S.Dir) : Prop :=
  ∃ R : Subalgebra K F, (∀ g ∈ base, g ∈ R ∧ g⁻¹ ∈ R) ∧
    ∀ g ∈ R, D g ∈ R ∧ S.δ d g ∈ R ∧ q g ∈ R ∧ 0 ≤ ord (S.w d g)
def ValuationPlaceCondition (q : F → F) (argumentInProof_450 : Set F) (d : S.Dir) : Prop :=
  ∃ v : Valuation F Γ, PlaceImpl K v ∧ (∃ t, ord (v t) = 1) ∧
    (∀ g, D g ≠ 0 → (0 ≤ ord (v g) → 0 ≤ ord (v (D g))) ∧ -1 ≤ ord (v (D g)) - ord (v g)) ∧
    (∀ g, v (S.δ d g) ≤ v g ∧ v (q g) ≤ v g ^ 2) ∧
    ∀ g ∈ argumentInProof_450, ord (S.w d g) = ord (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1)

variable (D) in
structure ValuationEvalCondition (base : Set F) (T : (F → F) → (F → F) → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → DirectionalSystem 2 K F D
  q : ∀ x, (S x).Dir → F → F
  frob : ∀ x d, BoundMaxOfFnData ((S x).w d) ((S x).δ d) (q x d)
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ x d, (∃ e', Edge ⟨x, d⟩ e') ∨ SubalgebraBaseCondition (S x) (q x d) base d ∨
    ValuationPlaceCondition (S x) (q x d) (T ((S x).δ d) (q x d)) d
  edge : ∀ e e', Edge e e' → (S e.1).δ e.2 = (S e'.1).δ e'.2 ∧ q e.1 e.2 = q e'.1 e'.2 ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ T ((S e.1).δ e.2) (q e.1 e.2), ord ((S e'.1).w e'.2 g) = -ord ((S e.1).w e.2 g) ∧
      logSize ((S e'.1).w e'.2 g) = logSize ((S e.1).w e.2 g) - len * ord ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x
  evalInProof_2 : ∀ x, Set (S x).Dir
  height : V → ℕ
  levelSeven : ∀ x, PrimrecSuccBaseCondition (S x) (evalInProof_2 x)
  side : ∀ e e', Edge e e' → e.2 ∈ evalInProof_2 e.1 ∨ (evalInProof_2 e'.1 = {e'.2} ∧ height e'.1 < height e.1)
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (S x).w d g < (S x).w d h
  marks : ∀ v, PlaceImpl K v → (∃ g ∈ base, ord (v g) ≠ 0) →
    ∃ x d, generatorsCondition 2 K (T ((S x).δ d) (q x d)) ((S x).w d) ((S x).δ d) v

variable (D) in
def BaseCondition_3 : Prop := ∀ (base : Set F) (T : (F → F) → (F → F) → Set F), base.Finite → (∀ δ q, (T δ q).Finite) →
  Nonempty (ValuationEvalCondition D base T)

def BaseConditionCondition : Prop := AbsoluteValueCastCondition fun p _ _ _ _ D => p = 2 → PairSpaceCondition D ∧ BaseCondition_3 D

end Arithmetic.LevelSeven
