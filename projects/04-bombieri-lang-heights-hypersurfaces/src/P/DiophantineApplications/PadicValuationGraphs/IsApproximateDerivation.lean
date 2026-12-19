import Mathlib

noncomputable section
namespace Arithmetic.ValuationComplexes
open Classical

abbrev Γ := WithZero (Multiplicative (ℝ ×ₗ ℤ))

def logSize (γ : Γ) : ℝ := if h : γ = 0 then 0 else (ofLex (Multiplicative.toAdd (WithZero.unzero h))).1
def ord (γ : Γ) : ℤ := if h : γ = 0 then 0 else -(ofLex (Multiplicative.toAdd (WithZero.unzero h))).2

variable (p : ℕ) (K F : Type) [Field K] [Field F] [Algebra K F]

structure IsApproximateDerivation {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) : Prop where
  add : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w p * max (w g) (w h)
  mul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w p * (w g * w h)
  prime : w (δ p - p) ≤ w p * w p

structure DirectionalSystem (D : Derivation K F F) where
  baseValuation : Valuation F Γ
  δ0 : F → F
  Dir : Type
  w : Dir → Valuation F Γ
  δ : Dir → F → F
  small : baseValuation p < 1
  ord_baseValuation_eq_zero : ∀ g, ord (baseValuation g) = 0
  size : ∀ d g, logSize (w d g) = logSize (baseValuation g)
  const : ∀ d (c : K), ord (w d (algebraMap K F c)) = 0
  scale : ∀ g, ∃ c : K, baseValuation g = baseValuation (algebraMap K F c)
  value : ∀ d g, w d g ≤ 1 → ∃ c : K, w d (g - algebraMap K F c) < 1
  fin : ∀ g, {d | ord (w d g) ≠ 0}.Finite
  sum : ∀ g, ∑ᶠ d, ord (w d g) = 0
  regular : ∀ g, (∀ d, w d g ≤ 1) → ∃ c : K, baseValuation (g - algebraMap K F c) < 1
  base_isApproximateDerivation : IsApproximateDerivation p baseValuation δ0
  ap : ∀ d, IsApproximateDerivation p (w d) (δ d)
  compat : ∀ d, ∃ φ : F, ∀ g, baseValuation (δ d g - δ0 g - φ * D g) ≤ baseValuation p * baseValuation g

variable {p K F} {D : Derivation K F F}

def DirectionalSystem.HasGaussApproximation (S : DirectionalSystem p K F D) : Prop :=
  ∃ s : F, (∀ P : Polynomial K, S.baseValuation (Polynomial.aeval s P) =
      P.support.sup fun n => S.baseValuation (algebraMap K F (P.coeff n))) ∧
    ∀ g, g ≠ 0 → ∃ P Q : Polynomial K, S.baseValuation (g - Polynomial.aeval s P / Polynomial.aeval s Q) < S.baseValuation g

def DirectionalSystem.HasStableSubalgebra (S : DirectionalSystem p K F D) (base : Set F) (d : S.Dir) : Prop :=
  ∃ R : Subalgebra K F, (∀ g ∈ base, g ∈ R ∧ g⁻¹ ∈ R) ∧
    ∀ g ∈ R, D g ∈ R ∧ S.δ d g ∈ R ∧ 0 ≤ ord (S.w d g)

def DirectionalSystem.HasComparisonValuation (S : DirectionalSystem p K F D) (argumentInProof_450 : Set F) (n : ℤ) (d : S.Dir) : Prop :=
  ∃ u : Valuation F Γ, (∀ g, logSize (u g) = 0) ∧ (∀ c : K, ord (u (algebraMap K F c)) = 0) ∧
    (∀ g, D g ≠ 0 → (0 ≤ ord (u g) → n ≤ ord (u (D g))) ∧ n - 1 ≤ ord (u (D g)) - ord (u g)) ∧
    (∀ g, u (S.δ d g) ≤ u g) ∧
    ∀ g ∈ argumentInProof_450, ord (S.w d g) = ord (u g) ∧ (S.w d g ≤ 1 → u g ≤ 1)

variable (p K F D)

structure Complex (base : Set F) (argumentInProof_450 : (F → F) → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → DirectionalSystem p K F D
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ x d, (∃ e', Edge ⟨x, d⟩ e') ∨ (S x).HasStableSubalgebra base d ∨
    ∃ n : ℤ, 0 ≤ n ∧ (S x).HasComparisonValuation (argumentInProof_450 ((S x).δ d)) n d
  edge : ∀ e e', Edge e e' → (S e.1).δ e.2 = (S e'.1).δ e'.2 ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ argumentInProof_450 ((S e.1).δ e.2), ord ((S e'.1).w e'.2 g) = -ord ((S e.1).w e.2 g) ∧
      logSize ((S e'.1).w e'.2 g) = logSize ((S e.1).w e.2 g) - len * ord ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x

variable {p K F D}

structure Complex.Rooting {base : Set F} {argumentInProof_450 : (F → F) → Set F} (C : Complex p K F D base argumentInProof_450)
    (R : Subalgebra K F) where
  up : ∀ x, (C.S x).Dir
  height : C.V → ℕ
  hasGaussApproximation : ∀ x, (C.S x).HasGaussApproximation
  top : (C.S C.root).HasComparisonValuation (argumentInProof_450 ((C.S C.root).δ (up C.root))) 2 (up C.root)
  parent : ∀ x, x ≠ C.root → ∃ y d, d ≠ up y ∧ C.Edge ⟨x, up x⟩ ⟨y, d⟩ ∧ height x < height y
  child : ∀ x d e', d ≠ up x → C.Edge ⟨x, d⟩ e' → e'.2 = up e'.1 ∧ height e'.1 < height x
  edgeInProof_3 : ∀ x e', C.Edge ⟨x, up x⟩ e' → e'.2 ≠ up e'.1
  poly : ∀ x, ∀ g ∈ R, D g ∈ R ∧ (C.S x).δ0 g ∈ R ∧
    ∀ d, (C.S x).δ d g ∈ R ∧ (d ≠ up x → 0 ≤ ord ((C.S x).w d g))

def boundedLaurentMonomials (N : ℕ) (L : List F) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ N) ∧ g = ∏ i, L.get i ^ e i}

def PrimePadicAlgClCondition : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ l : PadicAlgCl p → PadicAlgCl p,
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicAlgCl p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : PadicAlgCl p)‖

def ExistsRootedRatFuncComplex : Prop := ∀ (p : ℕ) [Fact p.Prime],
  ∃ D : Derivation (PadicAlgCl p) (RatFunc (PadicAlgCl p)) (RatFunc (PadicAlgCl p)), D RatFunc.X = 1 ∧
  ∀ (base : Set (RatFunc (PadicAlgCl p))) (argumentInProof_450 : (_ → _) → Set (RatFunc (PadicAlgCl p))),
    base.Finite → (∀ δ, (argumentInProof_450 δ).Finite) →
    ∃ C : Complex p (PadicAlgCl p) (RatFunc (PadicAlgCl p)) D base argumentInProof_450,
      Nonempty (C.Rooting (Algebra.adjoin (PadicAlgCl p) {RatFunc.X}))

def UniformCondition : Prop := PrimePadicAlgClCondition → ExistsRootedRatFuncComplex

def PrimeIsAlgClosedCondition_12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (w : Valuation F Γ) (δ : F → F) (n : ℕ) (a : Fin n → F), Odd p → w p < 1 → IsApproximateDerivation p w δ →
  ∑ i, a i ^ p = 0 →
  w (∑ i, a i ^ (p - 1) * δ (a i) - (∑ i, a i) ^ p / p) ≤ w p * (Finset.univ.sup fun i => w (a i)) ^ p

def PrimeCharZeroCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharZero F] (w : Valuation F Γ)
  (δ : F → F) (s : F), Odd p → w p < 1 → IsApproximateDerivation p w δ → w s < 1 →
  w (δ (1 + (s - 1) ^ p) / p - (s - 1) ^ (p - 1) * δ s - (1 + (s - 1) ^ p - s ^ p) / p) ≤
    max (w (1 + (s - 1) ^ p)) (w p * w s)

def OddPrimeDerivationEstimates : Prop := PrimeIsAlgClosedCondition_12 ∧ PrimeCharZeroCondition

end Arithmetic.ValuationComplexes
