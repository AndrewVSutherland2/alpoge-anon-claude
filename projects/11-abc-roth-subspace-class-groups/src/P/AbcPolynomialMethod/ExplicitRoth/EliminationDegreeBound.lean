import P.AbcPolynomialMethod.BinaryFormValueBounds.AuxParamE

section

namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth

def eliminationDegreeBound (S N : ℕ) : ℕ := (N + S + 4) ^ (2 * S + 2)

def paramH (n d t : ℕ) : ℕ := eliminationDegreeBound (2 * (n - 1)) (auxParamE n d t) + auxParamK n d t + 4 * n

def sizeParam (n d t : ℕ) : ℕ := 6 * paramH n d t + auxParamE n d t + 8 * (d + 2)

def binaryFormCutoff (B : ℕ → ℕ) (n d t : ℕ) : ℕ :=
  generalPairThreshold (vanishingThreshold (B (sizeParam n d t)) (B (sizeParam n d t)) (sizeParam n d t)) d

def AdmCondition (k : ℕ → ℕ → ℕ → ℕ) (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ : ℕ, FormBoundParams n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      MvPolynomialLogCondition n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1))

end ExplicitBounds.RothTheorem
