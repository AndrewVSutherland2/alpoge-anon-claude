import P.EffectiveHeightBounds.LinearRecurrences.NatDegreeLePow
import P.EffectiveHeightBounds.LinearRecurrences.EvalLeFactorial
import P.EffectiveHeightBounds.LinearRecurrences.CoeffValueHeightBounds

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

def leadingCoeffDegreeBound (s D₀ E : ℕ) : ℕ :=
  (2 * penaltyExponent s D₀) ^ s * ((matrixEntryDegBound s D₀ + 1) * E)

def factorialInProof_140 (s m D₀ E h : ℕ) : ℕ :=
  interpCoeffHeightBound (leadingCoeffDegreeBound s D₀ E) (factorialInProof_32 ((2 * penaltyExponent s D₀) ^ s)
    (matrixEntryDegBound s D₀) (matrixCoeffHeightBound s m D₀ (evalHeightBound E h (leadingCoeffDegreeBound s D₀ E))))

def factorialInProof_115 (d s m D₀ E h : ℕ) : ℕ :=
  (leadingCoeffDegreeBound s D₀ E + 1) * 3 ^ (2 * d * factorialInProof_140 s m D₀ E h)

theorem evalNeZero_36 {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {s m : ℕ} (D₀ E h : ℕ) (c : Fin m → K[X]) (e : Fin m → Fin s → ℤ)
    (he : ∀ i j, |e i j| ≤ D₀) (hdegImpl : ∀ i, (c i).natDegree ≤ E)
    (hh : ∀ i l, formHeightInProof ((c i).coeff l) ≤ h) {x : ℝ}
    (hx : (factorialInProof_115 (Module.finrank ℚ K) s m D₀ E h : ℝ) < x) :
    (matrixLeadingCoeff D₀ c e).eval₂ σ (x : ℂ) ≠ 0 := by
  have hn : (matrixLeadingCoeff D₀ c e).natDegree ≤ leadingCoeffDegreeBound s D₀ E :=
    natDegreeLePow_2 D₀ E c e hdegImpl
  have hvalImpl : ∀ j ≤ leadingCoeffDegreeBound s D₀ E, formHeightInProof ((matrixLeadingCoeff D₀ c e).eval (j : K)) ≤
      (factorialInProof_32 ((2 * penaltyExponent s D₀) ^ s) (matrixEntryDegBound s D₀)
        (matrixCoeffHeightBound s m D₀ (evalHeightBound E h (leadingCoeffDegreeBound s D₀ E))) : ℕ) := fun j hj =>
    evalLeFactorial D₀ _ c e he (j : K) fun i =>
      evalBoundInProof_14 (hdegImpl i) (hh i) hj
  have hcoeff : ∀ t, formHeightInProof ((matrixLeadingCoeff D₀ c e).coeff t) ≤
      (factorialInProof_140 s m D₀ E h : ℕ) := fun t => coeffBound_17 hn hvalImpl t
  refine evalNeZero_40 σ (valueNeZero_302 D₀ c e) hcoeff (lt_of_le_of_lt ?_ hx)
  unfold factorialInProof_115
  push_cast
  gcongr

end Arithmetic.Roth.Positivity
