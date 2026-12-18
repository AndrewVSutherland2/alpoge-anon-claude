module

public import P.ResidueBoxFamilies.ProductApproximation.ArtinLSeriesCutOutInWeight

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ProductFamilyEstimates.PostCarrier

open ZeroFreeHalfPlane ArtinLSeries.FilterExpCondition ArtinLSeries.ProductFamilyEstimates.PermCondition

def minInProof_7 (β₀ : ℝ) : ℝ := min (β₀ / 3) (1 / 500)

def topEqMatrix_2 (β : ℝ) (r h₀ : ℕ) : ℕ := (stepCount β r + 1) * 2 ^ h₀

def finProdFinEquivInProof_3 (β : ℝ) (r h₀ : ℕ) : Fin (topEqMatrix_2 β r h₀) ≃ Fin (stepCount β r + 1) × Fin (2 ^ h₀) :=
  finProdFinEquiv.symm

def rangeFilter_10 (η β : ℝ) (r h₀ : ℕ) (t : Fin (topEqMatrix_2 β r h₀)) : ℤ → ℕ :=
  rangeFilter_13 η β r h₀ (finProdFinEquivInProof_3 β r h₀ t)

def logInProof_87 (η β : ℝ) : ℤ := ⌈Real.log (7 / 5 * (1 - β)) / η⌉

end ArtinLSeries.ProductFamilyEstimates.PostCarrier
