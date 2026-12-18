module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.BoxMap
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ProductFamilyEstimates.PermCondition

open ZeroFreeHalfPlane ArtinLSeries.FilterExpCondition

open Classical

def rangeFilter_13 (η β : ℝ) (r h₀ : ℕ) (x : Fin (stepCount β r + 1) × Fin (2 ^ h₀)) (k : ℤ) : ℕ :=
  ((Finset.range r).filter fun ν =>
    ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * idealInProof_3 1 η β r (x.1 : ℕ) ν k).card

def StepCountCarrier_2 (β : ℝ) (r h₀ : ℕ) : Type :=
  {x : Fin (stepCount β r + 1) × Fin (2 ^ h₀) //
    ((x.1 : ℕ) : ℝ) ≤ β * stepCount β r / 20 ∧ ((x.2 : ℕ) : ℝ) + 1 ≤ β * 2 ^ h₀ / 70}

instance (β : ℝ) (r h₀ : ℕ) : Fintype (StepCountCarrier_2 β r h₀) := by
  unfold StepCountCarrier_2; infer_instance

instance (β : ℝ) (r h₀ : ℕ) : DecidableEq (StepCountCarrier_2 β r h₀) := by
  unfold StepCountCarrier_2; infer_instance

abbrev StepLevelIndex (Φ : Type) (β : ℝ) (r h₀ : ℕ) : Type := Φ × StepCountCarrier_2 β r h₀

def rangeFilter_12 (η β : ℝ) (r h₀ : ℕ) {Φ : Type} (α : StepLevelIndex Φ β r h₀) : ℤ → ℕ :=
  rangeFilter_13 η β r h₀ α.2.1

def logbInProof_2 (K : ℝ) (n : ℕ) : ℕ := ⌈K * Real.logb 2 n⌉₊

def revIndex {Φ : Type} {β : ℝ} {r h₀ : ℕ} (φ : Φ) (i : Fin (r + 1)) (x : StepCountCarrier_2 β r h₀) :
    StepLevelIndex Φ β r h₀ × Fin (r + 1) :=
  ((φ, x), ⟨r - i, by omega⟩)

end ArtinLSeries.ProductFamilyEstimates.PermCondition
