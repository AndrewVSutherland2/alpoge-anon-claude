module
public import P.ResidueBoxProfiles.RampProfileBounds.NormalizedWeight
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ProductFamilyEstimates.HPosMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.ProductFamilyEstimates ArtinLSeries.GaloisConjugateShifts

theorem toNNRealIdentity_18 {h η β : ℝ} {r : ℕ} {Φ : Type} (hr : 1 ≤ r) (finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof)
    (α : Φ × Fin (r + 1)) :
    (Real.toNNReal (centerScale h * interpDenominator β r) * (interpDenominator β r : ℝ≥0)⁻¹) •
        ShiftedCoefficientFamilies.mulVecInProof (2 * r : ℝ≥0) (SqrtMulEnvTheory.subalgebraEqTop h η β r finiteIndexInProof_18) α =
      Real.toNNReal (centerScale h) • affineProfile (stepCount β r) ((finiteIndexInProof_18 α).of_applyInProof h η) (MatrixInProof.of_applyInProof (fun j k => (r : ℝ≥0) * finiteIndexInProof_18 α j k) h η) := by
  have hρ : (interpDenominator β r : ℝ≥0) ≠ 0 := by
    have : 1 ≤ interpDenominator β r := by unfold interpDenominator; omega
    exact_mod_cast (show interpDenominator β r ≠ 0 by omega)
  have hc : Real.toNNReal (centerScale h * interpDenominator β r) * (interpDenominator β r : ℝ≥0)⁻¹ = Real.toNNReal (centerScale h) := by
    rw [mul_comm (centerScale h), Real.toNNReal_mul (by positivity), Real.toNNReal_natCast, mul_comm, ← mul_assoc,
      inv_mul_cancel₀ hρ, one_mul]
  rw [hc]
  congr 1
  funext l j μ
  have hr0 : (0 : ℝ≥0) < r := by exact_mod_cast hr
  have hpos : (((stepCount β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  have hle : (l : ℕ) ≤ stepCount β r := Nat.lt_succ_iff.mp l.isLt
  simp only [ShiftedCoefficientFamilies.mulVecInProof, SqrtMulEnvTheory.subalgebraEqTop, SqrtMulEnvTheory.normalizedWeight, MatrixInProof.of_applyInProof, GaloisConjugateShifts.affineProfile, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [show ((stepCount β r - (l : ℕ) + r : ℕ) : ℝ≥0) = ((stepCount β r - (l : ℕ) : ℕ) : ℝ≥0) + r by push_cast; ring]
    field_simp
  · simp

end ArtinLSeries.ProductFamilyEstimates.HPosMeasureTheoryTheory
