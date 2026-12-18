module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.UltrafilterRec
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.IndicatorMulPi

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open ProdUnivSuccAboveSumUnivSuccAboveTheory
set_option linter.unusedSectionVars false

variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (c : PlanarTensorFamily A) (n : ℕ)
  {δ h R : ℝ}

theorem idealMembershipBound_2 (hδ : 0 ≤ δ) (hh : 0 ≤ h) : (recInl_3 c n δ h).labelRadius ≤ δ + h + c.labelRadius := by
  have : 0 ≤ c.labelRadius := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun v => ?_) (by linarith)
  rcases v with (_ | _) | ⟨p, v⟩
  iterate 2 (simp [recInl_3, normEqS hh]; linarith)
  · have : ‖c.d v‖ ≤ c.labelRadius := le_ciSup (f := fun v => ‖c.d v‖) (Finite.bddAbove_range _) v
    have := norm_sub_le (c.d v) !₂[0, δ]
    simp [recInl_3, normEqS hδ] at *; linarith

theorem recInlNeZero (hc : ∃ ω, c.T ω ≠ 0) {u : PlanarTensorFamily A} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (normalizedDiagPairing s (recInl_3 c n δ h) u).T ≠ 0 :=
  symNeZero n 0 0 hc hu

private theorem logBound_378 (hR : c.labelRadius ≤ R) :
    Real.pi * R * Real.log (n + 1) ≤ 7 * R * Real.log (n + 1) := by
  have := (Real.iSup_nonneg fun _ => norm_nonneg _).trans hR
  have := Real.log_nonneg (x := n + 1) (by simp)
  gcongr
  linarith [Real.pi_le_four]

theorem mvPolynomialLeLog (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (recInl_3 c n δ h).flatValue F ≤ h * Real.log (n + 1) + h * Real.log (Fintype.card A) +
      n * ((normalizedDiagPairing (δ + h) (PlanarTensorFamily.subInProof_9 A) c).flatValue F + (δ + h) * Real.log (Fintype.card A)) := by
  have hu : ∃ ω, ((PlanarTensorFamily.subInProof_9 A).shift !₂[0, δ]).T ω ≠ 0 := valueNeZero_43
  have h1 := WeightedLabelledTensor.shiftEqZMod F (submoduleMatrixSubmodule 0 (recInl_3 c n δ h) _) (symNeZero n 0 0 hc valueNeZero_43) !₂[0, δ]
  have h2 := symBound F n (δ + h) !₂[0, δ + h] hc hu !₂[0, δ]
  have h3 := symLeZMod F n (δ + h) hc hu
  rw [recInlEqSym] at h1
  rw [dist_eq_norm, show (!₂[0, δ + h] : EuclideanPlane) - !₂[0, δ] = !₂[0, h] by
    ext i; fin_cases i <;> simp, normEqS hh] at h2
  rw [show submoduleMatrixSubmodule (δ + h) (PlanarTensorFamily.subInProof_9 A) ((PlanarTensorFamily.subInProof_9 A).shift !₂[0, δ]) =
      (submoduleMatrixSubmodule h (PlanarTensorFamily.subInProof_9 A) (PlanarTensorFamily.subInProof_9 A)).shift !₂[0, δ] from eqUpdateIffEq (submoduleMatrixSubmodule h _ _) (by
        funext v; rcases v with v | v <;> ext i <;> fin_cases i <;>
          simp [submoduleMatrixSubmodule, kernelPairing, PlanarTensorFamily.subInProof_9, PlanarTensorFamily.shift, Sum.elim, add_comm]) rfl rfl,
    WeightedLabelledTensor.shiftEqZMod F _ (valueNeZero_56 h valueNeZero_43), zModEqLog F hh, ← zModIdentity_69] at h3
  unfold PlanarTensorFamily.flatValue
  linarith [zModIdentity_69 F 0 (recInl_3 c n δ h) (PlanarTensorFamily.subInProof_9 A)]

open Classical in
theorem adjoinIdentityLeZMod (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.labelRadius ≤ R) :
    (adjoinIdentity (δ + h) (fun _ : Unit => PlanarTensorFamily.pi fun _ : Fin (n + 1) => PlanarTensorFamily.subInProof_9 A)
        (fun i : Fin (n + 1) => PlanarTensorFamily.pi fun p => if p = i then PlanarTensorFamily.subInProof_9 A else c)
        fun _ _ => 1).flatValue F +
      (δ + h) * (n + 1) * Real.log (Fintype.card A) ≤
    (normalizedDiagPairing δ (recInl_3 c n δ h) (PlanarTensorFamily.subInProof_9 A)).flatValue F + δ * Real.log (Fintype.card A) +
      (δ + 7 * R) * Real.log (n + 1) := by
  have h2 := symBound F n (δ + h) !₂[0, δ] hc valueNeZero_43 0
  rw [dist_zero_right, normEqS hδ] at h2
  rw [zModIdentity_69, recInlEqSym_2]
  linarith [rowLeSym F n (δ + h) hc hR, logBound_378 c n hR]

theorem evalIffLeZMod (hδ : 0 < δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.labelRadius ≤ R) :
    (normalizedDiagPairing δ (recInl_3 c n δ h) (c.rescale (h / (δ + h)))).flatValue F + δ * Real.log (Fintype.card A) ≤
      h / (δ + h) *
          ((n + 1) * ((normalizedDiagPairing (δ + h) (PlanarTensorFamily.subInProof_9 A) c).flatValue F + (δ + h) * Real.log (Fintype.card A)) +
            7 * R * Real.log (n + 1)) +
      δ / (δ + h) *
          (n * ((normalizedDiagPairing (δ + h) (PlanarTensorFamily.subInProof_9 A) c).flatValue F + (δ + h) * Real.log (Fintype.card A)) +
            ((normalizedDiagPairing (δ + h) (PlanarTensorFamily.subInProof_9 A) (c.rescale 0)).flatValue F +
              (δ + h) * Real.log (Fintype.card A))) := by
  have hl : δ + h ≠ 0 := by linarith
  have hs : 0 ≤ h / (δ + h) := by positivity
  have ht : 0 ≤ δ / (δ + h) := by positivity
  have h2 := symBound_2 F n (δ + h) hc hs ht (by field_simp <;> ring)
  rw [show δ / (δ + h) * (δ + h) = δ by field_simp] at h2
  simp only [zModIdentity_69, recInlEqSym_2]
  linarith [mul_le_mul_of_nonneg_left (logBound_378 c n hR) hs,
    mul_le_mul_of_nonneg_left (symLeZMod_2 F n (δ + h) hc hR) hs,
    mul_le_mul_of_nonneg_left (symLeZMod F n (δ + h) hc (u := c.rescale 0) hc) ht]

end ArithmeticProofFramework.FlatRealization
