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

variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (c : PlanarTensorFamily A) (n : ℕ) {δ h R : ℝ}

theorem idealMembershipBound_2 (hδ : 0 ≤ δ) (hh : 0 ≤ h) : (recInl_3 c n δ h).labelRadius ≤ δ + h + c.labelRadius := by
  have h0 := c.valueNonneg_30
  refine Real.iSup_le ?_ (by positivity)
  rintro ((_ | _) | p)
  · exact norm_zero.trans_le (by positivity)
  · exact (normEqS hh).trans_le (by linarith)
  · refine (norm_sub_le (c.d p.2) !₂[0, δ]).trans ?_
    linarith [c.normBoundInProof_6 p.2, normEqS hδ]

theorem recInlNeZero (hc : ∃ ω, c.T ω ≠ 0) {u : PlanarTensorFamily A} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (normalizedDiagPairing s (recInl_3 c n δ h) u).T ≠ 0 := symNeZero n 0 0 hc hu

private theorem logBound_378 (hR : c.labelRadius ≤ R) : Real.pi * R * Real.log (n + 1) ≤ 7 * R * Real.log (n + 1) :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) (c.valueNonneg_30.trans hR))
    (Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg))

theorem mvPolynomialLeLog (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (recInl_3 c n δ h).flatValue F ≤ h * Real.log (n + 1) + h * Real.log (Fintype.card A) +
      n * ((normalizedDiagPairing (δ + h) (PlanarTensorFamily.subInProof_9 A) c).flatValue F + (δ + h) * Real.log (Fintype.card A)) := by
  have _ := hδ
  have hu : ∃ ω, ((PlanarTensorFamily.subInProof_9 A).shift !₂[0, δ]).T ω ≠ 0 := valueNeZero_43
  have hd : dist (!₂[0, δ + h] : EuclideanPlane) !₂[0, δ] = h := by
    rw [dist_eq_norm, ← addIdentity_172, add_sub_cancel_left, normEqS hh]
  have hShiftIdentity_2 : submoduleMatrixSubmodule (δ + h) (PlanarTensorFamily.subInProof_9 A) ((PlanarTensorFamily.subInProof_9 A).shift !₂[0, δ]) =
      (submoduleMatrixSubmodule h (PlanarTensorFamily.subInProof_9 A) (PlanarTensorFamily.subInProof_9 A)).shift !₂[0, δ] := by
    refine eqUpdateIffEq (submoduleMatrixSubmodule h (PlanarTensorFamily.subInProof_9 A) (PlanarTensorFamily.subInProof_9 A)) (funext ?_) rfl rfl
    rintro (v | v)
    · change (0 : EuclideanPlane) + !₂[0, δ + h] = 0 + !₂[0, h] + !₂[0, δ]
      rw [add_assoc, addIdentity_172, add_comm h]
    · rfl
  have h₀ := zModIdentity_69 F 0 (recInl_3 c n δ h) (PlanarTensorFamily.subInProof_9 A)
  have h₁ := symBound F n (δ + h) !₂[0, δ + h] hc hu !₂[0, δ]
  have h₂ := symLeZMod F n (δ + h) hc hu
  have hNeInProof : (submoduleMatrixSubmodule 0 (recInl_3 c n δ h) (PlanarTensorFamily.subInProof_9 A)).T ≠ 0 := symNeZero n 0 0 hc valueNeZero_43
  rw [← recInlEqSym, WeightedLabelledTensor.shiftEqZMod F _ hNeInProof, hd] at h₁
  rw [hShiftIdentity_2, WeightedLabelledTensor.shiftEqZMod F _ (valueNeZero_56 h valueNeZero_43), zModEqLog F hh] at h₂
  rw [zModIdentity_69, PlanarTensorFamily.flatValue]
  linarith

open Classical in
theorem adjoinIdentityLeZMod (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.labelRadius ≤ R) :
    (adjoinIdentity (δ + h) (fun _ : Unit => PlanarTensorFamily.pi fun _ : Fin (n + 1) => PlanarTensorFamily.subInProof_9 A)
        (fun i : Fin (n + 1) => PlanarTensorFamily.pi fun p => if p = i then PlanarTensorFamily.subInProof_9 A else c) fun _ _ => 1).flatValue F +
      (δ + h) * (n + 1) * Real.log (Fintype.card A) ≤
    (normalizedDiagPairing δ (recInl_3 c n δ h) (PlanarTensorFamily.subInProof_9 A)).flatValue F + δ * Real.log (Fintype.card A) +
      (δ + 7 * R) * Real.log (n + 1) := by
  have _ := hh
  have h₁ := rowLeSym F n (δ + h) hc hR
  have h₂ := symBound F n (δ + h) !₂[0, δ] hc valueNeZero_43 0
  rw [dist_zero_right, normEqS hδ] at h₂
  rw [zModIdentity_69, recInlEqSym_2]
  refine h₁.trans ?_
  linarith [logBound_378 c n hR]

theorem evalIffLeZMod (hδ : 0 < δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.labelRadius ≤ R) :
    (normalizedDiagPairing δ (recInl_3 c n δ h) (c.rescale (h / (δ + h)))).flatValue F + δ * Real.log (Fintype.card A) ≤
      h / (δ + h) * ((n + 1) * ((normalizedDiagPairing (δ + h) (PlanarTensorFamily.subInProof_9 A) c).flatValue F + (δ + h) * Real.log (Fintype.card A)) +
        7 * R * Real.log (n + 1)) +
      δ / (δ + h) * (n * ((normalizedDiagPairing (δ + h) (PlanarTensorFamily.subInProof_9 A) c).flatValue F + (δ + h) * Real.log (Fintype.card A)) +
        ((normalizedDiagPairing (δ + h) (PlanarTensorFamily.subInProof_9 A) (c.rescale 0)).flatValue F + (δ + h) * Real.log (Fintype.card A))) := by
  have hl : 0 < δ + h := add_pos_of_pos_of_nonneg hδ hh
  have hs : 0 ≤ h / (δ + h) := div_nonneg hh hl.le
  have ht : 0 ≤ δ / (δ + h) := div_nonneg hδ.le hl.le
  have h₁ := symBound_2 F n (δ + h) hc hs ht (by rw [← add_div, add_comm h, div_self hl.ne'])
  have hA := (symLeZMod_2 F n (δ + h) hc hR).trans (add_le_add_right (logBound_378 c n hR) _)
  have hB := (symLeZMod F n (δ + h) (u := c.rescale 0) hc hc).trans_eq (add_comm ..)
  rw [div_mul_cancel₀ _ hl.ne'] at h₁
  rw [zModIdentity_69, zModIdentity_69, zModIdentity_69, recInlEqSym_2]
  exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left hA hs) (mul_le_mul_of_nonneg_left hB ht))

end ArithmeticProofFramework.FlatRealization
