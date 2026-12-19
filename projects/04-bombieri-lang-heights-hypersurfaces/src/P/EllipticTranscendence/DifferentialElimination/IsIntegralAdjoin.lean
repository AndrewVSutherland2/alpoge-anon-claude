import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop
import P.EllipticTranscendence.DifferentialElimination.AddValuationWithTop

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.X.AddValuationMaxSynthPendingDepthTheory

open Polynomial IntermediateField IsogenyEstimates.M.AddValuationWithTopTheory

open scoped IntermediateField.algebraAdjoinAdjoin in
open IsDedekindDomain in
theorem isIntegralAdjoin_33 {argumentInProof_168 K : Type} [Field argumentInProof_168] [CharZero argumentInProof_168] [Field K] [Algebra argumentInProof_168 K]
    {s : K} (hK : FiniteDimensional argumentInProof_168⟮s⟯ K) {y : K}
    (hy : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), IsogenyEstimates.G.AlgebraMapCondition_10 (κ := argumentInProof_168) s v π →
      0 ≤ v y) :
    IsIntegral (Algebra.adjoin argumentInProof_168 {s}) y := by
  classical
  let A := Algebra.adjoin argumentInProof_168 {s}
  have hsurj : Function.Surjective
      (aeval (⟨s, Algebra.self_mem_adjoin_singleton argumentInProof_168 s⟩ : A) : argumentInProof_168[X] →ₐ[argumentInProof_168] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin argumentInProof_168 {s} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  haveI : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap argumentInProof_168 K).injective
  haveI : IsDedekindDomain (integralClosure A K) := integralClosure.isDedekindDomain A argumentInProof_168⟮s⟯ K
  haveI : IsFractionRing (integralClosure A K) K :=
    integralClosure.isFractionRing_of_finite_extension argumentInProof_168⟮s⟯ K
  have hAle : ∀ (P : HeightOneSpectrum (integralClosure A K)) (a : A),
      P.valuation K (a : K) ≤ 1 := fun P a =>
    P.valuation_le_one (K := K) (⟨(a : K), isIntegral_algebraMap (R := A) (x := a)⟩ :
      integralClosure A K)
  have hmem : y ∈ (algebraMap (integralClosure A K) K).range := by
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one (R := integralClosure A K) K y fun P => ?_
    obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer K
    rw [← iffUnfoldWithTop]
    refine hy (addValuationWithTop_2 (P.valuation K)) π ⟨fun c hc => ?_, ?_, ?_⟩
    · have h1 := hAle P (algebraMap argumentInProof_168 A c)
      have h2 := hAle P (algebraMap argumentInProof_168 A c⁻¹)
      simp only [Subalgebra.coe_algebraMap] at h1 h2
      have hm : P.valuation K (algebraMap argumentInProof_168 K c) * P.valuation K (algebraMap argumentInProof_168 K c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
      have : P.valuation K (algebraMap argumentInProof_168 K c) = 1 :=
        le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)
      rw [withTopIdentity, withTopInProof_2, this]; simp
    · rw [iffUnfoldWithTop]
      exact hAle P ⟨s, Algebra.self_mem_adjoin_singleton argumentInProof_168 s⟩
    · rw [withTopIdentity, withTopInProof_2, hπ]; simp
  obtain ⟨r, hr⟩ := hmem
  exact hr ▸ r.2

end IsogenyEstimates.X.AddValuationMaxSynthPendingDepthTheory
