module

public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxFamilies.RampProfiles.ExistsCoefficientNetWithTransfer
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
import P.GaloisReductionEstimates.UniformModularVariables.ConeAbel
import P.ResidueConePoints.ProfileSpans.MeasurableGe2
import P.BoxTileEstimates.SaturatedSystems.SysCone
import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.LogMeasureWeights.WeightFamilyBounds.SubmoduleZMod
import P.GaloisPrimeEstimates.DepthProfiles.IoiLeMvPolynomial

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoreApproximation.IndicatorApplySumEqSingleOfMemTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.CoreApproximation

private theorem isSaturatedIdentity_4 {r m k n i₀ kl argumentInProof_413 : ℕ} {g : TendstoFinsetSumCondition} {f : ℕ → ℕ} (hfnImpl : ∀ μ, rangeInProof_7 g f μ ≤ n)
    (hAddBound_17 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + argumentInProof_413) (i : Fin (m + 1)) (j : ℕ) (μ : ℝ)
    (hij : (i : ℕ) + j < rangeInProof_7 g f μ) :
    bkImpl r m k n g i₀ kl argumentInProof_413 i j μ = ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f) i j μ := by
  classical
  have hpos : rangeInProof_7 g f μ ≠ 0 := by omega
  obtain ⟨t, _, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
  have hμt : μ ∈ g.tendstoGtElimDistinct t := by
    by_contra hc
    exact hNeInProof (if_neg hc)
  have hft : f t ≠ 0 := by
    intro hc
    exact hNeInProof (by simp [hc])
  obtain ⟨ht1Impl, ht2Impl⟩ := hAddBound_17 t hft
  have hjn : j < n := lt_of_le_of_lt (Nat.le_add_left _ _) (lt_of_lt_of_le hij (hfnImpl μ))
  have hnt : CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl argumentInProof_413 ((0 : Fin 1), i) j μ = ((m - (i : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) := by
    unfold CoefficientNets.icoIndicator_3
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_Ico.2 ⟨by omega, ht2Impl⟩)]
    · simp [if_pos ht1Impl, Set.indicator_of_mem hμt]
    · intro t' _ ht'
      have hno : μ ∉ g.tendstoGtElimDistinct t' := fun hc => Set.disjoint_left.1 (TendstoFinsetSumCondition.disjointInProof_2 g ht') hc hμt
      simp [hno]
  simp only [bkImpl, ProfileConeEstimates.polynomialInProof_3, if_pos hjn, if_pos hij, hnt]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  · have h5 : (5 * (m : ℝ≥0)) ≠ 0 := by positivity
    have hc : (5 * (m : ℝ≥0)) * (((m - (i : ℕ) - j : ℕ) : ℝ≥0) / (5 * m)) = ((m - (i : ℕ) - j : ℕ) : ℝ≥0) := by
      field_simp
    rw [hc, Nat.cast_add]

private theorem isSaturatedBound_3 {r m k n i₀ kl argumentInProof_413 : ℕ} {g : TendstoFinsetSumCondition} {f : ℕ → ℕ} (hfnImpl : ∀ μ, rangeInProof_7 g f μ ≤ n)
    (hAddBound_17 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + argumentInProof_413) (i : Fin (m + 1)) (j : ℕ) (μ : ℝ) :
    ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f) i j μ ≤ bkImpl r m k n g i₀ kl argumentInProof_413 i j μ := by
  by_cases hij : (i : ℕ) + j < rangeInProof_7 g f μ
  · exact (isSaturatedIdentity_4 hfnImpl hAddBound_17 i j μ hij).ge
  · simp only [ProfileConeEstimates.polynomialInProof_3, if_neg hij]
    positivity

private theorem coneIdentity_68 {p : ℕ} [Fact p.Prime] {r m k n i₀ kl argumentInProof_413 : ℕ} {g : TendstoFinsetSumCondition} {f : ℕ → ℕ}
    (hfnImpl : ∀ μ, rangeInProof_7 g f μ ≤ n) (hAddBound_17 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + argumentInProof_413) (i : Fin (m + 1)) :
    ZeroFreeHalfPlane.Cone.cardEqT p n (bkImpl r m k n g i₀ kl argumentInProof_413 i) (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f) i) =
      ZeroFreeHalfPlane.Cone.cardEqT p n (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f) i) (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f) i) := by
  unfold ZeroFreeHalfPlane.Cone.cardEqT
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ArithmeticProofFramework.PrimePowerModules.weightInner]
  congr 1
  funext μ
  by_cases hij : (i : ℕ) + j < rangeInProof_7 g f μ
  · rw [show ZeroFreeHalfPlane.aevalEqRange p (bkImpl r m k n g i₀ kl argumentInProof_413 i j) μ = ZeroFreeHalfPlane.aevalEqRange p (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f) i j) μ by
      unfold ZeroFreeHalfPlane.aevalEqRange Set.indicator
      rw [isSaturatedIdentity_4 hfnImpl hAddBound_17 i j μ hij]]
  · have h0 : ZeroFreeHalfPlane.aevalEqRange p (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f) i j) μ = 0 := by
      simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_apply, ProfileConeEstimates.polynomialInProof_3, hij]
    simp [h0]

theorem coneIsSaturated {w : ZeroFreeHalfPlane.PairMemDomUpperData} {n : ℕ} {ϖ : ℝ≥0} {g : TendstoFinsetSumCondition} {f : ℕ → ℕ} {r m k i₀ kl argumentInProof_413 : ℕ}
    (hmkImpl : m + k = r) (hrn : r ≤ n) {P : Nat.Primes} [Fact (P : ℕ).Prime] (h7 : 7 ≤ (P : ℕ)) (hn : 1 ≤ n)
    (hϖ : 0 < ϖ) (hB : ProfileConeEstimates.OfSupportFiniteCoeCondition P n ϖ (rangeInProof_7 g f)) (hAddBound_17 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + argumentInProof_413)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : DistSubmoduleCondition δ (ProfileConeEstimates.existsDetNatAbs (w.sys P h7) n ϖ m k (rangeInProof_7 g f))
      (ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h7) n (bkImpl r m k n g i₀ kl argumentInProof_413))) :
    DistSubmoduleCondition (√(4 * δ * √(coneInProof_3 P n (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f)) (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f)))))
      (ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h7) n (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f))) (ProfileConeEstimates.existsDetNatAbs (w.sys P h7) n ϖ m k (rangeInProof_7 g f)) := by
  classical
  have hW : ZeroFreeHalfPlane.IooCondition := w.window_spec
  have hmn : m ≤ n := by omega
  have hfnImpl : ∀ μ, rangeInProof_7 g f μ ≤ n := hB.le
  have ha : ∀ i, ZeroFreeHalfPlane.MeasurableCondition n (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f) i) := ProfileConeEstimates.polynomialInProof_13 hB
  have hb : ∀ i, ZeroFreeHalfPlane.MeasurableCondition n (bkImpl r m k n g i₀ kl argumentInProof_413 i) := fun i => by
    have hsplit : bkImpl r m k n g i₀ kl argumentInProof_413 i = ((5 * r - k : ℕ) : ℝ≥0) • ZeroFreeHalfPlane.Cone.coneInProof_2 n 1 +
        (5 * m : ℝ≥0) • CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl argumentInProof_413 ((0 : Fin 1), i) := by
      funext j μ
      simp only [bkImpl, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ZeroFreeHalfPlane.Cone.coneInProof_2]
      split_ifs <;> simp
    rw [hsplit]
    exact ZeroFreeHalfPlane.Cone.MvPolynomialPolynomialConstBallData.measurableConditionGtAdd (SysMeasurableSumTheory.measurableCondition_2 (SysMeasurableSumTheory.measurableConditionGt n) _)
      (SysMeasurableSumTheory.measurableCondition_2 (SysMeasurableSumTheory.unfoldMeasurableSum g hmn i₀ kl argumentInProof_413 _) _)
  have he : ∀ E : MixedSampleSpace → Fin (m + 1) → ZMod ((P : ℕ) ^ n), IsUniformLocal E →
      conePairing (ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h7) n (bkImpl r m k n g i₀ kl argumentInProof_413) E)
               (ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h7) n (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f)) E) -
        conePairing (ProfileConeEstimates.existsDetNatAbs (w.sys P h7) n ϖ m k (rangeInProof_7 g f) E)
          (ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h7) n (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f)) E) ≤ 0 := by
    intro E hE
    rw [ZeroFreeHalfPlane.Cone.matrixEqSum (w.sys P h7) hb ha hE]
    have h1 := ProfileConeEstimates.coneLeMatrix_6 (w.sys P h7) hW h7 hn hϖ hB hmkImpl hE
    have h2 : coneAevalIdentity (w.sys P h7) n (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f)) E 0 =
        ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h7) n (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f)) E := by
      unfold coneAevalIdentity
      congr 1
      funext ω
      simp [aevalIdentity_6, matrixEqOne_7]
    rw [h2] at h1
    have h3 : ∑ α, ZeroFreeHalfPlane.Cone.cardEqT P n (bkImpl r m k n g i₀ kl argumentInProof_413 α) (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f) α) =
        coneInProof_3 P n (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f)) (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f)) := by
      unfold coneInProof_3
      exact Finset.sum_congr rfl fun α _ => coneIdentity_68 hfnImpl hAddBound_17 α
    rw [h3]
    linarith
  have key := ProfileConeEstimates.coneInProof_32 (w.sys P h7) hW ha hb (fun i j μ _ => isSaturatedBound_3 hfnImpl hAddBound_17 i j μ)
    (ProfileConeEstimates.eqvInProof_27 (w.sys P h7) hW h7 hn hϖ hB) hδ h he
  have hfin : (2 : ℝ) * 0 + 4 * δ * √(∑ α, ZeroFreeHalfPlane.Cone.cardEqT P n (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f) α)
      (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f) α)) = 4 * δ * √(coneInProof_3 P n (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f)) (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f))) := by
    simp only [coneInProof_3, mul_zero, zero_add]
  rwa [hfin] at key

end ArtinLSeries.CoreApproximation.IndicatorApplySumEqSingleOfMemTheory
