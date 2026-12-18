module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxFamilies.RampProfiles.ExistsCoefficientNetWithTransfer
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.BoxTileEstimates.SaturatedSystems.ConeIsSaturated
public import P.BoxTileEstimates.SaturatedSystems.AddMonoidHomMk
public import P.ResidueConePoints.ProfileSpans.MeasurableGe2
public import P.ResidueBoxFamilies.FamilyOperations.Restrict

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.CoreApproximation.SysProdCongrTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.CoreApproximation

def toFunInvFun_27 (m : ℕ) (R : Type) : (Fin (m + 1) → R) ≃ (Unit × Fin (m + 1) → R) where
  toFun v x := v x.2
  invFun u i := u ((), i)
  left_inv _ := rfl
  right_inv _ := funext fun _ => rfl

theorem hUZMod {w : ZeroFreeHalfPlane.PairMemDomUpperData} {P : Nat.Primes} [Fact (P : ℕ).Prime] {n m : ℕ} {δ : ℝ}
    {X Y : (MixedSampleSpace → Fin (m + 1) → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F}
    (h : DistSubmoduleCondition δ (fun E : MixedSampleSpace → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) => X fun o i => E o ((), i))
      (fun E => Y fun o i => E o ((), i))) : DistSubmoduleCondition δ X Y := by
  intro E E' hU
  have hU' := FamilyOperations.comapGt
    (FamilyOperations.uniqueApplySymmApply ((toFunInvFun_27 m (ZMod ((P : ℕ) ^ n))).prodCongr (toFunInvFun_27 m (ZMod ((P : ℕ) ^ n))))) _ hU
  have key := h (fun o => toFunInvFun_27 m (ZMod ((P : ℕ) ^ n)) (E o)) (fun o => toFunInvFun_27 m (ZMod ((P : ℕ) ^ n)) (E' o)) hU'
  exact key

end ArtinLSeries.CoreApproximation.SysProdCongrTheory

namespace ArtinLSeries.CoreApproximation.RestrictLeSelfMeasurableConstTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.CoreApproximation

theorem isSaturatedPolynomial_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {n : ℕ} {ϖ : ℝ≥0} {g : TendstoFinsetSumCondition} {f : ℕ → ℕ} {r m k i₀ kl argumentInProof_413 : ℕ}
    (hmkImpl : m + k = r) (hrn : r ≤ n) {P : Nat.Primes} [Fact (P : ℕ).Prime] (h7 : 7 ≤ (P : ℕ)) (asIdealInProof_4 : r < (P : ℕ)) (hn : 1 ≤ n)
    (hϖ : 0 < ϖ) (hB : ProfileConeEstimates.OfSupportFiniteCoeCondition P n ϖ (rangeInProof_7 g f)) (hAddBound_17 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + argumentInProof_413)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : DistSubmoduleCondition δ (coreInProof n ϖ m k g f P) (coreInProof_21 (w := w) r m k n g i₀ kl argumentInProof_413 P)) :
    DistSubmoduleCondition (√(4 * δ * √(coneInProof_3 P n (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f)) (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f)))))
      (coreInProof_17 (w := w) n (ProfileConeEstimates.centerInvariantNeNoneIffExists r k (ProfileConeEstimates.polynomialInProof_3 r m k (rangeInProof_7 g f))) P)
      (fun E => coreInProof n ϖ m k g f P (submoduleZMod_63 k m E)) := by
  have h' : DistSubmoduleCondition δ (fun E : MixedSampleSpace → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) =>
      ProfileConeEstimates.existsDetNatAbs (w.sys P h7) n ϖ m k (rangeInProof_7 g f) fun o i => E o ((), i))
      (fun E => ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h7) n (bkImpl r m k n g i₀ kl argumentInProof_413) fun o i => E o ((), i)) := by
    intro E E' hU
    have key := h E E' hU
    simp only [coreInProof, coreInProof_21, dif_pos h7] at key
    exact key
  have hD := IndicatorApplySumEqSingleOfMemTheory.coneIsSaturated (w := w) hmkImpl hrn h7 hn hϖ hB hAddBound_17 hδ (SysProdCongrTheory.hUZMod h')
  have hC := CoeProdMapChooseMulFactorialMulTheory.coreInProof_79 (w := w) hmkImpl h7 asIdealInProof_4 (ProfileConeEstimates.polynomialInProof_13 hB) hD
  simp only [coreInProof, dif_pos h7]
  exact hC

end ArtinLSeries.CoreApproximation.RestrictLeSelfMeasurableConstTheory
