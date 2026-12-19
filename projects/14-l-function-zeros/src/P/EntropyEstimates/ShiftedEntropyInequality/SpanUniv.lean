module
public import P.EntropyEstimates.ScaleWindowEstimates.IdealInclusion
public import P.ResidueConePoints.ProfileLinks.ConeRevLeRange
public import P.GaloisReductionEstimates.RationalBoxSums.MatrixBound3
public import P.EntropyEstimates.ShiftedEntropyInequality.Fract
public import P.EntropyEstimates.ShiftedEntropyInequality.IndicatorIdentity2
public import P.EntropyEstimates.ShiftedEntropyInequality.SubMembershipLeMatrix
public import P.GaloisReductionEstimates.RationalBoxSums.ConeSumProfileMonotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}

def spanUniv_27 {κ : ℕ} (argumentInProof_508 : ℝ≥0) (𝒥 : Set ℝ) (Z : MixedSampleSpace → Fin κ → Fin (r + 1) → ZMod (p ^ n)) : W.M.F :=
  fibZMod p (onePointZMod_16 p) (fun x => boxSum Finset.univ fun k : Fin κ =>
    coneRev S n ((argumentInProof_508 * (coeffGt (idealInclusion_2 p x)).toNNReal) • coneInProof_6 r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
      (fun ω => Z ω k) (mulEqZero (idealInclusion_2 p x))) (SpecAlgebraicClosureCarrier.idealInclusion p (some 0))

theorem subringLeMatrix (hW : ZeroFreeHalfPlane.IooCondition) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : MixedSampleSpace → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (hPStrictBound : 20 / ε < p) {argumentInProof_508 : ℝ≥0} (hlev : 1 ≤ argumentInProof_508)
    {𝒥 : Set ℝ} (measurableSetInProof_35 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * argumentInProof_508) (argumentInProof_508 : ℝ) ⊆ 𝒥) (hIooIdentity : 𝒥 ⊆ windowRange p)
    {sg : FinSignTypeAttributeData r} (hsg : MeasurableConditionCondition n sg) (h01Impl : ∀ i j μ, sg i j μ = 0 ∨ sg i j μ = 1)
    (hhi : ∀ (i : Fin (r + 1)) (j : ℕ) (μ : ℝ), μ ∈ Set.Ioc ((argumentInProof_508 : ℝ) / 2) argumentInProof_508 → (i : ℕ) + j < r →
      1 ≤ sg i j μ)
    (hlo : ∀ (i : Fin (r + 1)) (j : ℕ) (μ : ℝ), μ ∈ Set.Ioc (ε * argumentInProof_508) ((argumentInProof_508 : ℝ) / 2) → j < r →
      1 ≤ sg i j μ)
    {x' : W.M.F} (hfix : IsFixedByStabilizer Z x')
    (hx' : ∀ t : FinSignTypeAttributeData r, MeasurableConditionCondition n t → (∀ i j μ, t i j μ ≤ 1) → ∀ u : SpecAlgebraicClosureCarrier,
      conePairing (spanUniv_27 S argumentInProof_508 𝒥 Z) (boxSum Finset.univ fun k : Fin κ => coneRev S n t (fun ω => Z ω k) u) -
               argumentInProof_508 * r * κ * coneInProof_9 p n t ≤
        conePairing x' (boxSum Finset.univ fun k : Fin κ => coneRev S n t (fun ω => Z ω k) u)) :
    κ * (subringInProof_13 r : ℝ) * argumentInProof_508 * (gam - ε) ≤
      conePairing x' (boxSum Finset.univ fun k : Fin κ => coneRev S n sg (fun ω => Z ω k) (some 0)) := by
  classical
  have hFderivIdentity_18 : (1 : ℝ) ≤ argumentInProof_508 := by exact_mod_cast hlev
  have hHexists : (0 : ℝ) < argumentInProof_508 := by linarith
  obtain ⟨E, hmeas, hsum⟩ := SubfieldMassSubConeData.measurableSetEqIoc hε hHexists
  let one : Fin 3 → ℤ := fun _ => 1
  let T : (Fin 3 → ℤ) → FinSignTypeAttributeData r := fun e =>
    if e = one then SubfieldMassSubConeData.stairProfile r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e) else SubfieldMassSubConeData.flatProfile r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e)
  have hH : ∀ U : Set ℝ, MeasurableSet U → MeasurableConditionCondition n (SubfieldMassSubConeData.stairProfile r U) := fun U hU i =>
    SubfieldMassSubConeData.measurableConditionCone (by omega) hU
  have hL : ∀ U : Set ℝ, MeasurableSet U → MeasurableConditionCondition n (SubfieldMassSubConeData.flatProfile r U) := fun U hU _ =>
    SubfieldMassSubConeData.measurableConditionCone hrn hU
  have hByIdentity_758 : ∀ e, MeasurableConditionCondition n (T e) := by
    intro e
    by_cases he : e = one
    · have hT : T e = SubfieldMassSubConeData.stairProfile r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e) := if_pos he
      rw [hT]; exact hH _ (hmeas e)
    · have hT : T e = SubfieldMassSubConeData.flatProfile r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e) := if_neg he
      rw [hT]; exact hL _ (hmeas e)
  have hAddBound_23 : ∀ e, (κ : ℝ) * (subringInProof_13 r : ℝ) * argumentInProof_508 * (∫ μ in SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e, matrixInProof_16 (μ / argumentInProof_508) / μ) ≤
      conePairing x' (SubfieldMassSubConeData.spanUniv_28 S n (T e) Z (some 0)) := by
    intro e
    have hle1 : ∀ i j μ, SubfieldMassSubConeData.stairProfile r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e) i j μ ≤ 1 := fun i j μ =>
      SubfieldMassSubConeData.oneBound_49 _ _ j μ
    by_cases he : e = one
    · have hT : T e = SubfieldMassSubConeData.stairProfile r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e) := if_pos he
      rw [hT]
      have hsub1Impl : SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e ⊆ Set.Ioc ((argumentInProof_508 : ℝ) / 2) argumentInProof_508 := by
        rw [he]; exact SubfieldMassSubConeData.indicatorIdentitySubsetIoc_2 hHexists
      have h1 : (argumentInProof_508 : ℝ) * r * κ * coneInProof_9 p n (SubfieldMassSubConeData.stairProfile r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e)) +
          κ * (subringInProof_13 r : ℝ) * argumentInProof_508 * (∫ μ in SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e, matrixInProof_16 (μ / argumentInProof_508) / μ) ≤
          conePairing (spanUniv_27 S argumentInProof_508 𝒥 Z) (SubfieldMassSubConeData.spanUniv_28 S n (SubfieldMassSubConeData.stairProfile r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e)) Z (some 0)) :=
        SubfieldMassSubConeData.subMembershipLeMatrix_2 S hW hp hrp hn hrn hZImpl hε hε' hPStrictBound hlev measurableSetInProof_35 hsub hIooIdentity (hmeas e) hsub1Impl
          (fun μ hμ => hμ.2.2)
      have h2 : conePairing (spanUniv_27 S argumentInProof_508 𝒥 Z) (SubfieldMassSubConeData.spanUniv_28 S n (SubfieldMassSubConeData.stairProfile r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e)) Z (some 0)) -
          (argumentInProof_508 : ℝ) * r * κ * coneInProof_9 p n (SubfieldMassSubConeData.stairProfile r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e)) ≤
          conePairing x' (SubfieldMassSubConeData.spanUniv_28 S n (SubfieldMassSubConeData.stairProfile r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e)) Z (some 0)) :=
        hx' _ (hH _ (hmeas e)) hle1 (some 0)
      linarith
    · have hT : T e = SubfieldMassSubConeData.flatProfile r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e) := if_neg he
      rw [hT]
      have hBall_3 : SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e ⊆ Set.Ioc (ε * argumentInProof_508) (2 / 5 * argumentInProof_508) := SubfieldMassSubConeData.indicatorIdentitySubsetIoc hHexists he
      obtain ⟨t, ht⟩ := SubfieldMassSubConeData.subMembershipLeMatrix S hW hp hrp hn hrn hZImpl hε hε' hPStrictBound hlev measurableSetInProof_35 hsub hIooIdentity
        (hmeas e) hBall_3 (fun μ hμ => hμ.2.1) (fun μ hμ => hμ.2.2)
      have h1 : (argumentInProof_508 : ℝ) * r * κ * coneInProof_9 p n (SubfieldMassSubConeData.stairProfile r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e)) +
          κ * (subringInProof_13 r : ℝ) * argumentInProof_508 * (∫ μ in SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e, matrixInProof_16 (μ / argumentInProof_508) / μ) ≤
          conePairing (spanUniv_27 S argumentInProof_508 𝒥 Z) (SubfieldMassSubConeData.spanUniv_28 S n (SubfieldMassSubConeData.stairProfile r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e)) Z t) := ht
      have h2 : conePairing (spanUniv_27 S argumentInProof_508 𝒥 Z) (SubfieldMassSubConeData.spanUniv_28 S n (SubfieldMassSubConeData.stairProfile r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e)) Z t) -
          (argumentInProof_508 : ℝ) * r * κ * coneInProof_9 p n (SubfieldMassSubConeData.stairProfile r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e)) ≤
          conePairing x' (SubfieldMassSubConeData.spanUniv_28 S n (SubfieldMassSubConeData.stairProfile r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e)) Z t) :=
        hx' _ (hH _ (hmeas e)) hle1 t
      have hle : ∀ i j μ, SubfieldMassSubConeData.stairProfile r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e) i j μ ≤ ZeroFreeHalfPlane.elimEqMatrix r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e) j μ := by
        intro i j μ
        by_cases h1 : j < r - (i : ℕ)
        · have h2 : j < r := lt_of_lt_of_le h1 (Nat.sub_le _ _)
          simp [SubfieldMassSubConeData.stairProfile, ZeroFreeHalfPlane.elimEqMatrix, ite_apply, h1, h2]
        · simp [SubfieldMassSubConeData.stairProfile, ZeroFreeHalfPlane.elimEqMatrix, ite_apply, h1]
      have h3 : conePairing x' (SubfieldMassSubConeData.spanUniv_28 S n (SubfieldMassSubConeData.stairProfile r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e)) Z t) ≤
          conePairing x' (SubfieldMassSubConeData.spanUniv_28 S n (SubfieldMassSubConeData.flatProfile r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e)) Z (some 0)) :=
        SubfieldMassSubConeData.matrixBound_127 S hZImpl (hH _ (hmeas e)) (SubfieldMassSubConeData.measurableConditionCone hrn (hmeas e)) hle t hZImpl.1 hfix
      linarith
  have hab : ∀ i j, ∀ μ ∈ windowRange p, (∑ e ∈ E, T e) i j μ ≤ sg i j μ := by
    intro i j μ _
    simp only [Finset.sum_apply]
    have hzeroImpl : ∀ e, e ≠ ev (μ / argumentInProof_508) → T e i j μ = 0 := by
      intro e he
      have hm : μ ∉ SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e := fun h => he h.2.1.symm
      dsimp only [T]
      split_ifs <;> simp [SubfieldMassSubConeData.stairProfile, SubfieldMassSubConeData.flatProfile, ZeroFreeHalfPlane.elimEqMatrix, ite_apply, Pi.zero_apply, Set.indicator_of_notMem hm]
    have carrierInProof_25 : T (ev (μ / argumentInProof_508)) i j μ ≤ sg i j μ := by
      by_cases hm : μ ∈ SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 (ev (μ / argumentInProof_508))
      · by_cases he : ev (μ / argumentInProof_508) = one
        · have hT : T (ev (μ / argumentInProof_508)) = SubfieldMassSubConeData.stairProfile r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 (ev (μ / argumentInProof_508))) := if_pos he
          rw [hT]
          have hs : SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 (ev (μ / argumentInProof_508)) ⊆ Set.Ioc ((argumentInProof_508 : ℝ) / 2) argumentInProof_508 := by
            rw [he]; exact SubfieldMassSubConeData.indicatorIdentitySubsetIoc_2 hHexists
          have hμ := hs hm
          simp only [SubfieldMassSubConeData.stairProfile, ZeroFreeHalfPlane.elimEqMatrix, ite_apply, Pi.zero_apply]
          split_ifs with hj
          · simp only [Set.indicator_of_mem hm, Pi.one_apply]
            exact hhi i j μ hμ (by omega)
          · exact zero_le
        · have hT : T (ev (μ / argumentInProof_508)) = SubfieldMassSubConeData.flatProfile r (SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 (ev (μ / argumentInProof_508))) := if_neg he
          rw [hT]
          have hs := SubfieldMassSubConeData.indicatorIdentitySubsetIoc (ε := ε) hHexists he hm
          have hμ : μ ∈ Set.Ioc (ε * argumentInProof_508) ((argumentInProof_508 : ℝ) / 2) := ⟨hs.1, by linarith [hs.2]⟩
          simp only [SubfieldMassSubConeData.flatProfile, ZeroFreeHalfPlane.elimEqMatrix, ite_apply, Pi.zero_apply]
          split_ifs with hj
          · simp only [Set.indicator_of_mem hm, Pi.one_apply]
            exact hlo i j μ hμ hj
          · exact zero_le
      · dsimp only [T]
        split_ifs <;> simp [SubfieldMassSubConeData.stairProfile, SubfieldMassSubConeData.flatProfile, ZeroFreeHalfPlane.elimEqMatrix, ite_apply, Pi.zero_apply, Set.indicator_of_notMem hm]
    calc ∑ e ∈ E, T e i j μ ≤ ∑ e ∈ insert (ev (μ / argumentInProof_508)) E, T e i j μ :=
          Finset.sum_le_sum_of_subset (Finset.subset_insert _ _)
      _ = T (ev (μ / argumentInProof_508)) i j μ :=
          Finset.sum_eq_single_of_mem _ (Finset.mem_insert_self _ _) (fun e _ he => hzeroImpl e he)
      _ ≤ sg i j μ := carrierInProof_25
  have hsup := SubfieldMassSubConeData.matrixBound_222 S hZImpl E (t := T) (fun e _ => hByIdentity_758 e) (some 0) x'
  have hmono := SubfieldMassSubConeData.matrixBound_160 S hZImpl (SubfieldMassSubConeData.sumMembership_51 E (fun e _ => hByIdentity_758 e)) hsg hab hZImpl.1 hfix
  have hI := gamLeIoc hε
  have hc : (0 : ℝ) ≤ κ * (subringInProof_13 r : ℝ) * argumentInProof_508 := by positivity
  have hExpBound_13 : ∑ e ∈ E, (κ : ℝ) * (subringInProof_13 r : ℝ) * argumentInProof_508 * (∫ μ in SubfieldMassSubConeData.indicatorIdentity ε argumentInProof_508 e, matrixInProof_16 (μ / argumentInProof_508) / μ) ≤
      ∑ e ∈ E, conePairing x' (SubfieldMassSubConeData.spanUniv_28 S n (T e) Z (some 0)) := Finset.sum_le_sum fun e _ => hAddBound_23 e
  rw [← Finset.mul_sum, hsum] at hExpBound_13
  show _ ≤ conePairing x' (SubfieldMassSubConeData.spanUniv_28 S n sg Z (some 0))
  calc (κ : ℝ) * (subringInProof_13 r : ℝ) * argumentInProof_508 * (gam - ε) ≤ κ * (subringInProof_13 r : ℝ) * argumentInProof_508 * ∫ x in Set.Ioc ε 1, matrixInProof_16 x / x :=
        mul_le_mul_of_nonneg_left hI hc
    _ ≤ _ := hExpBound_13
    _ ≤ _ := hsup
    _ ≤ _ := hmono

end ArtinLSeries.Filter
