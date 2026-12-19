module

public import P.EntropyEstimates.ShiftedEntropyInequality.Fract
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ArtinLSeries.Filter.SubfieldMassSubConeData

def indicatorIdentity (ε argumentInProof_508 : ℝ) (e : Fin 3 → ℤ) : Set ℝ :=
  {μ | μ ∈ Set.Ioc (ε * argumentInProof_508) argumentInProof_508 ∧ ev (μ / argumentInProof_508) = e ∧ 0 < matrixInProof_16 (μ / argumentInProof_508)}

private theorem measurableGt_26 (v : Fin 3) : Measurable (fun x : ℝ => ((ev x v : ℤ) : ℝ)) := by
  have h : (fun x : ℝ => ((ev x v : ℤ) : ℝ)) =
      fun x => 1 + ∑ v' ∈ Finset.univ.erase v, ((⌊A v' / x⌋ : ℤ) : ℝ) := by
    funext x
    simp [ev]
  rw [h]
  exact measurable_const.add (Finset.measurable_sum _ fun v' _ =>
    measurable_from_top.comp ((measurable_const.div measurable_id).floor))

private theorem measurableMatrix_2 : Measurable matrixInProof_16 := by
  have h : matrixInProof_16 = fun x => max 0 (x - ∑ v, |coeffGt v - ((ev x v : ℤ) : ℝ) * x|) / 2 := by
    funext x
    rfl
  rw [h]
  exact (measurable_const.max (measurable_id.sub (Finset.measurable_sum _ fun v _ =>
    continuous_abs.measurable.comp
      (measurable_const.sub ((measurableGt_26 v).mul measurable_id))))).div_const 2

private theorem xPos {x : ℝ} (h : 0 < matrixInProof_16 x) : 0 < x := by
  by_contra hx
  rw [not_lt] at hx
  have hs : 0 ≤ ∑ v, |coeffGt v - ((ev x v : ℤ) : ℝ) * x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h0 : matrixInProof_16 x = 0 := by
    unfold matrixInProof_16
    rw [max_eq_left (by linarith)]
    simp
  linarith

private theorem measurableSetIndicatorIdentity (ε argumentInProof_508 : ℝ) (e : Fin 3 → ℤ) : MeasurableSet (indicatorIdentity ε argumentInProof_508 e) := by
  have logHeightLeFinrank : {μ : ℝ | ev (μ / argumentInProof_508) = e} =
      ⋂ v, (fun μ : ℝ => ((ev (μ / argumentInProof_508) v : ℤ) : ℝ)) ⁻¹' {((e v : ℤ) : ℝ)} := by
    ext μ
    simp [funext_iff]
  have hB : MeasurableSet {μ : ℝ | ev (μ / argumentInProof_508) = e} := by
    rw [logHeightLeFinrank]
    exact MeasurableSet.iInter fun v =>
      ((measurableGt_26 v).comp (measurable_id.div_const argumentInProof_508)) (measurableSet_singleton _)
  have hC : MeasurableSet {μ : ℝ | 0 < matrixInProof_16 (μ / argumentInProof_508)} :=
    measurableSet_lt measurable_const (measurableMatrix_2.comp (measurable_id.div_const argumentInProof_508))
  exact measurableSet_Ioc.inter (hB.inter hC)

theorem measurableSetEqIoc {ε argumentInProof_508 : ℝ} (hε : 0 < ε) (hlev : 0 < argumentInProof_508) :
    ∃ E : Finset (Fin 3 → ℤ), (∀ e, MeasurableSet (indicatorIdentity ε argumentInProof_508 e)) ∧
      ∑ e ∈ E, ∫ μ in indicatorIdentity ε argumentInProof_508 e, matrixInProof_16 (μ / argumentInProof_508) / μ = ∫ x in Set.Ioc ε 1, matrixInProof_16 x / x := by
  classical
  set g : ℝ → ℝ := fun μ => matrixInProof_16 (μ / argumentInProof_508) / μ with hg
  have hgm : Measurable g := (measurableMatrix_2.comp (measurable_id.div_const argumentInProof_508)).div measurable_id
  have hint : IntegrableOn g (Set.Ioc (ε * argumentInProof_508) argumentInProof_508) := by
    refine Measure.integrableOn_of_bounded (M := 1 / (2 * argumentInProof_508)) measure_Ioc_lt_top.ne
      hgm.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun μ hμ => ?_
    have hμ0 : 0 < μ := lt_trans (mul_pos hε hlev) hμ.1
    have hD0 : 0 ≤ matrixInProof_16 (μ / argumentInProof_508) := matrixNonneg_37 _
    have hD1 : matrixInProof_16 (μ / argumentInProof_508) ≤ μ / argumentInProof_508 / 2 := matrixBound_128 (div_pos hμ0 hlev).le
    simp only [hg]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hD0 hμ0.le), div_le_iff₀ hμ0]
    calc matrixInProof_16 (μ / argumentInProof_508) ≤ μ / argumentInProof_508 / 2 := hD1
      _ = 1 / (2 * argumentInProof_508) * μ := by field_simp
  let E : Finset (Fin 3 → ℤ) := (iocBound_8 hε).1.toFinset
  refine ⟨E, measurableSetIndicatorIdentity ε argumentInProof_508, ?_⟩
  have hdisj : Set.Pairwise (E : Set (Fin 3 → ℤ)) (Function.onFun Disjoint (indicatorIdentity ε argumentInProof_508)) := by
    intro e _ e' _ hNeInProof
    refine Set.disjoint_left.2 fun μ h h' => hNeInProof ?_
    exact h.2.1.symm.trans h'.2.1
  have hsub : (⋃ e ∈ E, indicatorIdentity ε argumentInProof_508 e) ⊆ Set.Ioc (ε * argumentInProof_508) argumentInProof_508 := by
    intro μ hμ
    simp only [Set.mem_iUnion] at hμ
    obtain ⟨e, _, h⟩ := hμ
    exact h.1
  have hzeroImpl : ∀ μ ∈ Set.Ioc (ε * argumentInProof_508) argumentInProof_508 \ ⋃ e ∈ E, indicatorIdentity ε argumentInProof_508 e, g μ = 0 := by
    intro μ hμ
    have hμ0 : 0 < μ := lt_trans (mul_pos hε hlev) hμ.1.1
    have hx : μ / argumentInProof_508 ∈ Set.Ioc ε 1 :=
      ⟨(lt_div_iff₀ hlev).2 hμ.1.1, (div_le_one hlev).2 hμ.1.2⟩
    have hD : matrixInProof_16 (μ / argumentInProof_508) = 0 := by
      by_contra hNeInProof
      have hpos : 0 < matrixInProof_16 (μ / argumentInProof_508) := lt_of_le_of_ne (matrixNonneg_37 _) (Ne.symm hNeInProof)
      apply hμ.2
      simp only [Set.mem_iUnion]
      refine ⟨ev (μ / argumentInProof_508), ?_, hμ.1, rfl, hpos⟩
      simp only [E, Set.Finite.mem_toFinset]
      exact ⟨μ / argumentInProof_508, hx, rfl⟩
    simp [hg, hD]
  have hsum : ∑ e ∈ E, ∫ μ in indicatorIdentity ε argumentInProof_508 e, g μ = ∫ μ in Set.Ioc (ε * argumentInProof_508) argumentInProof_508, g μ := by
    rw [← integral_biUnion_finset E (fun e _ => measurableSetIndicatorIdentity ε argumentInProof_508 e) hdisj
      (fun e _ => hint.mono_set fun μ h => h.1),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hsub hzeroImpl]
  rw [hsum]
  rcases le_or_gt ε 1 with h1 | h1
  · rw [← intervalIntegral.integral_of_le h1,
      ← intervalIntegral.integral_of_le (by nlinarith : ε * argumentInProof_508 ≤ argumentInProof_508)]
    have hfunImpl : (fun x => matrixInProof_16 x / x) = fun x => argumentInProof_508 * g (argumentInProof_508 * x) := by
      funext x
      simp only [hg]
      rw [mul_div_cancel_left₀ _ hlev.ne', ← mul_div_assoc, mul_div_mul_left _ _ hlev.ne']
    have hc := intervalIntegral.integral_comp_mul_left (a := ε) (b := 1) g hlev.ne'
    rw [hfunImpl, intervalIntegral.integral_const_mul, hc, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hlev.ne', one_mul, mul_one, mul_comm argumentInProof_508 ε]
  · have hA : Set.Ioc ε 1 = ∅ := Set.Ioc_eq_empty (not_lt.2 h1.le)
    have hB : Set.Ioc (ε * argumentInProof_508) argumentInProof_508 = ∅ := Set.Ioc_eq_empty (not_lt.2 (by nlinarith))
    rw [hA, hB]
    simp

theorem indicatorIdentitySubsetIoc_2 {ε argumentInProof_508 : ℝ} (hlev : 0 < argumentInProof_508) : indicatorIdentity ε argumentInProof_508 (fun _ => 1) ⊆ Set.Ioc (argumentInProof_508 / 2) argumentInProof_508 := by
  intro μ hμ
  obtain ⟨hI, he, hD⟩ := hμ
  have hx : 0 < μ / argumentInProof_508 := xPos hD
  have h2 : ev (μ / argumentInProof_508) 2 = 1 := by rw [he]
  have hs : ∑ v' ∈ Finset.univ.erase (2 : Fin 3), ⌊A v' / (μ / argumentInProof_508)⌋ = 0 := by
    unfold ev at h2
    linarith
  have hnn : ∀ v' ∈ Finset.univ.erase (2 : Fin 3), 0 ≤ ⌊A v' / (μ / argumentInProof_508)⌋ := by
    intro v' _
    refine Int.floor_nonneg.2 (div_nonneg ?_ hx.le)
    fin_cases v' <;> simp [A] <;> norm_num
  have h0 : ⌊A 0 / (μ / argumentInProof_508)⌋ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hs 0 (by decide)
  have hlt : A 0 / (μ / argumentInProof_508) < 1 := by
    have := Int.floor_eq_zero_iff.1 h0
    exact this.2
  have hA0Impl : A 0 = 2 / 5 := by simp [A]
  rw [hA0Impl, div_lt_one hx] at hlt
  have hExpBound_9 := (notLtLtIrreflLt hlt hD).1
  refine ⟨?_, hI.2⟩
  rw [lt_div_iff₀ hlev] at hExpBound_9
  linarith

theorem indicatorIdentitySubsetIoc {ε argumentInProof_508 : ℝ} (hlev : 0 < argumentInProof_508) {e : Fin 3 → ℤ} (he : e ≠ fun _ => 1) :
    indicatorIdentity ε argumentInProof_508 e ⊆ Set.Ioc (ε * argumentInProof_508) (2 / 5 * argumentInProof_508) := by
  intro μ hμ
  obtain ⟨hI, logHeightLeFinrank, _⟩ := hμ
  refine ⟨hI.1, ?_⟩
  by_contra hgt
  rw [not_le] at hgt
  have hx : 2 / 5 < μ / argumentInProof_508 := by rw [lt_div_iff₀ hlev]; linarith
  apply he
  rw [← logHeightLeFinrank]
  funext v
  exact oneIdentity_113 hx v

end ArtinLSeries.Filter.SubfieldMassSubConeData
