module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.TrivialCharIndicator
public import P.ArtinLFunctions.ArtinLSeriesFactorization.PolynomialMvPolynomial
public import P.ArtinLFunctions.ArtinLSeriesFactorization.GalFixedField
public import P.ArtinLFunctions.GaloisRepresentations.KeyHeightOneSpectrum
public import P.ArtinLFunctions.ArtinLSeriesFactorization.ExpIdentity
public import P.ArtinLFunctions.ArtinLSeriesFactorization.DualNumber
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

namespace ArtinLSeries.FiniteDimensionalSubalgebraCondition

open NumberField NumberField.InfinitePlace Complex IntermediateField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem isOpenIsOpenLtLt_2 {Ξ R : ℂ → ℂ} (powerSeriesCoeff_13 : Differentiable ℂ Ξ)
    (hR : DifferentiableOn ℂ R {s : ℂ | 0 < s.re}) (h : ∀ s : ℂ, 1 < s.re → Ξ s = R s) :
    ∀ s : ℂ, 0 < s.re → Ξ s = R s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA := powerSeriesCoeff_13.differentiableOn.analyticOnNhd hU
  have hB := hR.analyticOnNhd hU
  have hconv : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt (r := 0)).isPreconnected
  have h2 : (2:ℂ) ∈ {s : ℂ | 0 < s.re} := by
    show (0:ℝ) < (2:ℂ).re
    norm_num
  have hO : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have logHeightLeFinrank : Ξ =ᶠ[nhds (2:ℂ)] R := by
    filter_upwards [hO.mem_nhds (show (1:ℝ) < (2:ℂ).re by norm_num)] with s hs using h s hs
  intro s hs
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB hconv h2 logHeightLeFinrank hs

theorem differentiableOnGtGamma (F : ℂ → ℂ) (hF : Differentiable ℂ F) (e a b : ℕ) :
    DifferentiableOn ℂ (fun s => s ^ e * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b * F s)
      {s : ℂ | 0 < s.re} := by
  have hG : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ Gammaℝ z := by
    intro z hz
    have h : DifferentiableAt ℂ (fun s => ((Gammaℝ s)⁻¹)⁻¹) z :=
      (differentiable_Gammaℝ_inv z).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
    simpa only [inv_inv] using h
  intro s hs
  have hs' : 0 < s.re := hs
  have h1 : 0 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hG1Impl : DifferentiableAt ℂ (fun z => Gammaℝ (z + 1)) s :=
    (hG _ h1).comp s (differentiableAt_id.add_const 1)
  refine DifferentiableAt.differentiableWithinAt ?_
  exact (((differentiableAt_id.pow e).mul ((hG s hs').pow a)).mul (hG1Impl.pow b)).mul (hF s)

theorem differentiableEqGamma (hH : NumberFieldDifferentiableCondition) (hR : NumberFieldIsGaloisCondition) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hSubIdentity_3 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ trivialCharIndicator ψ * Complex.exp (logArtinLSeries (inducedLinearCharacter H ψ) s))
    (φ : M →+* ℂ) (τ : Gal(M/ℚ)) (hτ : ComplexEmbedding.IsConj φ τ) :
    ∃ a b : ℕ, (a : ℂ) = (inducedLinearCharacter H ψ 1 + inducedLinearCharacter H ψ τ) / 2 ∧
      (b : ℂ) = (inducedLinearCharacter H ψ 1 - inducedLinearCharacter H ψ τ) / 2 ∧
      ∃ Ξ : ℂ → ℂ, Differentiable ℂ Ξ ∧ ∀ s : ℂ, 0 < s.re →
        Ξ s = s ^ trivialCharIndicator ψ * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b * F s := by
  classical
  obtain ⟨c, hCNotMemAdjoin, hcR⟩ := hR (fixedField H) M (LogEulerProduct.PadicAlgClCondition_2.galFixedField H ψ)
  have hind : inducedLinearCharacter H ψ =
      inducedLinearCharacter (subgroupGal (fixedField H) M) (subgroupGal_3 (LogEulerProduct.PadicAlgClCondition_2.galFixedField H ψ)) := by
    rw [LogEulerProduct.PadicAlgClCondition_2.fixedFieldIdentity]
    rfl
  obtain ⟨ha, hb⟩ := LogEulerProduct.nrRealPlacesEqCard (LogEulerProduct.PadicAlgClCondition_2.galFixedField H ψ) c hcR φ τ hτ
  refine ⟨nrRealPlaces (fixedField H) - c.infinitePlaceIsReal.card + nrComplexPlaces (fixedField H),
    c.infinitePlaceIsReal.card + nrComplexPlaces (fixedField H), by rw [hind]; exact ha,
    by rw [hind]; exact hb, ?_⟩
  have hSubmoduleLeM : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ trivialCharIndicator ψ * c.lSeriesCoeff s := by
    intro s hs
    rw [hSubIdentity_3 s hs, LogEulerProduct.PadicAlgClCondition_2.fixedFieldIdentity,
      LogEulerProduct.keyHeightOneSpectrum (K := fixedField H) (fun g => (LogEulerProduct.PadicAlgClCondition_2.galFixedField H ψ g : ℂ)) hs,
      LogEulerProduct.expIdentity_72 (LogEulerProduct.PadicAlgClCondition_2.galFixedField H ψ) c hCNotMemAdjoin hs]
  have hG : ∀ s : ℂ, c.gammaNrRealPlaces s =
      Gammaℝ s ^ (nrRealPlaces (fixedField H) - c.infinitePlaceIsReal.card + nrComplexPlaces (fixedField H)) *
        Gammaℝ (s + 1) ^ (c.infinitePlaceIsReal.card + nrComplexPlaces (fixedField H)) := by
    intro s
    unfold NumberFieldToFunIdealModulusData.gammaNrRealPlaces
    rw [← Gammaℝ_mul_Gammaℝ_add_one, mul_pow, pow_add, pow_add]
    ring
  obtain ⟨⟨ξ, differentiableInProof_28, hInlIdentity_6, argumentInProof_430⟩, -⟩ := hH (fixedField H) c
  refine ⟨if ψ = 1 then ξ else dslope (dslope ξ 0) 1, ?_, ?_⟩
  · split_ifs
    · exact differentiableInProof_28
    · have h0 := (Complex.differentiableOn_dslope (f := ξ) (c := 0) (s := Set.univ)
        Filter.univ_mem).mpr differentiableInProof_28.differentiableOn
      have h1 := (Complex.differentiableOn_dslope (f := dslope ξ 0) (c := 1) (s := Set.univ)
        Filter.univ_mem).mpr h0
      exact differentiableOn_univ.mp h1
  · refine isOpenIsOpenLtLt_2 ?_ (differentiableOnGtGamma F hF _ _ _) ?_
    · split_ifs
      · exact differentiableInProof_28
      · have h0 := (Complex.differentiableOn_dslope (f := ξ) (c := 0) (s := Set.univ)
          Filter.univ_mem).mpr differentiableInProof_28.differentiableOn
        have h1 := (Complex.differentiableOn_dslope (f := dslope ξ 0) (c := 1) (s := Set.univ)
          Filter.univ_mem).mpr h0
        exact differentiableOn_univ.mp h1
    intro s hs
    have hs0 : s ≠ 0 := by
      intro h; rw [h, Complex.zero_re] at hs; linarith
    have hs1 : s ≠ 1 := by
      intro h; rw [h, Complex.one_re] at hs; linarith
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    by_cases hψ : ψ = 1
    · have he : trivialCharIndicator ψ = 1 := by simp [trivialCharIndicator, hψ]
      rw [if_pos hψ, hInlIdentity_6 s hs, hSubmoduleLeM s hs, hG s, he]
      ring
    · have he : trivialCharIndicator ψ = 0 := by simp [trivialCharIndicator, hψ]
      have hψ' : LogEulerProduct.PadicAlgClCondition_2.galFixedField H ψ ≠ 1 := by
        intro h'
        apply hψ
        refine MonoidHom.ext fun x => ?_
        have := DFunLike.congr_fun h' ((LogEulerProduct.PadicAlgClCondition_2.galFixedField_2 H).symm x)
        simpa [LogEulerProduct.PadicAlgClCondition_2.galFixedField] using this
      have hP : ¬ c.CharZeroSchemeCondition := fun   hP => hψ' (oneIdentity_88 _ c hCNotMemAdjoin hP)
      obtain ⟨argumentInProof_424, hFixedField_2⟩ := argumentInProof_430 hP
      rw [if_neg hψ, dslope_of_ne _ hs1, slope_def_field, dslope_of_ne _ hs0, dslope_of_ne _ one_ne_zero,
        slope_def_field, slope_def_field, argumentInProof_424, hFixedField_2, hInlIdentity_6 s hs, hSubmoduleLeM s hs, hG s, he]
      field_simp
      ring

end ArtinLSeries.FiniteDimensionalSubalgebraCondition
