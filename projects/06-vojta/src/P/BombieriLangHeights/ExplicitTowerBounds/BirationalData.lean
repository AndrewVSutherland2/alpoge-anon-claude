import P.BombieriLangHeights.ExplicitTowerBounds.Depth

namespace Arithmetic.TowerFactorials
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.V.SharpForm Arithmetic.CompleteVarieties

structure DomIntegralIdentityFinFaceData : Prop where
  sizes : DivisorialModels.PairFilterLogUpdateCommData
  exists_bounded_pderiv_unit : DivisorialModels.CharZeroValuationSubringCondition_8
  fraction : DivisorialModels.CharZeroValuationSubringCondition_13
  cardIffValuationIdentity : DivisorialModels.FiniteDimensionalSubalgebraCondition
  descend : DivisorialModels.CharZeroTrdegCondition_2
  isDivisorial_of_coord : DivisorialModels.CharZeroValuationSubringCondition_12
  formallyUnramifiedLocalization : DivisorialModels.RingAutAlgebraicNumbersCondition
  quotOfSize_iterate_deriv : DivisorialModels.CharZeroDerivationCondition_13
  jacobianDet_update_dual : DivisorialModels.EtaleCoordinatesAlgOfSizeCondition
  hTrueGt : CharZeroIntermediateFieldCondition_4.CharZeroSubalgebraCondition_2 fun _ _ _ _ => True
  exists_divisorial_not_mem : IdealSheafHeights.CharZeroMvPolynomialCondition_7
  base : IdealSheafHeights.NumberFieldCharZeroCondition_5
  closure : SpaceAnalyticAtCondition.CharZeroDerivationCondition_2
  maximalIdealEqLog : NumberFieldPlaceCondition
  count : PairForm.PairNumberFieldCondition
  trdeg : NumberFieldCharZeroCondition_4
  basis : CharZeroHasTrdegCondition_2
  evaluation : NumberFieldCharZeroCondition_2
  basic : SizeCalculus.AlgOfSizeNatAbsCondition_2
  monic : SizeCalculus.AlgOfSizeMvPolynomialCondition
  charpoly : SizeCalculus.MatrixMvPolynomialCondition_11
  exists_charpoly_add_mul : SizeCalculus.PolynomialMvPolynomialCondition_5
  algOfSize_of_mul_root : SizeCalculus.MvPolynomialPolynomialCondition_6
  arithmeticInProof : GrowthSteps.MonotoneConditionCondition
  root : PairHeightBounds.NumberFieldPolynomialCondition (GrowthSteps.arithmeticInProof 0)^[9]
  height : NumberFieldQuotOfSizeCondition (GrowthSteps.arithmeticInProof 0)^[9]
  sized : CharZeroIsTranscendenceBasis
  reg : CharZeroGermCondition
  regular : CharZeroGermCondition_5
  transfer : SharpForm.NumberFieldGermCondition

structure BirationalData : Prop where
  hcardToFinset : TowerFactorials.CharZeroAlgebraicIndependent
  matrixDet_sub_valuation_le : TowerFactorials.CharZeroValuationSubringCondition_28
  isUnitDet_8 : TowerFactorials.DerivationConditionCondition
  hstepHquot : TowerFactorials.ArithmeticCondition_10
  liftCondition_213 : TowerFactorials.LiftCondition_39
  boundIsLocalization : TowerFactorials.ArithmeticAbelianHeightsCondition_19
  liftCondition_197 : TowerFactorials.LiftCondition_32
  hliftBGt : TowerFactorials.ArithmeticCondition_78
  bGtFactor : TowerFactorials.LiftCondition_70
  lamCondition_12 : TowerFactorials.LamCondition_20
  lift_valuation_matrixDet : TowerFactorials.ArithmeticCondition_261
  liftCondition_202 : TowerFactorials.LiftCondition_47
  lift_place_matrixDet : TowerFactorials.LiftConditionCondition_9
  liftCondition_193 : TowerFactorials.LiftCondition_36
  liftCondition_210 : TowerFactorials.LiftCondition_35
  liftCondition_195 : TowerFactorials.LiftCondition_38
  lift_errPair : TowerFactorials.ErrCoreCondition
  hgInProof : TowerFactorials.CardCarrierCondition
  hqAeval : TowerFactorials.FormValueInequalityOfCore
  hgHgg : TowerFactorials.LiftLangCondition_2
  errCondition_5 : TowerFactorials.ErrCondition_3
  algOfSizeClosureOfBasicRules : TowerFactorials.AlgOfSizeClosureOfBasicRules
  basisSizeRulesOfSizedTransfer : TowerFactorials.BasisSizeRulesOfSizedTransfer
  iterateSizeRulesOfComponents : TowerFactorials.IterateSizeRulesOfComponents
  iterate_le_size_depth : TowerFactorials.SizeDepthCondition_3
  sizeHeight : TowerFactorials.TowerComparisonsOfMonotone
  exists_point_of_specialises : TowerFactorials.CharZeroGenCondition
  exceptional_or_exists_point_explicit : TowerFactorials.TowerFactorialSizeCondition
  factorialBetaReduce : TowerFactorials.ArithmeticAllDegreesFormCondition_37
  towerBounds_of_explicitBounds : TowerFactorials.TowerBoundsOfExplicitBounds

theorem bGtPowLePowRight {a : ℕ} {G : ℕ → ℕ} (h : ∀ i, 0 < i → lamInProof a G^[i]) {i j : ℕ} (hi : 0 < i) (hij : 99 * i ≤ j) :
    MatrixTranslateIsSymmPhaseCases a G^[i] G^[j] := by
  refine ⟨h i hi, fun b => ?_⟩
  have h₁ := h 1 one_pos
  have le : id ≤ G := fun x => by
    have := (Nat.le_self_pow (n := 4) (by norm_num) (a + x + 2)).trans (h₁.matrixEqFinitePlace x)
    simp only [Function.iterate_one] at this
    change x ≤ G x
    omega
  rw [← Function.iterate_mul]
  exact Function.monotone_iterate_of_id_le le (by omega) b

theorem basicMonic (k : DomIntegralIdentityFinFaceData) (p : BirationalData) : LamSizeCondition :=
  p.iterateSizeRulesOfComponents k.arithmeticInProof (p.algOfSizeClosureOfBasicRules k.basic k.monic k.charpoly k.exists_charpoly_add_mul k.algOfSize_of_mul_root) (p.basisSizeRulesOfSizedTransfer k.sized) k.root
    k.height

theorem basicMonicIterateMul (k : DomIntegralIdentityFinFaceData) (p : BirationalData) (a : ℕ) : PairValuationSubringCondition a (explicitGrowth a)^[99 ^ 2 * (2 * a + 1)] := by
  have powDvdIdeal := basicMonic k p a
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * a + 1 := ⟨_, rfl⟩
  rw [← hc]
  have st : ∀ i j, 0 < i → 99 * i ≤ j → MatrixTranslateIsSymmPhaseCases a (explicitGrowth a)^[i] (explicitGrowth a)^[j] := fun _ _ => bGtPowLePowRight powDvdIdeal
  have tm := p.lamCondition_12 _ _ (explicitGrowth a)^[99 * c] (powDvdIdeal 99 (by norm_num))
    (fun b => by rw [← Function.iterate_mul, hc]) (p.hliftBGt k.hTrueGt p.hcardToFinset _ _ _ (st 1 99 one_pos le_rfl))
    (p.bGtFactor p.hcardToFinset _ _ _ (st 1 99 one_pos le_rfl))
  exact p.lift_valuation_matrixDet k.closure k.jacobianDet_update_dual k.exists_divisorial_not_mem p.matrixDet_sub_valuation_le _ _ _
    (st (99 * c) (99 ^ 2 * c) (by omega) (by omega)) tm

theorem coreSize (k : DomIntegralIdentityFinFaceData) (p : BirationalData) (g : ℕ) : Core g (size (depth g)) := by
  have powDvdIdeal := basicMonic k p (g + 1)
  have bound := p.iterate_le_size_depth g
  have natDegreeEqQ := basicMonicIterateMul k p (g + 1)
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * (g + 1) + 1 := ⟨_, rfl⟩
  rw [← hc] at bound natDegreeEqQ
  have st : ∀ i j, 0 < i → 99 * i ≤ j → MatrixTranslateIsSymmPhaseCases (g + 1) (explicitGrowth (g + 1))^[i] (explicitGrowth (g + 1))^[j] :=
    fun _ _ => bGtPowLePowRight powDvdIdeal
  have re := fun j hj => p.isUnitDet_8 _ _ _ (st 1 j one_pos hj)
  have ge := p.hstepHquot _ _ _ (st 1 99 one_pos le_rfl)
  have mulBoundInProof := p.liftCondition_213 k.exists_bounded_pderiv_unit k.fraction k.cardIffValuationIdentity k.descend k.isDivisorial_of_coord k.formallyUnramifiedLocalization
    k.quotOfSize_iterate_deriv _ _ _ (st 99 (99 ^ 2) (by norm_num) (by norm_num)) ge
  have constantCoeffEqAdd := p.boundIsLocalization k.exists_bounded_pderiv_unit k.jacobianDet_update_dual _ _ _ (st (99 ^ 2) (99 ^ 3) (by norm_num) (by norm_num))
    (re _ (by norm_num)) mulBoundInProof
  have algebraMapInProof_10 := p.liftCondition_197 k.jacobianDet_update_dual _ _ _ (st (99 ^ 3) (99 ^ 4) (by norm_num) (by norm_num)) (re _ (by norm_num)) constantCoeffEqAdd
  have la := fun j hj => p.lift_place_matrixDet k.maximalIdealEqLog _ _ _ (st (99 ^ 2 * c) j (by omega) hj) natDegreeEqQ
  have psImpl := fun j hj => p.liftCondition_195 k.maximalIdealEqLog _ _ _ (st 1 j one_pos hj)
  have toPArithmeticAction := p.liftCondition_202 _ _ _ (st (99 ^ 4) (99 ^ 6 * c) (by norm_num) (by omega)) algebraMapInProof_10
  have aevalMemSubmodule := p.liftCondition_193 k.maximalIdealEqLog _ _ _ (st (99 ^ 6 * c) (99 ^ 7 * c) (by omega) (by omega)) (la _ (by omega)) toPArithmeticAction
  have fa := p.liftCondition_210 k.maximalIdealEqLog _ _ _ (st (99 ^ 7 * c) (99 ^ 8 * c) (by omega) (by omega)) (psImpl _ (by omega))
    (la _ (by omega)) aevalMemSubmodule
  have hg := p.lift_errPair k.maximalIdealEqLog k.count _ _ _ (st (99 ^ 8 * c) (99 ^ 9 * c) (by omega) (by omega))
    (psImpl _ (by omega)) fa
  exact ⟨_, powDvdIdeal _ (by omega), psImpl _ (by omega), hg, p.hgInProof _ _ _ (st 1 _ one_pos (by omega)), bound⟩

theorem computableCurves (k : DomIntegralIdentityFinFaceData) (p : BirationalData)
    (h : NumberFieldGermCondition_3 (fun n β d => towerInProof (n + d) β) fun n β d L => L + towerInProof (n + d) β) :
    TowerCondition_2 ∧ TowerCondition_3 ∧ TowerCondition_4 := by
  have good := p.exceptional_or_exists_point_explicit k.reg k.regular k.transfer p.hcardToFinset p.exists_point_of_specialises _ _ h
  beta_reduce at good
  obtain ⟨h₁, h₂, h₃⟩ := p.towerBounds_of_explicitBounds (p.sizeHeight k.arithmeticInProof)
  have lang := h₂ (p.hgHgg k.sizes _ _ _ _ (coreSize k p) (fun _ _ _ hL => add_nonneg hL (Nat.cast_nonneg _)) good)
  refine ⟨h₁ (p.hqAeval k.sizes _ _ _ _ (coreSize k p) (fun _ _ _ hL => add_nonneg hL (Nat.cast_nonneg _)) good), lang, ?_⟩
  unfold TowerCondition_3 DivisorialModels.RegularPairCondition at lang
  have projectiveVarieties_2 := p.errCondition_5 k.trdeg k.basis k.evaluation k.base _ _ _ lang
  beta_reduce at projectiveVarieties_2
  exact h₃ projectiveVarieties_2

theorem goodReg (k : DomIntegralIdentityFinFaceData) (p : BirationalData) (E : ℕ → ℕ → ℕ) (hE : ∀ g, E (g + 1) (sizeDepth_2 g) = towerFactorial g)
    (h : NumberFieldGermCondition_3 (fun n β _ => E n β) fun n β d L => E n β * (d * (1 + Real.log d) ^ E n β + L) + d) :
    AbcStatementPairCondition_2 ∧ TowerLogCondition ∧ TowerLogCondition_3 := by
  have good := p.exceptional_or_exists_point_explicit k.reg k.regular k.transfer p.hcardToFinset p.exists_point_of_specialises _ _ h
  simp only [hE] at good
  have nonneg : ∀ (g d : ℕ) (L : ℝ), 0 ≤ L → 0 ≤ towerFactorial g * (d * (1 + Real.log d) ^ towerFactorial g + L) + d :=
    fun g d L hL => by
      have := Real.log_natCast_nonneg d
      positivity
  obtain ⟨h₁, h₂, h₃⟩ := p.factorialBetaReduce (p.sizeHeight k.arithmeticInProof)
  have lang := h₂ (p.hgHgg k.sizes _ _ _ _ (coreSize k p) nonneg good)
  refine ⟨h₁ (p.hqAeval k.sizes _ _ _ _ (coreSize k p) nonneg good), lang, ?_⟩
  unfold TowerLogCondition at lang
  have projectiveVarieties_2 := p.errCondition_5 k.trdeg k.basis k.evaluation k.base _ _ _ lang
  beta_reduce at projectiveVarieties_2
  exact h₃ projectiveVarieties_2

end Arithmetic.TowerFactorials
