module
public import P.FaltingsHeightBounds.UniformThetaLevel.LcmCondition
public import P.FaltingsHeightBounds.UniformThetaLevel.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.UniformThetaLevel.ArithmeticAbelianHeightsCondition2
public import P.FaltingsHeightBounds.ThetaMapInjectivity.MaxHbase

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaEmbeddingBounds

def ArithmeticAbelianHeightsCondition_383 : Prop :=
  MatrixIsSymmCondition_2 → ThetaVectorNeZeroEven → ThetaMatchAffineTwo → ThetaFiberIsLatticeCosetTwo →
    AffineThetaMatchSymplecticTwo →
    ∀ (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ), ThetaImageCutOutInDegree k → MatrixMvPolynomialCondition_8 m →
      ∀ g M : ℕ, 0 < M → 2 * m g 2 (k g) ∣ M → ThetaConstDetermineOrbit g M

def ArithmeticAbelianHeightsCondition_312 : Prop :=
  ThetaVectorNeZeroEven → ThetaFiberIsLatticeCosetEven → ExistsCongruentThetaNullNeZeroTwo →
    ∀ g K₁ K₂ K₃ : ℕ, (∀ M : ℕ, 0 < M → 2 * K₁ ∣ M → ThetaConstDetermineOrbit g M) →
      MatrixSymplecticGroupCondition_23 g 2 K₂ → MatrixSymplecticGroupCondition_3 g K₃ →
      ∀ M : ℕ, 0 < M → 2 * K₁ * K₂ * K₃ ∣ M → ThetaEmbeddingBounds.ScaledThetaJacobianWellDefined g M

def ArithmeticAbelianHeightsCondition_367 : Prop :=
  ThetaFiberIsLatticeCosetEven → ExistsCongruentThetaNullNeZeroTwo →
    ∀ g K K₂ : ℕ, (∀ M : ℕ, 0 < M → 2 * K ∣ M → ThetaConstDetermineOrbit g M) →
      MatrixSymplecticGroupCondition_4 g 2 K₂ →
      ∀ M : ℕ, 0 < M → 2 * K * K₂ ∣ M → ThetaEmbeddingBounds.ThetaMapFiberNearbyParams g M

def lcmMax (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (KInProof B B' SubmoduleIdealCondition subringInProof_43 idealMvPolynomial_2 naturalInProof_57 : ℕ → ℕ) (g : ℕ) : ℕ :=
  4 * lcmInProof (maxInProof_50 KInProof B B') (lcmInProof_2 k m fun _ N => 2 * N) g *
    (2 * max (B g) 1) * (2 * m g 2 (k g) * 4 * subringInProof_43 g) *
    (4 * max (B' g) 1 * (2 * m g 2 (k g) * SubmoduleIdealCondition g)) * maxInProof_50 KInProof B B' g * idealMvPolynomial_2 g * naturalInProof_57 g

theorem lcmMaxSubring
    (lcmPos_4 : ArithmeticAbelianHeightsCondition_383) (lcmPos_2 : ArithmeticAbelianHeightsCondition_312)
    (lcmPos_13 : ArithmeticAbelianHeightsCondition_367) (lcmPos_7 : ArithmeticAbelianHeightsCondition_136)
    (lcmPos_3 : ArithmeticAbelianHeightsCondition_113) (maxCondition_21 : MaxCondition_20)
    (maxCondition_22 : MaxCondition_28) (lcmPos_10 : ArithmeticAbelianHeightsCondition_195)
    (lcmPos_17 : ArithmeticAbelianHeightsCondition_177) (lcmPos_15 : MaxConditionMaxCondition)
    (lcmCondition_2 : LcmCondition) (lcmPos_8 : ArithmeticAbelianHeightsCondition_126)
    (lcmPos_14 : RangeConditionCondition_3) (lcmPos_9 : ArithmeticAbelianHeightsCondition_181)
    (lcmPos_19 : ArithmeticAbelianHeightsCondition_93) (lcmPos_12 : ArithmeticAbelianHeightsCondition_97)
    (lcmPos_16 : ArithmeticAbelianHeightsCondition_90) (lcmPos_6 : ArithmeticAbelianHeightsCondition_153)
    (lcmPos_11 : ArithmeticAbelianHeightsCondition_165) (lcmPos_5 : ArithmeticAbelianHeightsCondition_103)
    (lcmPos_18 : ArithmeticAbelianHeightsCondition_199)
    (hBD : MvPolynomialIsWeightedHomogeneous) (argumentInProof_29 : ThetaFiberIsLatticeCosetTwo) (argumentInProof_30 : ThetaMatchAffineTwo)
    (hdescInProof_2 : ThetaVectorNeZeroEven) (argumentInProof_36 : ThetaJetLinearIndependentEven)
    {k : ℕ → ℕ} (hk : ThetaImageCutOutInDegree k) {m : ℕ → ℕ → ℕ → ℕ}
    (hm : MatrixMvPolynomialCondition_8 m) {KInProof : ℕ → ℕ}
    (frInProof_2 : ∀ g, 0 < KInProof g ∧ ∀ M : ℕ, 0 < M → KInProof g ∣ M → ExistsFrameDetNeZero g M)
    {c : ℕ → ℝ} (hc : ArithmeticAbelianHeightsCondition_26 c) {B B' : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → ExistsThetaJacobianNeZeroOnReduced g (c g) M)
    (hB' : ∀ g M : ℕ, B' g ≤ M → ReducedThetaConstBounds g (c g) M) {SubmoduleIdealCondition : ℕ → ℕ}
    (hzeroZMOD : ∀ g, 0 < SubmoduleIdealCondition g ∧ MatrixSymplecticGroupCondition_4 g 2 (SubmoduleIdealCondition g)) {subringInProof_43 : ℕ → ℕ}
    (hKs : ∀ g, 0 < subringInProof_43 g ∧ MatrixSymplecticGroupCondition_3 g (subringInProof_43 g)) {idealMvPolynomial_2 : ℕ → ℕ}
    (hIcoMembership_2 : ∀ g, 0 < idealMvPolynomial_2 g ∧ ∀ M : ℕ, 0 < M → idealMvPolynomial_2 g ∣ M → ThetaRelationIdealDefinedOverBase g M)
    {naturalInProof_57 : ℕ → ℕ} {D : ℕ → ℕ → ℕ} (hBInProof_3 : ArithmeticAbelianHeightsCondition_33 naturalInProof_57 D) :
    ArithmeticAbelianHeightsCondition_34 (lcmMax k m KInProof B B' SubmoduleIdealCondition subringInProof_43 idealMvPolynomial_2 naturalInProof_57) D := by
  have hχ : ExistsQuarterCharThetaNullProdNeZero := selUniv
  have distCone : ThetaFormsFinrankLe := inlInrNe
  have hprime : TwistedThetaRelationIdealPrime := analyticOnNhdConst lamLamBound
  have hdescInProof_5 : TwistedThetaRelationTrdeg := arithmeticAbelianHeights_36 lamLamBound
    cexpIdentityTsumMulLeft argumentInProof_36 distCone
  have hHpropHMIdentity : ThetaFiberIsLatticeCosetEven := hpropHM argumentInProof_29 hdescInProof_2
  have submoduleMatrix_8 : ExistsCongruentThetaNullNeZeroTwo := posOfNeZeroNeIff hdescInProof_2
  have hAevalEqDerivation : AffineThetaMatchExpQuadraticTwo := hpropDvdRefl
    differentiableGt_2 hdescInProof_2 argumentInProof_29 cexpIdentityTsumMulLeft
    fderivFderivIdentity
  have hJ2 : AffineThetaMatchSymplecticTwo :=
    hpropHcong cexpIdentityTsumMulLeft hdescInProof_2 hAevalEqDerivation
  have hU : ∀ g : ℕ, MatrixIsSymmCondition_3 g :=
    hsuppSupport summableMFourier
  have hHBIdentity_3 := lcmPos_15 maxCondition_21 maxCondition_22 lcmPos_10 (pushNotInProof_10 hBD) KInProof B B' c frInProof_2 hc hB hB'
  have hm0 : ∀ g, 0 < m g 2 (k g) := fun g => (hm g 2 (k g) two_pos (dvd_refl 2) (hk g).1).1
  have hValuationIff : ArithmeticAbelianHeightsCondition_333 (lcmInProof_2 k m fun _ N => 2 * N) := fun g =>
    ⟨Nat.lcm_pos (by have := hm0 g; positivity) (by norm_num), fun M hM hd =>
      lcmPos_3 hpropExpIdentity hdescInProof_2 argumentInProof_30 argumentInProof_29 hJ2 submoduleMatrix_8 k m (fun _ N => 2 * N) hk hm
        lcmPos_7 g M hM ((Nat.dvd_lcm_left _ _).trans hd) ((Nat.dvd_lcm_right _ _).trans hd)⟩
  have hconj := lcmCondition_2 lcmPos_17 hprime hdescInProof_5 hdescInProof_2 _ _ hHBIdentity_3 hValuationIff
  have hHdesc : ∀ (g M : ℕ) (hM : 0 < M), CoprimeMvPolynomialCondition_2 g M hM := fun g M hM =>
    mvPolynomialEvalIdentity g M hM
      (huniqMapZero g M hM (matrixSupport (g := g) (M := M))
        (subsetOfFinite g M) (hU g) (matrixSupport_2 g M hM))
  intro g
  have hb0Impl : 0 < maxInProof_50 KInProof B B' g := by
    unfold maxInProof_50; have := (frInProof_2 g).1; positivity
  have hs0 : 0 < lcmInProof_2 k m (fun _ N => 2 * N) g :=
    Nat.lcm_pos (by have := hm0 g; positivity) (by norm_num)
  have hc0 : 0 < lcmInProof (maxInProof_50 KInProof B B') (lcmInProof_2 k m fun _ N => 2 * N) g := by
    unfold lcmInProof; exact Nat.mul_pos two_pos (Nat.lcm_pos four_pos (Nat.lcm_pos hb0Impl hs0))
  refine ⟨?_, fun M hM hd => ?_⟩
  · unfold lcmMax
    have := hm0 g; have := (hzeroZMOD g).1; have := (hKs g).1; have := (hIcoMembership_2 g).1; have := (hBInProof_3 g).1
    positivity
  set IsOpenIsConnectedCondition := lcmInProof (maxInProof_50 KInProof B B') (lcmInProof_2 k m fun _ N => 2 * N) g
  set FrameCondition := maxInProof_50 KInProof B B' g with frameConditionMax
  set Z := 2 * max (B g) 1
  set W := 2 * m g 2 (k g) * 4 * subringInProof_43 g
  set P := 4 * max (B' g) 1 * (2 * m g 2 (k g) * SubmoduleIdealCondition g)
  have hd' : 4 * IsOpenIsConnectedCondition * Z * W * P * FrameCondition * idealMvPolynomial_2 g * naturalInProof_57 g ∣ M := hd
  have h4 : 4 ∣ M := dvd_trans ⟨IsOpenIsConnectedCondition * Z * W * P * FrameCondition * idealMvPolynomial_2 g * naturalInProof_57 g, by ring⟩ hd'
  have hLc : IsOpenIsConnectedCondition ∣ M := dvd_trans ⟨4 * Z * W * P * FrameCondition * idealMvPolynomial_2 g * naturalInProof_57 g, by ring⟩ hd'
  have hZImpl : Z ∣ M := dvd_trans ⟨4 * IsOpenIsConnectedCondition * W * P * FrameCondition * idealMvPolynomial_2 g * naturalInProof_57 g, by ring⟩ hd'
  have hW : W ∣ M := dvd_trans ⟨4 * IsOpenIsConnectedCondition * Z * P * FrameCondition * idealMvPolynomial_2 g * naturalInProof_57 g, by ring⟩ hd'
  have hP : P ∣ M := dvd_trans ⟨4 * IsOpenIsConnectedCondition * Z * W * FrameCondition * idealMvPolynomial_2 g * naturalInProof_57 g, by ring⟩ hd'
  have hLbImpl : FrameCondition ∣ M := dvd_trans ⟨4 * IsOpenIsConnectedCondition * Z * W * P * idealMvPolynomial_2 g * naturalInProof_57 g, by ring⟩ hd'
  have hDvdTransIdentity_10 : idealMvPolynomial_2 g ∣ M := dvd_trans ⟨4 * IsOpenIsConnectedCondition * Z * W * P * FrameCondition * naturalInProof_57 g, by ring⟩ hd'
  have hDvdTransIdentity_8 : naturalInProof_57 g ∣ M := dvd_trans ⟨4 * IsOpenIsConnectedCondition * Z * W * P * FrameCondition * idealMvPolynomial_2 g, by ring⟩ hd'
  have hFiniteDimensionalIdentity_5 : KInProof g ∣ M :=
    dvd_trans ⟨2 * max (B g) 1 * (4 * max (B' g) 1), by rw [frameConditionMax]; unfold maxInProof_50; ring⟩ hLbImpl
  have hAddBound_33 : B' g ≤ M := by
    have h1 : 4 * max (B' g) 1 ∣ M := dvd_trans ⟨2 * m g 2 (k g) * SubmoduleIdealCondition g, by ring⟩ hP
    have h2 := Nat.le_of_dvd hM h1
    have h3 := le_max_left (B' g) 1
    omega
  have hLcmPos_3 : ∀ M' : ℕ, 0 < M' → 2 * m g 2 (k g) ∣ M' → ThetaConstDetermineOrbit g M' :=
    lcmPos_4 hpropExpIdentity hdescInProof_2 argumentInProof_30 argumentInProof_29 hJ2 k m hk hm g
  have hLcmPos_6 : MatrixSymplecticGroupCondition_23 g 2 4 := fun M' h0 h1 h2 =>
    (lcmPos_7 g 2 le_rfl).2 M' h0 h1 h2
  have hFEqMvPolynomial : ExistsFrameDetNeZero g M := (frInProof_2 g).2 M hM hFiniteDimensionalIdentity_5
  have hzjImpl : ThetaEmbeddingBounds.ExistsThetaJacobianNeZero g M :=
    maxCondition_21 castToBlocks_2 arithmeticAbelianHeights_17 sumBoundCard
      g (c g) (B g) (hc g).1 (hc g).2 (hB g) M hM hZImpl
  have hLcmPos_7 : ZeroLocusEvalCondition_3 g M := (hHBIdentity_3 g).2 M hM hLbImpl
  have hLcmPos_4 : ThetaEmbeddingBounds.ScaledThetaJacobianWellDefined g M :=
    lcmPos_2 hdescInProof_2 hHpropHMIdentity submoduleMatrix_8 g (m g 2 (k g)) 4 (subringInProof_43 g) hLcmPos_3 hLcmPos_6 (hKs g).2 M hM hW
  have hMulEqLeMulOfOneLeLeft_4 : ThetaEmbeddingBounds.ThetaMapFiberNearbyParams g M :=
    lcmPos_13 hHpropHMIdentity submoduleMatrix_8 g (m g 2 (k g)) (SubmoduleIdealCondition g) hLcmPos_3 (hzeroZMOD g).2 M hM
      (dvd_trans ⟨4 * max (B' g) 1, by ring⟩ hP)
  have hbdd : ThetaEmbeddingBounds.ThetaMapCompactLocalPreimage g M :=
    lcmPos_6 continuousOnMatrix hcongEqZeroOrPos hdescInProof_2 g (c g)
      (hc g).1 (hc g).2 (B' g) (fun M' h => hB' g M' h) M hM h4 hAddBound_33
  have valuationAlgebraMap_5 : ExistsNearbyThetaPreimage g M :=
    lcmPos_16 continuousOnMatrix g M hM hbdd hMulEqLeMulOfOneLeLeft_4
  have hwc : ContinuousOnCondition_2 g M :=
    lcmPos_5 sumBoundCard g M hM hLcmPos_4 hLcmPos_7 valuationAlgebraMap_5
  have zeroLocusInProof : ThetaMapLocalImmersion g M := lcmPos_19 sumBoundCard g M hM hFEqMvPolynomial hzjImpl
  have hcov : ThetaEmbeddingBounds.ZeroLocusLocallyInThetaImage g M := lcmPos_12 hχ g M hM h4 hLcmPos_7 valuationAlgebraMap_5
  have hgp : ExistsChartAtThetaPoint g M := lcmPos_9 hχ isPrime_vanishingIdeal_universalThetaCone
    (hcovNhds isPrimeGinj
      coordSep coordEval hpresContinuousOn
      filterUpwardsMvPolynomial
      (hpresInlInr hpresMvPolynomial
        (coordInProof_7 aeIffMeasureMonoNull
          coordFiniteMinimalPrimesOfIs))
      isEmptyOrNonemptyFilter hstrictHasStrictFDerivAt) g M hM h4 zeroLocusInProof hcov
  obtain ⟨hD0, hden⟩ := (hBInProof_3 g).2 M hM hDvdTransIdentity_8
  have hLcmPos_2 : PolynomialMvPolynomialCondition_10 g M := fun I => by
    obtain ⟨q, hq, -, hrel⟩ := hden I
    exact ⟨q, hq, hrel⟩
  have hLcmPos_5 : ThetaEmbeddingBounds.ThetaJacobianIsFraction g M :=
    lcmPos_11 (hpresHcont
        (hbaseLogDistinct arithmeticAbelianHeights_30))
      hpresIrreducible isPrime_vanishingIdeal_universalThetaCone arithmeticAbelianHeights_39
      lamLamBound polynomialClosureMono hχ g M hM h4 hLcmPos_2 hLcmPos_4 hwc hgp
  have hLcmPos : ThetaJacobianIsCyclotomicFraction g M :=
    lcmPos_8 (fun g M => huniqSubfieldHuniq
      (matrixSupport (g := g) (M := M)) (subsetOfFinite g M) (hU g))
      g M hM hLcmPos_5
  have hnfImpl : ExistsThetaModelNormalizedAtConjugates g M hM :=
    lcmPos_14 hHdesc (aevalIdentityAeval_3 rangeIntermediateField)
      (hcoordHcoeff_2
        (notExistsNotNot lamLamBound arithmeticAbelianHeights_11)
        matrixElim_7 lamLamBound)
      (hconeInfinite hdescInProof_5) arithmeticAbelianHeights_39 fieldRangeSubfield
      coprimeIdentityMapOfInjective cardinalMkComplex hχ g M hM h4 hLcmPos ((hIcoMembership_2 g).2 M hM hDvdTransIdentity_10) hzjImpl
  have hbrImpl : NormalizedThetaModelIntegral g M hM (D g M) :=
    hbaseHform hsmulExteriorPower unfoldSmulSum
      existsBasisCoord arithmeticAbelianHeights_87 hconeReduceDIte coneDifferentiable
      differentiableOnUnivDifferentiable_2 hχ g M hM (D g M) h4 (lcmPos_18 g M (D g M) hD0 hden)
  exact ⟨hD0, hreflRingHom coprimeIdentityMapOfInjective equivOfBijective_4
    cIdentityOneIdentity equivReflApply g M hM (D g M)
    (fIdentityHconj coprimeIdentityMapOfInjective cardinalMkComplex g M hM
      ((hconj g).2 M hM hLc)) hnfImpl hbrImpl⟩

theorem arithmeticAbelianHeights_340 {L : ℕ → ℕ} {N : ℕ → ℕ → ℕ}
    (h : ArithmeticAbelianHeightsCondition_34 L N) : ArithmeticAbelianHeightsCondition_21 := fun g =>
  ⟨L g, (h g).1, fun M hM hd => ⟨N g M, ((h g).2 M hM hd).1, ((h g).2 M hM hd).2⟩⟩

end Arithmetic.AbelianHeights.ThetaEmbeddingBounds
