module

public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.RadialMetricAction
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {n n' x y z : X} {𝒦 : Set X}

theorem ConePairingsCancelAt.addIdentity_462 (h : n ⊞₂ n' = 0) (hx : ConePairingsCancelAt n n' x) (hy : ConePairingsCancelAt n n' y) (a b : ℝ≥0) :
    (x ⊞₂ a • n) ⊞₂ (y ⊞₂ b • n) = (x ⊞₂ y) ⊞₂ (a + b) • n := by
  rw [ConePairingsCancelAt.elimBoxEq_2 (valueEqZero_12 h a) (valueEqZero_12 h b) (hx.stepCondition a) (hy.stepCondition a)
    (hx.stepCondition b) (hy.stepCondition b) (((matrixIdentitySmul h).smul a).stepCondition b), addIdentity_5]

theorem ConePairingsCancelAt.matrixIdentity_483 (h : n ⊞₂ n' = 0) (hx : ConePairingsCancelAt n n' x) (hz : ConePairingsCancelAt n n' z) (a : ℝ≥0) :
    conePairing z (x ⊞₂ a • n) = conePairing z x + a * conePairing z n := by
  rw [ConePairingsCancelAt.matrixBound (valueEqZero_12 h a) (hx.stepCondition a) (hz.stepCondition a), matrixIdentity_2]

theorem IsPairingAdditiveCone.shift (flat : IsPairingAdditiveCone 𝒦) (h : n ⊞₂ n' = 0) (comapBoundZeroLeOneLe : ∀ x ∈ 𝒦, ConePairingsCancelAt n n' x) :
    IsPairingAdditiveCone {y | ∃ x ∈ 𝒦, ∃ a : ℝ≥0, y = x ⊞₂ a • n} := by
  have existsIsUnitFactorial_2 := matrixIdentitySmul h
  have key : ∀ t s, ConePairingsCancelAt n n' t → ConePairingsCancelAt n n' s → ∀ a : ℝ≥0, conePairing t (s ⊞₂ a • n) = conePairing t s + a * conePairing t n :=
    fun t s ht hs a => ConePairingsCancelAt.matrixIdentity_483 h hs ht a
  refine ⟨⟨0, flat.zero, 0, by simp⟩, ?_, ?_, ?_⟩
  · rintro c _ ⟨x, hx, a, rfl⟩
    exact ⟨c • x, flat.smul c x hx, c * a, by rw [boxIdentity, mul_smul]⟩
  · rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩
    exact ⟨x ⊞₂ y, flat.box x hx y hy, a + b, ConePairingsCancelAt.addIdentity_462 h (comapBoundZeroLeOneLe x hx) (comapBoundZeroLeOneLe y hy) a b⟩
  · rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩ _ ⟨z, hz, c, rfl⟩
    have pxImpl := comapBoundZeroLeOneLe x hx
    have pyImpl := comapBoundZeroLeOneLe y hy
    have primrecGtEncode := comapBoundZeroLeOneLe z hz
    have hBoxIdentity_10 := ConePairingsCancelAt.box h pxImpl pyImpl
    have finrankEqSubmodule : ConePairingsCancelAt n n' (z ⊞₂ c • n) := ConePairingsCancelAt.box h primrecGtEncode (existsIsUnitFactorial_2.smul c)
    have e1 : conePairing (z ⊞₂ c • n) (x ⊞₂ y) = conePairing z x + conePairing z y + c * (conePairing n x + conePairing n y) := by
      rw [matrixIdentity, key _ _ hBoxIdentity_10 primrecGtEncode, matrixIdentity (x ⊞₂ y) z, flat.add x hx y hy z hz,
        matrixIdentity (x ⊞₂ y) n, ConePairingsCancelAt.matrixIdentity_15 h pxImpl pyImpl]
    have e2 : ∀ t, ConePairingsCancelAt n n' t → conePairing (z ⊞₂ c • n) t = conePairing z t + c * conePairing n t := by
      intro t pt
      rw [matrixIdentity, key _ _ pt primrecGtEncode, matrixIdentity t z, matrixIdentity t n]
    rw [ConePairingsCancelAt.addIdentity_462 h pxImpl pyImpl, key _ _ finrankEqSubmodule hBoxIdentity_10, key _ _ finrankEqSubmodule pxImpl, key _ _ finrankEqSubmodule pyImpl, e1, e2 x pxImpl, e2 y pyImpl,
      e2 n existsIsUnitFactorial_2]
    push_cast
    ring

end ArithmeticProofFramework.RadialMetricAction
