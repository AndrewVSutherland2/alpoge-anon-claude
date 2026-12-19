module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.GaussianGeometryIsDense
public import P.Framework.GaussianModelRealization.PartitionPaths.RenamedBlock
public import P.Framework.SubmoduleSystems.CAT0Geometry.RadialMetricAction
import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
import P.Framework.PrimePowerFiltrations.EquivariantRules.IsUniformEncoding
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.CommuteMvPolynomialCondition
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.ResidueGeometry.FiltrationSystems.Shift

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArtinLSeries.ProfileConeEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {Γ : Type}

private theorem valueEqZero_929 {B : RenamedBlock} {X : MixedSampleSpace → Γ} (hB : B.Is X) : entropyFiltration W X ⊞₂ B.smulNegCoordinateFiltration W = 0 := by
  rw [← RenamedBlock.Is.top (W := W) hB, boxMidIdentityEq]
  exact LevelLift.topEqZero B

theorem topSubring {B : RenamedBlock} {X : MixedSampleSpace → Γ} (hB : B.Is X) {y : W.M.F} (hy : IsFixedByStabilizer X y) :
    ConePairingsCancelAt (entropyFiltration W X) (B.smulNegCoordinateFiltration W) y := by
  have h := LevelLift.topInProof_4 (W := W) (LevelLift.subringInProof_29 hB hy)
  rwa [RenamedBlock.Is.top (W := W) hB] at h

theorem topLam {B : RenamedBlock} {X : MixedSampleSpace → Γ} (hB : B.Is X) {y : W.M.F} (hy : B.InvSmulStepsMemDisjointStepClosure W y) :
    ConePairingsCancelAt (entropyFiltration W X) (B.smulNegCoordinateFiltration W) y := by
  have h := (L2Filtration.IsOpposite.iffStepAddComm (RenamedBlock.topInProof (W := W) B)).1 (RenamedBlock.lamInProof_4 hy)
  rwa [RenamedBlock.Is.top (W := W) hB] at h

theorem addBound_48 {B : RenamedBlock} {X : MixedSampleSpace → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : ConePairingsCancelAt (entropyFiltration W X) (B.smulNegCoordinateFiltration W) α) (hβ : ConePairingsCancelAt (entropyFiltration W X) (B.smulNegCoordinateFiltration W) β) :
    ConePairingsCancelAt (entropyFiltration W X) (B.smulNegCoordinateFiltration W) (α ⊞₂ β) := by
  exact ConePairingsCancelAt.box (valueEqZero_929 hB) hα hβ

theorem matrixIdentity_502 {B : RenamedBlock} {X : MixedSampleSpace → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : ConePairingsCancelAt (entropyFiltration W X) (B.smulNegCoordinateFiltration W) α) (hβ : ConePairingsCancelAt (entropyFiltration W X) (B.smulNegCoordinateFiltration W) β) (t : ℝ≥0) :
    conePairing α (β ⊞₂ t • entropyFiltration W X) = conePairing α β + t * conePairing α (entropyFiltration W X) := by
  exact ConePairingsCancelAt.matrixIdentity_483 (valueEqZero_929 hB) hβ hα t

theorem distIdentity_124 {B : RenamedBlock} {X : MixedSampleSpace → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : ConePairingsCancelAt (entropyFiltration W X) (B.smulNegCoordinateFiltration W) α) (hβ : ConePairingsCancelAt (entropyFiltration W X) (B.smulNegCoordinateFiltration W) β) (t : ℝ≥0) :
    dist (α ⊞₂ t • entropyFiltration W X) (β ⊞₂ t • entropyFiltration W X) = dist α β := by
  exact ConePairingsCancelAt.distBound (valueEqZero_12 (valueEqZero_929 hB) t) (hα.stepCondition t) (hβ.stepCondition t)

end ArtinLSeries.ProfileConeEstimates
