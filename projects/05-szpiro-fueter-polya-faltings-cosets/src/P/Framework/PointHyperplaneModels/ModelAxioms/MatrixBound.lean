module

public import P.Framework.SubmoduleSystems.CAT0Geometry.ProdMkLeftHn

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.RadialMetricAction
variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {n n' m m' x y : X}

theorem ConePairingsCancelAt.elimBoxEq_2 (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (casesZero : ConePairingsCancelAt n n' x) (ny : ConePairingsCancelAt n n' y)
    (valuationBound : ConePairingsCancelAt m m' x) (my : ConePairingsCancelAt m m' y) (argumentInProof_447 : ConePairingsCancelAt m m' n) : (x ⊞₂ n) ⊞₂ (y ⊞₂ m) = (x ⊞₂ y) ⊞₂ (n ⊞₂ m) := by
  rw [← ConePairingsCancelAt.elimInProof hm (ConePairingsCancelAt.box hm valuationBound argumentInProof_447) my, boxMidIdentityEq (x ⊞₂ n), ← ConePairingsCancelAt.elimInProof hn ny casesZero, boxMidIdentityEq y,
    ConePairingsCancelAt.elimInProof hm (ConePairingsCancelAt.box hm valuationBound my) argumentInProof_447]

theorem ConePairingsCancelAt.hnEq (hn : n ⊞₂ n' = 0) (casesZero : ConePairingsCancelAt n n' x) (ny : ConePairingsCancelAt n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n') = x ⊞₂ y := by
  have hn' : n' ⊞₂ n = 0 := (boxMidIdentityEq _ _).trans hn
  rw [ConePairingsCancelAt.elimBoxEq_2 hn hn' casesZero ny casesZero.symm ny.symm (matrixIdentitySmul hn).symm, hn, boxEqTop]

theorem ConePairingsCancelAt.matrixBound_24 (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (casesZero : ConePairingsCancelAt n n' x) (ny : ConePairingsCancelAt n n' y)
    (nm : ConePairingsCancelAt n n' m) (valuationBound : ConePairingsCancelAt m m' x) (my : ConePairingsCancelAt m m' y) (argumentInProof_447 : ConePairingsCancelAt m m' n) :
    conePairing (x ⊞₂ n) (y ⊞₂ m) = conePairing x y + conePairing n y + (conePairing x m + conePairing n m) := by
  rw [ConePairingsCancelAt.matrixBound hm my (ConePairingsCancelAt.box hm valuationBound argumentInProof_447), matrixIdentity _ y, matrixIdentity _ m, ConePairingsCancelAt.matrixBound hn casesZero ny, ConePairingsCancelAt.matrixBound hn casesZero nm,
    matrixIdentity y, matrixIdentity y, matrixIdentity m, matrixIdentity m]

end ArithmeticProofFramework.RadialMetricAction
