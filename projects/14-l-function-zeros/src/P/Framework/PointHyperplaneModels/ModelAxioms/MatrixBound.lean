module

public import P.Framework.SubmoduleSystems.CAT0Geometry.ProdMkLeftHn

@[expose] public section


open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.RadialMetricAction
variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {n n' m m' x y : X}

private theorem elimEqInProof_3 (hn : n ⊞₂ n' = 0) (casesZero : ConePairingsCancelAt n n' x) (ny : ConePairingsCancelAt n n' y) :
    x ⊞₂ n ⊞₂ y = x ⊞₂ y ⊞₂ n := by
  rw [boxMidIdentityEq (x ⊞₂ n) y, ← ConePairingsCancelAt.elimInProof hn ny casesZero, boxMidIdentityEq y x]

theorem ConePairingsCancelAt.elimBoxEq_2 (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (casesZero : ConePairingsCancelAt n n' x) (ny : ConePairingsCancelAt n n' y)
    (valuationBound : ConePairingsCancelAt m m' x) (my : ConePairingsCancelAt m m' y) (argumentInProof_447 : ConePairingsCancelAt m m' n) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ m) = (x ⊞₂ y) ⊞₂ (n ⊞₂ m) := by
  rw [← ConePairingsCancelAt.elimInProof hm (ConePairingsCancelAt.box hm valuationBound argumentInProof_447) my, elimEqInProof_3 hn casesZero ny,
    ConePairingsCancelAt.elimInProof hm (ConePairingsCancelAt.box hm valuationBound my) argumentInProof_447]

theorem ConePairingsCancelAt.hnEq (hn : n ⊞₂ n' = 0) (casesZero : ConePairingsCancelAt n n' x) (ny : ConePairingsCancelAt n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n') = x ⊞₂ y := by
  have hn' : n' ⊞₂ n = 0 := by rwa [boxMidIdentityEq]
  have existsIsUnitFactorial_2 : ConePairingsCancelAt n' n n := (matrixIdentitySmul hn).symm
  rw [← ConePairingsCancelAt.elimInProof hn' (ConePairingsCancelAt.box hn' casesZero.symm existsIsUnitFactorial_2) ny.symm, elimEqInProof_3 hn casesZero ny,
    ConePairingsCancelAt.equivEqZero hn (ConePairingsCancelAt.box hn casesZero ny)]

theorem ConePairingsCancelAt.matrixBound_24 (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (casesZero : ConePairingsCancelAt n n' x) (ny : ConePairingsCancelAt n n' y)
    (nm : ConePairingsCancelAt n n' m) (valuationBound : ConePairingsCancelAt m m' x) (my : ConePairingsCancelAt m m' y) (argumentInProof_447 : ConePairingsCancelAt m m' n) :
    conePairing (x ⊞₂ n) (y ⊞₂ m) = conePairing x y + conePairing n y + (conePairing x m + conePairing n m) := by
  rw [ConePairingsCancelAt.matrixBound hm my (ConePairingsCancelAt.box hm valuationBound argumentInProof_447), matrixIdentity (x ⊞₂ n) y, matrixIdentity (x ⊞₂ n) m,
    ConePairingsCancelAt.matrixBound hn casesZero ny, ConePairingsCancelAt.matrixBound hn casesZero nm, matrixIdentity y x, matrixIdentity y n, matrixIdentity m x, matrixIdentity m n]

end ArithmeticProofFramework.RadialMetricAction
