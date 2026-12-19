module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction

theorem RadialMetricAction.existsEvalIffHy {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {J : Type*} {x x' : J → X}
    (argumentInProof_516 : ∀ j, x j ⊞₂ x' j = 0) (par : ∀ i j, ConePairingsCancelAt (x i) (x' i) (x j) ∧ ConePairingsCancelAt (x i) (x' i) (x' j)) :
    ∃ 𝒦 : Set X, IsPairingAdditiveCone 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, ConePairingsCancelAt (x j) (x' j) y := by
  let P : X → Prop := fun z => ∀ j, ConePairingsCancelAt (x j) (x' j) z
  refine ⟨{y | ∃ y', y ⊞₂ y' = 0 ∧ P y ∧ P y' ∧ ∀ z, P z → ConePairingsCancelAt y y' z}, ⟨?_, ?_, ?_, ?_⟩, fun j => ⟨?_, ?_⟩, ?_⟩
  · exact ⟨0, boxEqTop 0, fun j => evalIff_2 _ _, fun j => evalIff_2 _ _, fun z _ => by simp [ConePairingsCancelAt]⟩
  · rintro a y ⟨y', h, hy, hy', hz⟩
    exact ⟨a • y', valueEqZero_12 h a, fun j => (hy j).smul a, fun j => (hy' j).smul a, fun z h => (hz z h).stepCondition a⟩
  · rintro y ⟨y', h, hy, hy', hz⟩ w ⟨w', k, hw, hw', mulLeCast⟩
    obtain ⟨h₁, h₂⟩ := matrixIdentityHnEq k h (mulLeCast y hy) (mulLeCast y' hy')
    exact ⟨y' ⊞₂ w', h₁, fun j => ConePairingsCancelAt.box (argumentInProof_516 j) (hy j) (hw j), fun j => ConePairingsCancelAt.box (argumentInProof_516 j) (hy' j) (hw' j),
      fun z h => h₂ z (mulLeCast z h) (hz z h)⟩
  · rintro y ⟨-, -, hy, -⟩ w ⟨-, -, hw, -⟩ z ⟨z', h, -, -, hz⟩
    exact ConePairingsCancelAt.matrixIdentity_15 h (hz y hy) (hz w hw)
  · exact ⟨x' j, argumentInProof_516 j, fun i => (par i j).1, fun i => (par i j).2, fun z h => h j⟩
  · exact ⟨x j, (boxMidIdentityEq _ _).trans (argumentInProof_516 j), fun i => (par i j).2, fun i => (par i j).1, fun z h => (h j).symm⟩
  · rintro j y ⟨-, -, hy, -⟩
    exact hy j

theorem L2Filtration.TopComapBoundConstData.existsTopComapBound {L : Type*} [CompleteRankLattice L] {J : Type} {x x' : J → L2Filtration L} (h : L2Filtration.TopComapBoundConstData x x') :
    ∃ 𝒦 : Set (L2Filtration L), IsPairingAdditiveCone 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, L2Filtration.PairingsCancelOnSteps (x j) (x' j) y := by
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := RadialMetricAction.existsEvalIffHy (x := x) (x' := x') h.topInProof fun i j =>
    ⟨((h.topInProof i).sEqStep _).1 (h.comapBound i j).1, ((h.topInProof i).sEqStep _).1 (h.comapBound i j).2⟩
  exact ⟨𝒦, h₁, h₂, fun j y hy => ((h.topInProof j).sEqStep y).2 (h₃ j y hy)⟩

end ArithmeticProofFramework
