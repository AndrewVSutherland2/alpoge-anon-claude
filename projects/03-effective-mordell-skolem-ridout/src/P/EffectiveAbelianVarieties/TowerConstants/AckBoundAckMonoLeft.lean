import P.EffectiveAbelianVarieties.TowerConstants.AckCondition2
import P.EffectiveAbelianVarieties.TowerConstants.ComputableAckBounded

namespace Arithmetic.AbelianHeights

open ExplicitAbelianVarieties

private theorem towerConstantsGtG : ComputableAckBounded id 0 fun g : ℕ => g :=
  .algebraMapIdentity .id fun _ => le_rfl

private theorem towerConstantsGtAdd {c : ℕ} (hc : c ≤ 99) : ComputableAckBounded id 1 fun g : ℕ => g + c :=
  towerConstantsGtG.add (.const hc)

private theorem towerConstantsGtPow {c : ℕ} (hc : c ≤ 99) : ComputableAckBounded id 1 fun g : ℕ => c ^ g :=
  (ComputableAckBounded.const hc).pow towerConstantsGtG

private theorem towerConstantsFactorial_2 : ComputableAckBounded id 3 factorialInProof :=
  show ComputableAckBounded id 3 fun g => 2 ^ (g + 4) * (g + 2).factorial from
    ((ComputableAckBounded.const (c := 2) (by decide)).pow (towerConstantsGtAdd (by decide))).mul
      (towerConstantsGtAdd (by decide)).instFactorialMax

private theorem towerConstantsGt_5 : ComputableAckBounded id 4 fun g => denseInProof g 2 :=
  show ComputableAckBounded id 4 fun g => (g + 1) * ((g + 1) * 2 ^ 2) ^ g from
    ((towerConstantsGtAdd (by decide)).mono (by decide)).mul
      (((towerConstantsGtAdd (by decide)).mul (.const (c := 2 ^ 2) (by decide))).pow
        (towerConstantsGtG.mono (by decide)))

private theorem towerConstantsGt_7 : ComputableAckBounded id 9 fun g => denseInProof_4 g 2 := by
  have e := towerConstantsGt_5
  have p : ComputableAckBounded id 5 fun g => (g + 2) ^ denseInProof g 2 :=
    ((towerConstantsGtAdd (by decide)).mono (by decide)).pow e
  have q : ComputableAckBounded id 2 fun g : ℕ => 2 ^ g * 2 ^ g :=
    (towerConstantsGtPow (by decide)).mul (towerConstantsGtPow (by decide))
  change ComputableAckBounded id 9 fun g => 2 ^ g * 2 ^ g * ((g + 2) ^ denseInProof g 2 *
    ((g + 2) ^ denseInProof g 2 + denseInProof g 2)) + denseInProof g 2
  exact ((q.mono (by decide)).mul ((p.mono (by decide)).mul (p.add (e.mono (by decide))))).add
    (e.mono (by decide))

private theorem towerConstantsFactorial_3 : ComputableAckBounded id 12 factorialInProof_6 :=
  show ComputableAckBounded id 12 fun g => 2 * ((4 ^ g + 1) * denseInProof_4 g 2).factorial from
    (ComputableAckBounded.const (by decide)).mul
      (((((towerConstantsGtPow (by decide)).add (.const (c := 1) (by decide))).mono (by decide)).mul
        towerConstantsGt_7).instFactorialMax)

private theorem towerConstantsFactorial : ComputableAckBounded id 13 factorialInProof_23 :=
  show ComputableAckBounded id 13 fun g => factorialInProof g * factorialInProof_6 g from
    (towerConstantsFactorial_2.mono (by decide)).mul towerConstantsFactorial_3

theorem ackBoundAckMonoLeft : FactorialAckCondition_3 := fun g =>
  (towerConstantsFactorial.ackBound_20 (by decide) g).trans (ack_mono_left _ (by decide))

end Arithmetic.AbelianHeights
