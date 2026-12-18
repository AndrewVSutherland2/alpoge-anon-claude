import P.NumberFieldHouses.GaussianGeometryEstimates.SupportMonomialBelowCondition

namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.Box

theorem sumRed (sum : SupportMonomialLocalBoxSumDefect) (red : SupportMonomialBelowCondition) : LogPrimesLogCondition :=
  fun A y z R hR argumentInProof_444 subringInProof_8 hy hz => ⟨sum A y z R hR argumentInProof_444 subringInProof_8 hy hz, (red A y z R hR argumentInProof_444 subringInProof_8 hy hz).1,
    (red A y z R hR argumentInProof_444 subringInProof_8 hy hz).2⟩

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.Box
