import P.PureShimuraVarieties.ChebotarevInputs.ToExistentialExponent
import P.PureShimuraBounds.EffectiveWitnesses.SubalgebraCondition
import P.SiegelModularVarieties.PureShimuraAssembly.TopLie
import P.SiegelModularVarieties.ThetaValueFields.SubalgebraLeFinrank

namespace PureShimuraBounds.J
theorem toLexIdentity (h : DedekindZetaIsArithFrobAtTheory.AnalyticInputs) : PureShimuraProof.AllData := ⟨h.toExistentialExponent.zeroFreeStrip, h.toExistentialExponent.ch⟩
theorem mulIdentityNatAbs (h : DedekindZetaIsArithFrobAtTheory.AnalyticInputs) : X.SubringPderivGtCondition := fun _ b =>
  ⟨b, ⟨24, le_trans (by decide) b, h.ch⟩, 2, le_trans (by decide) b, fun k _ _ => SiegelModularVarieties.hPowIdentity_8.NormedFieldIsUltrametricDistTheory.P.logLeFinrank_2 k⟩
end PureShimuraBounds.J
