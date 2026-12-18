import P.PureShimuraVarieties.ChebotarevInputs.LtOfLeOfNeSubAddCancel
import P.PureShimuraVarieties.ChebotarevInputs.PowBound
import P.IntegralShimuraModels.MaximalSpecialFiniteness.AllData

theorem MixedShimura.RelationTransGenCondition.zilberPink_pure_and_mixed : DedekindZetaIsArithFrobAtTheory_2.KeepCondition → (PureShimura.ZilberPink ∧ PureShimura.CardDimCondition ∧ PureShimura.SpecialSubvarietyFacts ∧ PureShimura.MatrixHcritCondition) ∧
    MixedShimura.ZilberPink ∧ MixedShimura.SubgroupPtsCondition ∧ MixedShimura.CardDimCondition ∧ MixedShimura.SubgroupPtsCondition_4 := fun h =>
  ⟨⟨PureShimuraProof.t3Impl h, MaximalSpecialFiniteness.spanIff h, PureShimuraProof.powBoundInProof_10 h⟩, MixedShimura.RelationTransGenCondition.ltOfLeOfNeSubAddCancel h⟩
