import P.SiegelModularVarieties.PureShimuraAssembly.TopLie

theorem PureShimuraProof.elimInProof_109 (h : DedekindZetaIsArithFrobAtTheory_2.AnalyticInputs) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.ContainsSpecialLinearCondition S := PureShimuraProof.topSubgroupTop ⟨h.zeroFreeStrip, h.ch⟩ S
theorem PureShimuraProof.evalMemMul (h : DedekindZetaIsArithFrobAtTheory_2.AnalyticInputs) : ∃ S, PureShimura.ContainsSpecialLinearCondition S :=
  Nonempty.elim (PureShimuraProof.subgroupSubalgebraSubring ⟨h.zeroFreeStrip, h.ch⟩) fun S => ⟨S, PureShimuraProof.elimInProof_109 h S⟩
