import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.QuotientCarrier

namespace ClassFieldTheory

namespace ArtinReciprocity

namespace AlgebraMapCondition_5

open NumberField NumberField.InfinitePlace Filter Topology

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] (m : Ideal (𝓞 K))

def trivialClassPrimes : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
  {v | IsCoprime v.asIdeal m ∧ IdealIsCoprimeCondition K M m v.asIdeal ⊤}

def relNormPrimes : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
  {v | IsCoprime v.asIdeal m ∧ ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Ideal.relNorm (𝓞 K) Q = v.asIdeal}

end AlgebraMapCondition_5

end ArtinReciprocity

end ClassFieldTheory
