import P.ArtinLFunctions.GaloisRepresentations.ExtendedRiemannHypothesis
import P.ArtinLFunctions.BrauerInduction.HaveISubgroup2
import P.ArtinLFunctions.ArtinHolomorphy.Deduction
import P.ArtinLFunctions.GaloisRepresentations.ExistsIsEulerFactor
import P.GaloisGaussianGeometry.BaseGeometryExistence.GaloisPrimeEstimateInputs

namespace ArtinLSeries.RepresentationGalTheory

open NumberField IsDedekindDomain

theorem extendedRiemannHypothesis : NumberFieldDifferentiableCondition_3 :=
  extendedRiemannHypothesis_2 ClassFieldTheory.mvPolynomialMatrix.discrIdentity ZeroFreeHalfPlane.all_regularizedZeta_zeroFree_rightOfHalf

theorem cardGalHaveISubgroup : NumberFieldIsGaloisCondition_32 :=
  cardGal haveISubgroup ClassFieldTheory.mvPolynomialMatrix.normBoundInProof_14 ClassFieldTheory.mvPolynomialMatrix.discrIdentity ClassFieldTheory.mvPolynomialMatrix.infinitePlaceNormBound
    ZeroFreeHalfPlane.all_regularizedZeta_zeroFree_rightOfHalf

theorem heightOneSpectrumIsEulerFactor (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) :
    ∀ v : HeightOneSpectrum (𝓞 K), ∃ P : ℂ → ℂ, IsEulerFactor ρ v P :=
  fun v => GalIsDedekindDomainTheory.existsIsEulerFactor ρ v

end ArtinLSeries.RepresentationGalTheory
