import Mathlib
import P.ArtinLFunctions.ArtinHolomorphy.Coeff
import P.ArtinLFunctions.ArtinHolomorphy.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.LSeriesContinuation.DiscrIdentity
import P.ClassFieldTheory.LSeriesContinuation.NormBound3
import P.ClassFieldTheory.LSeriesContinuation.InfinitePlaceNormBound

namespace ClassFieldTheory.mvPolynomialMatrix

open NumberField

variable {K : Type*} [Field K] [NumberField K]

def transferCharacter (c : ClassFieldTheory.NumberFieldToFunIdealModulusData K) : ArtinLSeries.NumberFieldToFunIdealModulusData K where
  toFun := c.toFun
  modulus := c.modulus
  infinitePlaceIsReal := c.infinitePlaceIsReal
  hModulusNeBot := c.hModulusNeBot
  map_top := c.map_top
  map_mul := c.map_mul
  norm_le_one := c.norm_le_one
  eq_zero_iff := c.eq_zero_iff
  map_span := c.map_span

def deductionInProof_5 (c : ArtinLSeries.NumberFieldToFunIdealModulusData K) : ClassFieldTheory.NumberFieldToFunIdealModulusData K where
  toFun := c.toFun
  modulus := c.modulus
  infinitePlaceIsReal := c.infinitePlaceIsReal
  hModulusNeBot := c.hModulusNeBot
  map_top := c.map_top
  map_mul := c.map_mul
  norm_le_one := c.norm_le_one
  eq_zero_iff := c.eq_zero_iff
  map_span := c.map_span

theorem discrIdentity : ArtinLSeries.NumberFieldDifferentiableCondition_2 := ClassFieldTheory.discrIdentity

theorem normBoundInProof_14 : ArtinLSeries.NumberFieldDifferentiableCondition :=
  fun K _ _ c => ClassFieldTheory.normBoundInProof_14 K (deductionInProof_5 c)

theorem infinitePlaceNormBound : ArtinLSeries.NumberFieldIsGaloisCondition := by
  intro K L _ _ _ _ _ _ ψ
  obtain ⟨c, h1, h2⟩ := ClassFieldTheory.infinitePlaceNormBound K L ψ
  exact ⟨transferCharacter c, h1, h2⟩

end ClassFieldTheory.mvPolynomialMatrix
