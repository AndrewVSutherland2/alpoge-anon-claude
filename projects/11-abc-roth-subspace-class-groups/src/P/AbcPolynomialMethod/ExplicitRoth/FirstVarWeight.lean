import P.AbcPolynomialMethod.ExplicitRoth.PairDep

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def firstVarWeight : Fin 2 → ℝ := fun l => if l = 0 then 1 else 0

def exponentsOfDegree (p n : ℕ) (e : ℝ) : Set (ProjectiveVarietiesCondition (pairDep n)) := {a | asIdealEqP p 1 a = e}

def monomialsDegEqFstLt (p n : ℕ) (e ν : ℝ) : Set (ProjectiveVarietiesCondition (pairDep n)) := {a | asIdealEqP p 1 a = e ∧ asIdealEqP p firstVarWeight a < ν}

def PrimeWittVectorCondition_22 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (ResidueGeometry.PrimeFieldClosure p)),
      (α.coeff 0 ≠ 0 ∨ β.coeff 0 ≠ 0) →
    ∃ σ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (pairDep n) →ₐ[ResidueGeometry.PrimeFieldClosure p] idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (pairDep n),
        Function.Injective σ ∧
      (∀ (γ : ℝ) (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (pairDep n)), Q ∈ submoduleDep_2 p (pairDep n) (ResidueGeometry.PrimeFieldClosure p) 1 γ →
        σ Q ∈ submoduleDep_2 p (pairDep n) (ResidueGeometry.PrimeFieldClosure p) 1 γ) ∧
      ∀ (t : ℝ) (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (pairDep n)),
        Q ∈ idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (pairDep n) n (aevalIdentity p (pairDep n) (ResidueGeometry.PrimeFieldClosure p) 0) t →
        σ Q ∈ idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (pairDep n) n (wittVectorSubfield p n α β) t

def PrimeRangeCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d e ν : ℕ), 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * rangeInProof_8 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 →
    d * (monomialsDegEqFstLt p n e ν).ncard < (exponentsOfDegree p n e).ncard

end ExplicitBounds.RothTheorem
