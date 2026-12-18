module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.MinConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def inlCastSucc_2 (R : ℕ) (i : Fin 3) : RadicalSystemVar R := Sum.inl (Fin.castSucc (Fin.castSucc i))

def subfieldInProof_50 (p : ℕ) [Fact p.Prime] (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : Option (Fin 3) => n) →ₐ[ResidueGeometry.PrimeFieldClosure p] idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : RadicalSystemVar R => n) :=
  aeval fun v => Option.elim v.1.1 ((subfieldInProof_19 p n R F (Sum.inl 0)).coeff v.1.2)
    fun i => X (⟨(inlCastSucc_2 R i, v.1.2), v.2⟩ : elimInr (fun _ : RadicalSystemVar R => n))

def weightDNoneTwo (d : ℕ) : Option (Fin 3) → ℝ := fun l => if l = some 2 ∨ l = none then (d : ℝ) else 1

def weightNone : Option (Fin 3) → ℝ := fun l => if l = none then 1 else 0

def weightNoneTwo : Option (Fin 3) → ℝ := fun l => if l = some 2 ∨ l = none then 1 else 0

def PrimeMvPolynomialCondition_62 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (pairDep n)) (E : ℝ),
    F.IsHomogeneous d → A ∈ submoduleDep_2 p (pairDep n) (ResidueGeometry.PrimeFieldClosure p) 1 E →
    A ∈ idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (pairDep n) n (wittVectorSubfield_2 p n F) t →
    ∃ Q ∈ submoduleDep_2 p (fun _ : Option (Fin 3) => n) (ResidueGeometry.PrimeFieldClosure p) (weightDNoneTwo d) E ⊓ submoduleDep_3 p (fun _ : Option (Fin 3) => n) (ResidueGeometry.PrimeFieldClosure p) weightNoneTwo t,
      subfieldInProof_50 p n R F Q = subfieldInProof_27 p n R A

def PrimeMvPolynomialCondition_50 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : Option (Fin 3) => n)) (E : ℝ),
    1 ≤ d → F.IsHomogeneous d → E ≤ k →
    Q ∈ submoduleDep_2 p (fun _ : Option (Fin 3) => n) (ResidueGeometry.PrimeFieldClosure p) (weightDNoneTwo d) E ⊓ submoduleDep_3 p (fun _ : Option (Fin 3) => n) (ResidueGeometry.PrimeFieldClosure p) weightNone 1 →
    subfieldInProof_50 p n R F Q ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_19 p n R F) * submoduleDep p (fun _ : RadicalSystemVar R => n) (ResidueGeometry.PrimeFieldClosure p) 1 k

def PrimeMvPolynomialCondition_63 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : Option (Fin 3) => n))
    (E lam s M : ℝ) (τ : RadicalSystemVar R → ℝ), 1 ≤ d → F.IsHomogeneous d → 0 ≤ lam → M ≤ d * (1 + s) →
    τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam → τ (Sum.inl 2) ≤ M * lam →
    Q ∈ submoduleDep_2 p (fun _ : Option (Fin 3) => n) (ResidueGeometry.PrimeFieldClosure p) (weightDNoneTwo d) E ⊓ submoduleDep_3 p (fun _ : Option (Fin 3) => n) (ResidueGeometry.PrimeFieldClosure p) weightNoneTwo t ⊓ submoduleDep_6 p (fun _ : Option (Fin 3) => n) (ResidueGeometry.PrimeFieldClosure p) weightNone 1 →
    subfieldInProof_50 p n R F Q ∈ submoduleDep p (fun _ : RadicalSystemVar R => n) (ResidueGeometry.PrimeFieldClosure p) 1 E ⊓
        submoduleDep p (fun _ : RadicalSystemVar R => n) (ResidueGeometry.PrimeFieldClosure p) τ (lam * ((1 + s) * E - ((t : ℝ) - 1) * ((1 + s) * d - M))) ⊓
        submoduleDep_3 p (fun _ : RadicalSystemVar R => n) (ResidueGeometry.PrimeFieldClosure p) (inlInProof_24 R) ((t : ℝ) - 1)

end Arithmetic.Roth
