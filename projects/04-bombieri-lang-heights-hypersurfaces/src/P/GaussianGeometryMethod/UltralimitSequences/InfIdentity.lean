module

public import P.GaussianGeometryMethod.UltralimitSequences.UpdateIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.AsymptoticsUpdateTheory

open ConeActMulActionDepthData

variable {R : UltrafilterFilterAtTopUniformOnData} {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntVariableSeq} {z : σ → ℕ → ℝ} {α γ : σ} {u : ℕ → ℕ}

theorem subfieldGt_3 (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ) {L Y : IntVariableSeq} (hL : ∀ i, Loc (L i)) (hY : ∀ i, Loc (Y i))
    {p q : ℝ} (h : R.subfieldInProof_2 (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Y) fun δ : TopGoodCutEqnData α γ => Z δ))
      (Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ => R.scaledUltralimit (z δ)))) :
    R.subfieldInProof_2 (Function.update (Function.update Z γ Y) α L)
      (Function.update (Function.update (fun δ => R.scaledUltralimit (z δ)) γ q) α p) := by
  rw [← elimEqUpdate hNeInProof, ← elimEqUpdate hNeInProof]
  refine h.comp ?_ _
  rintro (_ | _ | δ)
  exacts [hL, hY, hZImpl.1 δ]

theorem finIdentity_4 (hn : 0 < R.n) (h : (valuationSubringInProof.fin u).SubringLamCondition R) (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ)
    (hP : R.IsCMCondition (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : TopGoodCutEqnData α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : SubMembershipCondition (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.fin u) (W.K (Function.update Z α (Z α + castNatSeq u • Z γ)) w) = W.ν (.fin u) (W.K Z w) := by
  obtain ⟨hdt, heightLeFinrank, -, hIntermediateFieldMembership⟩ := hP.logIdentity_32
  have hL := hP.addGtLog_3 ()
  have argumentInProof_464 := (FamImpl.famInProof_2 hZImpl).mvPolynomialDvdAeval hNeInProof (β := 1) (χ := castNatSeq u) (UltrafilterFilterAtTopUniformOnData.cGt 1) (by simp)
    ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at argumentInProof_464
  refine updateIdentity_9 W hn h hP.depth hZImpl hNeInProof (hP.idealQuotient.mono fun _ h => h.ge) heightLeFinrank hdt hw hL hIntermediateFieldMembership (hZImpl.addGtLog γ) rfl
    (by rw [Function.update_eq_self]; rfl) argumentInProof_464.2 ?_ rfl
  have un := subfieldGt_3 hZImpl hNeInProof (hL.1 ()) (hZImpl.1 γ) hP.subfieldGtElim
  rwa [Function.update_eq_self] at un

theorem infIdentity_3 (hn : 0 < R.n) (h : (valuationSubringInProof.inf u).SubringLamCondition R) (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ)
    (hP : R.IsCMCondition (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : TopGoodCutEqnData α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : SubMembershipCondition (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.inf u) (W.K (Function.update Z α (castNatSeq u • Z α + Z γ)) w) = W.ν (.inf u) (W.K Z w) := by
  obtain ⟨hdt, heightLeFinrank, hIntermediateFieldMembership, -⟩ := hP.logIdentity_32
  have hL := hP.addGtLog_2 ()
  have argumentInProof_464 : FamImpl R (Function.update (Function.update Z γ (Z α)) α (castNatSeq u • Z α + Z γ)) := by
    have mvPolynomialInProof_342 := ((FamImpl.famInProof_2 hZImpl).comp (Equiv.swap α γ).toEmbedding).mvPolynomialDvdAeval hNeInProof (β := 1) (χ := castNatSeq u)
      (UltrafilterFilterAtTopUniformOnData.cGt 1) (by simp) ⟨_, by simpa [add_comm] using hL⟩
    convert mvPolynomialInProof_342 using 1
    funext δ
    by_cases h₁ : δ = α
    · simp [h₁, add_comm]
    · by_cases h₂ : δ = γ
      · simp [h₂, hNeInProof.symm]
      · simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne]
  refine updateIdentity_9 W hn h hP.depth hZImpl hNeInProof (hP.idealQuotient.mono fun _ h => h.ge) heightLeFinrank hdt hw hL hIntermediateFieldMembership (hZImpl.addGtLog α) heightLeFinrank
    rfl argumentInProof_464.2 (subfieldGt_3 hZImpl hNeInProof (hL.1 ()) (hZImpl.1 α) hP.subfieldGtElim_3) ?_
  have argumentInProof_489 := W.updateIdentity_2 _ γ α (-castNatSeq u) 1 w hNeInProof.symm argumentInProof_464.1 argumentInProof_464.2 h.2.1.neg (UltrafilterFilterAtTopUniformOnData.cGt 1)
    (h.1.mono fun i (hi : 2 ≤ u i) => by simp; omega) ⟨_, by simpa [hNeInProof.symm] using hZImpl.addGtLog γ⟩ fun l => (hw l).1
  refine Eq.trans (congrArg (W.K · w) ?_) argumentInProof_489
  rw [Function.update_comm hNeInProof, Function.update_idem]
  simp [hNeInProof.symm, valuationSubringInProof.natDegreeIdentity]

end ArithmeticProofFramework.Ultralimits.AsymptoticsUpdateTheory
