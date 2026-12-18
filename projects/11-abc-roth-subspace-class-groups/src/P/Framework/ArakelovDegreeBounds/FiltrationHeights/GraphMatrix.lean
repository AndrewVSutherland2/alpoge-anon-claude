module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.FromColsHS
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace RedDisjointEmptyLeftTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def graphMatrix {R : Type} [CommRing R] (t : Matrix κ ι R) : Matrix κ (ι ⊕ κ) R := fromCols t (-1)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem oneApplyEq (R : Type) [CommRing R] (t : Matrix κ ι ℤ) : intMatrixCast R (graphMatrix t) = graphMatrix (intMatrixCast R t) := by
  ext k (i | j) <;> simp [graphMatrix, one_apply]

section Graph
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (t : Matrix κ ι K) (Λ : M.Sub κ)

abbrev restrictedGraph : M.Sub (ι ⊕ κ) := (⊤ : M.Sub ι).directSum Λ ⊓ comap (graphMatrix t) ⊥

omit [DecidableEq ι] in
theorem comapIffInr {x : ι ⊕ κ → M.W} : x ∈ (restrictedGraph t Λ).1 ↔
    (fun k => x (.inr k)) ∈ Λ.1 ∧ arithmeticAction M.W t (fun i => x (.inl i)) = fun k => x (.inr k) := by
  simp only [iffIff, directSumIffInl, xMemSub, true_and, submoduleSystemIffArithmeticAction, subIff_3, graphMatrix, arithmeticActionIdentity_6, arithmeticActionIdentity_11, arithmeticActionEqEval,
    add_neg_eq_zero]

theorem fromColsEqComap : (restrictedGraph t Λ).map (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) = Λ.comap t := by
  refine aEqB fun y => ?_
  simp only [specIffTop, comapIffInr, submoduleSystemIffArithmeticAction, arithmeticActionIdentity_6, arithmeticActionEqEval, arithmeticActionEqZero, add_zero]
  constructor
  · rintro ⟨x, ⟨hx, e⟩, rfl⟩
    exact e ▸ hx
  · exact fun hy => ⟨Sum.elim y (arithmeticAction M.W t y), ⟨hy, rfl⟩, rfl⟩

theorem restrictedGraph_inf_ker_fst_eq_bot : restrictedGraph t Λ ⊓ comap (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) ⊥ = ⊥ := by
  refine le_bot_iff.1 fun x hx => subIff_3.2 ?_
  obtain ⟨hx, h₀⟩ := iffIff.1 hx
  rw [submoduleSystemIffArithmeticAction, subIff_3, arithmeticActionIdentity_6, arithmeticActionEqEval, arithmeticActionEqZero, add_zero] at h₀
  have h₁ := ((comapIffInr t Λ).1 hx).2
  rw [h₀, map_zero] at h₁
  funext j
  cases j with
  | inl i => exact congrFun h₀ i
  | inr k => exact (congrFun h₁ k).symm

theorem selIdentityLeRfl : FiniteMassSubmoduleSystem.rank (restrictedGraph t Λ) = FiniteMassSubmoduleSystem.rank (M := M) (Λ.comap t) := by
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)), fromColsEqComap, restrictedGraph_inf_ker_fst_eq_bot, FiniteMassSubmoduleSystem.rank_bot, add_zero]

omit [DecidableEq ι] in
theorem subEqTop_14 (h : (⊤ : M.Sub ι).map t = ⊤) : ((⊤ : M.Sub ι).directSum Λ).map (graphMatrix t) = ⊤ := by
  rw [graphMatrix, directSumIdentity, h, top_sup_eq]
end Graph

variable {A : ArithmeticGaussianGeometry} (t : Matrix κ ι ℤ) {Λ : A.M.Sub κ}

omit [DecidableEq ι] in
theorem topEqMatrix_4 (Λ : A.M.Sub κ) : restrictedKernel (graphMatrix t) (directSumSubspace ⊤ Λ) = restrictedGraph (intMatrixCast ℚ t) Λ := by
  rw [restrictedKernel, oneApplyEq]

theorem resRed_4 (d : ArakelovDegree A) (hΛ : A.IsStepGenerated Λ) (P : Nat.Primes) :
    FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((A.red P Λ).comap (intMatrixCast _ t)) - FiniteMassSubmoduleSystem.rank (M := A.M) (Λ.comap (intMatrixCast ℚ t)) ≤
      A.localImageDefect P (graphMatrix t) (directSumSubspace ⊤ Λ) := by
  obtain ⟨hle, hrel⟩ := A.map_red_le_and_rel_le P (graphMatrix t) (directSumSubspace ⊤ Λ)
  have image := ENNReal.toReal_mono (matrixDistinct P (d.summable (graphMatrix t) _ (submoduleSystemDirectSumSubmodules subInProof_24 hΛ))) hrel
  have below := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ (graphMatrix t)) (directSumSubspace (⊤ : A.M.Sub ι) Λ)
  have above := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast (AlgebraicClosureZMod P) (graphMatrix t)) (A.red P (directSumSubspace (⊤ : A.M.Sub ι) Λ))
  rw [FiniteMassSubmoduleSystem.relEqSub hle, A.rank_red, ← toRealIdentity] at image
  rw [A.rank_red] at above
  rw [← selIdentityLeRfl, ← selIdentityLeRfl, restrictedGraph, restrictedGraph, ← oneApplyEq, ← oneApplyEq, ← redEqTop P, ← A.red_directSum]
  linarith

variable (d : ArakelovDegree A) (ν : CharZeroInjectiveCondition A)

theorem topLeComap (hΛ : A.IsStepGenerated Λ) : d.degSupp ν (restrictedKernel (graphMatrix t) (directSumSubspace ⊤ Λ)) ≤
    d.degSupp ν (Λ.comap (intMatrixCast ℚ t) : A.M.Sub ι) + lamBinEntropy (Fintype.card ι + Fintype.card κ) := by
  have hK := subSubmoduleSystem (graphMatrix t) (submoduleSystemDirectSumSubmodules subInProof_24 hΛ)
  have cast : intMatrixCast ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
    ext i (j | j) <;> simp [one_apply]
  have integralIdentity := d.evalDistinctLeIntegralIdentity ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅ (Finset.disjoint_empty_left _)
  have cut := d.matrixLeCard hK
  rw [← cast, d.integralIdentityIdentity_4 hK] at cut
  rw [topEqMatrix_4] at integralIdentity cut ⊢
  rw [restrictedKernel, rationalImage, cast, restrictedGraph_inf_ker_fst_eq_bot, fromColsEqComap, d.subEqZero_9, Finset.sum_empty] at integralIdentity
  linarith

def powLeAdd (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 3 * lamBinEntropy (m + 2 * n)

theorem le_degSupp_comap (hΛ : A.IsStepGenerated Λ) {N : ℝ} (hN : 1 ≤ N) (ht : StepLogCondition_2 (intMatrixCast ℚ t) N) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp) :
    d.degSupp ν Λ - d.degSupp ν (rationalImage (graphMatrix t) (directSumSubspace ⊤ Λ)) + ∑ ℓ ∈ s, Real.log ℓ * A.localImageDefect ℓ (graphMatrix t) (directSumSubspace ⊤ Λ) -
      powLeAdd (Fintype.card ι) (Fintype.card κ) N ≤ d.degSupp ν (Λ.comap (intMatrixCast ℚ t) : A.M.Sub ι) := by
  have hS : A.IsStepGenerated (directSumSubspace (⊤ : A.M.Sub ι) Λ) := submoduleSystemDirectSumSubmodules subInProof_24 hΛ
  have norm : StepLogCondition_2 (intMatrixCast ℚ (graphMatrix t)) N := by
    rintro k (i | j)
    · simpa [graphMatrix] using ht k i
    · by_cases h : k = j
      · simpa [graphMatrix, h] using hN
      · simpa [graphMatrix, h] using zero_le_one.trans hN
  have integralIdentity := d.evalDistinctLeIntegralIdentity ν (graphMatrix t) hS s hs
  have law := d.logCardLe hS (zero_lt_one.trans_le hN) norm
  have cut := topLeComap t d ν hΛ
  have rank : FiniteMassSubmoduleSystem.rank (rationalImage (graphMatrix t) (directSumSubspace ⊤ Λ)) ≤ Fintype.card κ :=
    (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe le_top).trans_eq (by rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)
  have mono : lamBinEntropy (Fintype.card ι + Fintype.card κ) ≤ lamBinEntropy (Fintype.card ι + 2 * Fintype.card κ) := monotoneInProof_4 (by omega)
  rw [d.integralIdentityIdentity_4 hS, Fintype.card_sum, add_assoc, ← two_mul] at law
  rw [d.addIdentity_140 ν subInProof_24 hΛ, d.subEqZero_11, zero_add] at integralIdentity
  rw [powLeAdd]
  linarith

end RedDisjointEmptyLeftTheory
end ArithmeticProofFramework
