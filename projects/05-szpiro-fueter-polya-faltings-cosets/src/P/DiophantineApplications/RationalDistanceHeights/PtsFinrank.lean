module
public import P.DiophantineApplications.RationalDistanceHeights.CorollariesCondition

@[expose] public section

namespace Corollaries.RationalDistanceHeights

open Module Polynomial

private noncomputable def degreeLTInProof_2 {K : Type} [Field K] {M : ℕ} (n : ℕ)
    (argumentInProof_498 : Fin M → K × K) :
    (degreeLT K (n + 1) × degreeLT K (n + 1)) →ₗ[K] Fin M → K :=
  LinearMap.pi fun i ↦
    (argumentInProof_498 i).1 • (leval (argumentInProof_498 i).2 ∘ₗ (degreeLT K (n + 1)).subtype ∘ₗ LinearMap.fst K _ _) +
      leval (argumentInProof_498 i).2 ∘ₗ (degreeLT K (n + 1)).subtype ∘ₗ LinearMap.snd K _ _

private lemma degreeLTEqPts {K : Type} [Field K] {M : ℕ} (n : ℕ) (argumentInProof_498 : Fin M → K × K)
    (AB : degreeLT K (n + 1) × degreeLT K (n + 1)) (i : Fin M) :
    degreeLTInProof_2 n argumentInProof_498 AB i = evalInProof_4 AB.1 AB.2 (argumentInProof_498 i).1 (argumentInProof_498 i).2 := by
  simp [degreeLTInProof_2, evalInProof_4, leval]

private lemma natDegreeLeP {K : Type} [Field K] {n : ℕ} {A : K[X]}
    (hA : A ∈ degreeLT K (n + 1)) : A.natDegree ≤ n := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE] at hA
  exact natDegree_le_of_degree_le hA

theorem ptsFinrank : PtsNatDegreeCondition := by
  intro K _ M n argumentInProof_498 hM
  have hdim : finrank K (Fin M → K) <
      finrank K (degreeLT K (n + 1) × degreeLT K (n + 1)) := by
    rw [finrank_fin_fun, finrank_eq_card_basis (degreeLT.basisProd K (n + 1) (n + 1)),
      Fintype.card_fin]
    lia
  obtain ⟨⟨A, B⟩, hkerImpl, hNeInProof⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot ((degreeLTInProof_2 n argumentInProof_498).ker_ne_bot_of_finrank_lt hdim)
  refine ⟨A, B, ?_, natDegreeLeP A.2,
    natDegreeLeP B.2, fun i ↦ ?_⟩
  · by_contra! h
    exact hNeInProof (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
  · rw [← degreeLTEqPts n argumentInProof_498 (A, B) i, LinearMap.mem_ker.1 hkerImpl, Pi.zero_apply]

end Corollaries.RationalDistanceHeights
