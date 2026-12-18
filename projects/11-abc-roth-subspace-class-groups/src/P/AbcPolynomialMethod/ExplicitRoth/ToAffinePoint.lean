import P.AbcPolynomialMethod.ExplicitRoth.FirstVarWeight
import P.AbcPolynomialMethod.ExplicitRoth.WittCoordWeight

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem finrankEqNcard {K : Type} [Field K] {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)

def toAffinePoint_32 (n : ℕ) (u : elimInr (fun _ : Unit => n)) : elimInr (pairDep n) := ⟨(0, u.1.2), u.2⟩

theorem injectiveInProof_148 (n : ℕ) : Function.Injective (toAffinePoint_32 n) := by
  rintro ⟨⟨⟨⟩, j⟩, hj⟩ ⟨⟨⟨⟩, j'⟩, hj'⟩ h
  have : j = j' := congrArg (fun v : elimInr (pairDep n) => v.1.2) h
  subst this
  rfl

theorem aevalIdentityIdentity_91 {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K]
    (u : elimInr (fun _ : Unit => n)) :
    (aevalIdentity p (pairDep n) K 0).coeff u.1.2 = X (toAffinePoint_32 n u) := by
  show (if h : u.1.2 < n then (X ⟨(0, u.1.2), h⟩ : idealMvPowerSeries K (pairDep n)) else 0) = _
  exact dif_pos u.2

theorem monomialMemIdealDep {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K] {t : ℝ}
    (a : ProjectiveVarietiesCondition (pairDep n)) (ha : t ≤ asIdealEqP p firstVarWeight a) :
    monomial a (1 : K) ∈ idealDep_2 p K (pairDep n) n (aevalIdentity p (pairDep n) K 0) t := by
  classical
  set b : ProjectiveVarietiesCondition (fun _ : Unit => n) :=
    Finsupp.comapDomain (toAffinePoint_32 n) a (fun _ _ _ _ h => injectiveInProof_148 n h) with hBEqMatrix
  set m : ProjectiveVarietiesCondition (pairDep n) := Finsupp.mapDomain (toAffinePoint_32 n) b with hMEqAdd
  have hm : ∀ u, m (toAffinePoint_32 n u) = a (toAffinePoint_32 n u) := fun u => by
    rw [hMEqAdd]
    have h1 : Finsupp.mapDomain (toAffinePoint_32 n) b (toAffinePoint_32 n u) = b u :=
        Finsupp.mapDomain_apply_of_injective (injectiveInProof_148 n) b u
    rw [h1, hBEqMatrix]
    rfl
  have hrange : ∀ v : elimInr (pairDep n), v.1.1 = 0 → ∃ u, toAffinePoint_32 n u = v := fun v hvImpl =>
    ⟨⟨((), v.1.2), v.2⟩, Subtype.ext (Prod.ext hvImpl.symm rfl)⟩
  have hle : m ≤ a := by
    intro v
    by_cases hvImpl : v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v hvImpl
      exact (hm u).le
    · have h0 : Finsupp.mapDomain (toAffinePoint_32 n) b v = 0 := Finsupp.mapDomain_notin_range b v (by
        rintro ⟨u, rfl⟩
        exact hvImpl rfl)
      rw [hMEqAdd, h0]
      exact Nat.zero_le _
  have hArithmeticRothIdentity_5 : asIdealEqP p firstVarWeight m = asIdealEqP p 1 b := by
    rw [hMEqAdd]
    simp only [asIdealEqP, Finsupp.weight_apply]
    exact (Finsupp.sum_mapDomain_index
        (h := fun (i : elimInr (pairDep n)) (c : ℕ) => c • (firstVarWeight i.1.1 * natDegreeBound p i))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans
      (Finsupp.sum_congr fun u _ => by simp [firstVarWeight, toAffinePoint_32, natDegreeBound, pairDep])
  have hArithmeticRothIdentity_2 : asIdealEqP p firstVarWeight (a - m) = 0 := by
    simp only [asIdealEqP, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hvImpl : v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v hvImpl
      simp [hm u]
    · simp [firstVarWeight, hvImpl]
  have hb : t ≤ asIdealEqP p 1 b := by
    have haddImpl : asIdealEqP p firstVarWeight ((a - m) + m) = asIdealEqP p firstVarWeight (a - m) + asIdealEqP p firstVarWeight m := by
      simp only [asIdealEqP, map_add]
    rw [tsub_add_cancel_of_le hle] at haddImpl
    linarith
  have hgen : monomial m (1 : K) ∈ idealDep_2 p K (pairDep n) n (aevalIdentity p (pairDep n) K 0) t := by
    apply Ideal.subset_span
    rw [SetLike.mem_coe, Submodule.mem_map]
    refine ⟨monomial b 1, ?_, ?_⟩
    · rw [submoduleDep_3, mem_restrictSupport_iff, support_monomial, if_neg one_ne_zero]
      simpa using hb
    · rw [AlgHom.toLinearMap_apply, ev, aeval_monomial, map_one, one_mul, hMEqAdd, monomial_eq, C_1,
        one_mul,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      exact Finsupp.prod_congr fun u _ => congrArg (· ^ b u) (aevalIdentityIdentity_91 u)
  have h := Ideal.mul_mem_left _ (monomial (a - m) (1 : K)) hgen
  rwa [monomial_mul, mul_one, tsub_add_cancel_of_le hle] at h

theorem qMemIdealDep_3 {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K] {t : ℝ}
    (Q : idealMvPowerSeries K (pairDep n)) (hQ : ∀ a ∈ Q.support, t ≤ asIdealEqP p firstVarWeight a) :
    Q ∈ idealDep_2 p K (pairDep n) n (aevalIdentity p (pairDep n) K 0) t := by
  rw [Q.as_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  have h := Ideal.mul_mem_left _ (C (Q.coeff a))
      (monomialMemIdealDep (K := K) a (hQ a ha))
  rwa [C_mul_monomial, mul_one] at h

theorem qNeSubmoduleDep {p : ℕ} [Fact p.Prime] {n d e ν : ℕ} {K : Type} [Field K]
    (σ : Fin d → idealMvPowerSeries K (pairDep n) →ₐ[K] idealMvPowerSeries K (pairDep n)) (l : Fin d → WittVector p (idealMvPowerSeries K (pairDep n)))
    (hinj : ∀ i, Function.Injective (σ i))
    (hdegImpl : ∀ i (Q : idealMvPowerSeries K (pairDep n)), Q ∈ submoduleDep_2 p (pairDep n) K 1 e → σ i Q ∈ submoduleDep_2 p (pairDep n) K 1 e)
    (hpowImpl : ∀ i (Q : idealMvPowerSeries K (pairDep n)), Q ∈ idealDep_2 p K (pairDep n) n (aevalIdentity p (pairDep n) K 0) ν →
      σ i Q ∈ idealDep_2 p K (pairDep n) n (l i) ν)
    (h : d * (monomialsDegEqFstLt p n e ν).ncard < (exponentsOfDegree p n e).ncard) :
    ∃ Q : idealMvPowerSeries K (pairDep n), Q ≠ 0 ∧ Q ∈ submoduleDep_2 p (pairDep n) K 1 e ∧ ∀ i, Q ∈ idealDep_2 p K (pairDep n) n
        (l i) ν := by
  classical
  have hfin : (exponentsOfDegree p n e).Finite := Set.finite_of_ncard_pos (by omega)
  haveI : Finite ↥(exponentsOfDegree p n e) := hfin.to_subtype
  haveI : FiniteDimensional K ↥(submoduleDep_2 p (pairDep n) K 1 e) :=
    Module.Finite.of_basis (basisRestrictSupport K (exponentsOfDegree p n e))
  have hWr : Module.finrank K ↥(submoduleDep_2 p (pairDep n) K 1 e) = (exponentsOfDegree p n e).ncard :=
    finrankEqNcard (exponentsOfDegree p n e)
  have hcard : (exponentsOfDegree p n e \ monomialsDegEqFstLt p n e ν).ncard + (monomialsDegEqFstLt p n e ν).ncard =
      (exponentsOfDegree p n e).ncard :=
    Set.ncard_diff_add_ncard_of_subset (fun a ha => ha.1) hfin
  have hMem_31 : restrictSupport K (exponentsOfDegree p n e \ monomialsDegEqFstLt p n e ν) ≤ submoduleDep_2 p (pairDep n) K 1 e := by
    intro Q hQ
    have hs : (↑Q.support : Set (ProjectiveVarietiesCondition (pairDep n))) ⊆ exponentsOfDegree p n e \ monomialsDegEqFstLt p n e ν := hQ
    exact (show (↑Q.support : Set (ProjectiveVarietiesCondition (pairDep n))) ⊆ exponentsOfDegree p n e from hs.trans fun a ha => ha.1)
  let U : Fin d → Submodule K (idealMvPowerSeries K (pairDep n)) := fun i =>
    (restrictSupport K (exponentsOfDegree p n e \ monomialsDegEqFstLt p n e ν)).map (σ i).toLinearMap
  have hUW : ∀ i, U i ≤ submoduleDep_2 p (pairDep n) K 1 e := by
    rintro i _ ⟨Q, hQ, rfl⟩
    exact hdegImpl i Q (hMem_31 hQ)
  have unitInProof_4 : ∀ i, Module.finrank K ↥(U i) = (exponentsOfDegree p n e \ monomialsDegEqFstLt p n e ν).ncard := fun i =>
    (Submodule.equivMapOfInjective _ (hinj i) _).finrank_eq.symm.trans (finrankEqNcard _)
  have hIdealDepEqBy_2 : ∀ i, ∀ Q ∈ U i, Q ∈ idealDep_2 p K (pairDep n) n (l i) ν := by
    rintro i _ ⟨Q, hQ, rfl⟩
    refine hpowImpl i Q (qMemIdealDep_3 Q fun a ha => ?_)
    have hs : (↑Q.support : Set (ProjectiveVarietiesCondition (pairDep n))) ⊆ exponentsOfDegree p n e \ monomialsDegEqFstLt p n e ν := hQ
    have ha' := hs (Finset.mem_coe.mpr ha)
    exact not_lt.mp fun hlt => ha'.2 ⟨ha'.1, hlt⟩
  have key : ∀ s : Finset (Fin d), Module.finrank K ↥(submoduleDep_2 p (pairDep n) K 1 e) ≤
      Module.finrank K ↥(submoduleDep_2 p (pairDep n) K 1 e ⊓ ⨅ i ∈ s, U i) + s.card *
          (monomialsDegEqFstLt p n e ν).ncard := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · have h0 : submoduleDep_2 p (pairDep n) K 1 e ⊓ ⨅ i ∈ (∅ : Finset (Fin d)), U i = submoduleDep_2 p (pairDep n) K 1 e :=
        by simp
      rw [h0, Finset.card_empty, zero_mul, add_zero]
    intro i s hi ih
    rw [Finset.iInf_insert, Finset.card_insert_of_notMem hi, add_one_mul]
    have hA : submoduleDep_2 p (pairDep n) K 1 e ⊓ (U i ⊓ ⨅ j ∈ s, U j) =
        (submoduleDep_2 p (pairDep n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊓ U i := by
      rw [inf_comm (U i), inf_assoc]
    rw [hA]
    haveI : FiniteDimensional K ↥(submoduleDep_2 p (pairDep n) K 1 e ⊓ ⨅ j ∈ s, U j) :=
      Submodule.finiteDimensional_of_le inf_le_left
    haveI : FiniteDimensional K ↥(U i) := Submodule.finiteDimensional_of_le (hUW i)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (submoduleDep_2 p (pairDep n) K 1 e ⊓ ⨅ j ∈ s, U j) (U i)
    have h2 : Module.finrank K ↥((submoduleDep_2 p (pairDep n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊔ U i) ≤
        Module.finrank K ↥(submoduleDep_2 p (pairDep n) K 1 e) :=
      Submodule.finrank_mono (sup_le inf_le_left (hUW i))
    have h3 := unitInProof_4 i
    generalize s.card * (monomialsDegEqFstLt p n e ν).ncard = k at *
    omega
  have hk := key Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hk
  have hNeInProof : (submoduleDep_2 p (pairDep n) K 1 e ⊓ ⨅ i ∈ (Finset.univ : Finset (Fin d)), U i) ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hk
    generalize d * (monomialsDegEqFstLt p n e ν).ncard = k at *
    omega
  obtain ⟨Q, hQ, hAevalGtElim⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeInProof
  simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_univ, forall_const] at hQ
  exact ⟨Q, hAevalGtElim, hQ.1, fun i => hIdealDepEqBy_2 i Q (hQ.2 i)⟩

theorem hprimInProof_2 (n d e ν : ℕ)
    (h : ∀ (p : ℕ) [Fact p.Prime], d * (monomialsDegEqFstLt p n e ν).ncard < (exponentsOfDegree p n e).ncard) :
        PrimeWittVectorCondition_36 n d e ν := by
  intro p _ α β hprim
  choose σ hinj hdegImpl hpowImpl using fun i => matrixWittVector_8 p n (α i) (β i) (hprim i)
  exact qNeSubmoduleDep σ (fun i => wittVectorSubfield p n (α i) (β i)) hinj
      (fun i Q hQ => hdegImpl i e Q hQ)
    (fun i Q hQ => hpowImpl i ν Q hQ) (h p)

end ExplicitBounds.RothTheorem
