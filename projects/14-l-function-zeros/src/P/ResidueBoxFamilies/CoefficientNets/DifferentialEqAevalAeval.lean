module
public import P.ResidueBoxFamilies.CoefficientNets.CoeffIndexAndShifts
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsElimInrSetoid
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.InjIffRangeAddOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

section Defs

variable {Γ : Type} [Fintype Γ]

open Classical in
def ringHomBound {Θ : Type} (f : Γ → Θ) (a : Γ) : Finset Γ := Finset.univ.filter fun a' => f a' = f a

def famInProof_11 {Θ : Type} (c : ℝ≥0) (f : Γ → Θ) : FamImpl w Γ := distDistBound c (ringHomBound f) aevalIff

def differentialEqAevalAeval (t : ℕ → FamImpl w Γ) : ℕ → FamImpl w Γ
  | 0 => aevalIff
  | n + 1 => add (differentialEqAevalAeval t n) (t n)

private theorem fiber_eq_iff {Θ : Type} (f : Γ → Θ) (a b : Γ) : ringHomBound f a = ringHomBound f b ↔ f a = f b := by
  classical
  constructor
  · intro h
    have ha : a ∈ ringHomBound f b := by
      rw [← h]
      simp [ringHomBound]
    simpa [ringHomBound] using ha
  · intro h
    ext x
    simp [ringHomBound, h]

private theorem unfoldSetoidEq {Θ carrierInProof : Type} (Z : MixedSampleSpace → Θ) (Z' : MixedSampleSpace → carrierInProof)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : entropyFiltration w.A.toGaussianGeometry Z = entropyFiltration w.A.toGaussianGeometry Z' :=
  leAntisymmSetoidBoundEq (fun ω ω' e => (h ω ω').2 e) (fun ω ω' e => (h ω ω').1 e)

private theorem spanIdentity_142 {𝒦 : Set w.A.M.F} (spanInProof_19 : SmulBoxMatrixInfixlData 𝒦) (t : ℕ → FamImpl w Γ) (X : MixedSampleSpace → Γ)
    (u : ℕ → w.A.M.F) (n : ℕ) (hu : ∀ i < n, (t i).Y X = u i ∧ u i ∈ 𝒦) :
    (differentialEqAevalAeval t n).Y X = boxSum (Finset.range n) u := by
  induction n with
  | zero =>
    rw [Finset.range_zero, spanEqZero]
    rfl
  | succ n ih =>
    have hmem : ∀ i ∈ insert n (Finset.range n), u i ∈ 𝒦 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_range] at hi
      exact (hu i (by omega)).2
    rw [Finset.range_add_one, spanIdentity_4 spanInProof_19 (by simp) hmem]
    show (differentialEqAevalAeval t n).Y X ⊞₂ (t n).Y X = _
    rw [ih (fun i hi => hu i (by omega)), (hu n (by omega)).1, boxMidIdentityEq]

theorem famInProof_13 {Θ : Type} (c : ℝ≥0) (f : Γ → Θ) (X : MixedSampleSpace → Γ) :
    (famInProof_11 (w := w) c f).Y X = c • entropyFiltration w.A.toGaussianGeometry (fun o => f (X o)) := by
  show (0 : w.A.M.F) ⊞₂ c • entropyFiltration w.A.toGaussianGeometry (fun o => ringHomBound f (X o)) = _
  rw [xIdentity, unfoldSetoidEq (fun o => ringHomBound f (X o)) (fun o => f (X o)) (fun ω ω' => fiber_eq_iff f _ _)]

theorem actMemRange {Δ : Type} [Fintype Δ] {act : Γ → Δ → Γ} (hact : ∀ d, Function.Bijective fun a => act a d)
    {t : ℕ → FamImpl w Γ} {y : ℕ → FamImpl w Δ} {δ : ℕ → ℝ} (n : ℕ) (h : ∀ i < n, Le act (t i) (y i) (δ i)) :
    Le act (differentialEqAevalAeval t n) (differentialEqAevalAeval y n) (∑ i ∈ Finset.range n, δ i) := by
  induction n with
  | zero =>
    refine ⟨hact, fun A X _ => ?_⟩
    rw [Finset.range_zero, Finset.sum_empty]
    exact (dist_self _).le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact eNNRealBound (ih fun i hi => h i (by omega)) (h n (by omega))

end Defs

section SubmoduleConditionMatrixCondition

variable {Γ Φ : Type} [Fintype Γ]

private def padRevAevalRows {m : ℕ} (v : SpecAlgebraicClosureCarrier) (i : ℕ) (x : Φ × Fin (m + 1) → ℤ) : Φ × Fin (m + 1) → ℤ :=
  fun p => if (p.2 : ℕ) ≤ i then revAevalIdentity v (fun l => x (p.1, l)) p.2 else 0

private theorem padRevAevalRows_eq_iff {m : ℕ} (v : SpecAlgebraicClosureCarrier) (i : ℕ) (x y : Φ × Fin (m + 1) → ℤ) :
    padRevAevalRows v i x = padRevAevalRows v i y ↔ truncatedShift v i x = truncatedShift v i y := by
  constructor
  · intro h
    funext p
    have hp := congrFun h (p.1, p.2.1)
    simpa [padRevAevalRows, p.2.2, truncatedShift] using hp
  · intro h
    funext p
    by_cases hp : (p.2 : ℕ) ≤ i
    · have h' := congrFun h (p.1, ⟨p.2, hp⟩)
      simpa [padRevAevalRows, hp, truncatedShift] using h'
    · simp [padRevAevalRows, hp]

private theorem padRevAevalRows_eq_of_le {m : ℕ} (v : SpecAlgebraicClosureCarrier) {i j : ℕ} (hij : i ≤ j) {x y : Φ × Fin (m + 1) → ℤ}
    (h : padRevAevalRows v j x = padRevAevalRows v j y) : padRevAevalRows v i x = padRevAevalRows v i y := by
  funext p
  by_cases hp : (p.2 : ℕ) ≤ i
  · have h' := congrFun h p
    simpa [padRevAevalRows, hp, hp.trans hij] using h'
  · simp [padRevAevalRows, hp]

omit [Fintype Γ] in
private theorem entropyFiltration_padRevAevalRows {m : ℕ} (v : SpecAlgebraicClosureCarrier) (i : ℕ) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : MixedSampleSpace → Γ) :
    entropyFiltration w.A.toGaussianGeometry (fun o => padRevAevalRows v i (T (X o))) =
      entropyFiltration w.A.toGaussianGeometry (fun o => truncatedShift v i (T (X o))) :=
  unfoldSetoidEq _ _ fun _ _ => padRevAevalRows_eq_iff v i _ _

theorem famInProof_16 (m : ℕ) (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (m + 1) → ℤ) :
    CondSuccCondition (famInProof (w := w) m v T) (differentialEqAevalAeval (fun i => famInProof_11 1 fun a => truncatedShift v i (T a)) m) 0 := by
  intro X hX
  obtain ⟨𝒦, spanInProof_19, hmem⟩ := ArtinLSeries.ShiftedCoefficientFamilies.IsChainSetIntegralCongrFunTheory.existsElimInrSetoid (w := w) X hX (fun i a => padRevAevalRows v i (T a))
    (fun i j hij a b h => padRevAevalRows_eq_of_le v hij h)
  have hF : ∀ i, entropyFiltration w.A.toGaussianGeometry (fun o => truncatedShift v i (T (X o))) ∈ 𝒦 := fun i => by
    rw [← entropyFiltration_padRevAevalRows]
    exact hmem i
  have h1 : (famInProof (w := w) m v T).Y X =
      boxSum (Finset.range m) fun i => entropyFiltration w.A.toGaussianGeometry (fun o => truncatedShift v i (T (X o))) := rfl
  rw [h1, spanIdentity_142 spanInProof_19 _ X _ m fun i _ => ⟨by simp only [famInProof_13, one_smul], hF i⟩]
  exact (dist_self _).le

theorem subGeFam {k m : ℕ} (injRingHom : k ≤ m) (s : ℤ) (T : Γ → Φ × Fin (k + 1) → ℤ) :
    CondSuccCondition (distDistBound ((m - k : ℕ) : ℝ≥0) id (famInProof (w := w) k (some s) T))
      (differentialEqAevalAeval (fun i => if i < k then famInProof_11 1 (fun a => truncatedShift (some s) i (T a)) else famInProof_11 1 id) m)
      0 := by
  intro X hX
  obtain ⟨𝒦, spanInProof_19, hmem⟩ := ArtinLSeries.ShiftedCoefficientFamilies.IsChainSetIntegralCongrFunTheory.existsElimInrSetoid (w := w) X hX
    (fun i a => if i < k then (Sum.inl (padRevAevalRows (some s) i (T a)) : (Φ × Fin (k + 1) → ℤ) ⊕ Γ)
      else Sum.inr a)
    (fun i j hij a b h => by
      by_cases hj : j < k
      · have hi : i < k := by omega
        simp only [hj, hi, ite_true, Sum.inl.injEq] at h ⊢
        exact padRevAevalRows_eq_of_le _ hij    h
      · simp only [hj, ite_false, Sum.inr.injEq] at h
        rw [h])
  have hF : ∀ i < k, entropyFiltration w.A.toGaussianGeometry (fun o => truncatedShift (some s) i (T (X o))) ∈ 𝒦 := fun i hi => by
    have h' := hmem i
    simp only [hi, ite_true] at h'
    rwa [unfoldSetoidEq (fun o => (Sum.inl (padRevAevalRows (some s) i (T (X o))) : (Φ × Fin (k + 1) → ℤ) ⊕ Γ))
      (fun o => truncatedShift (some s) i (T (X o)))
      (fun ω ω' => Sum.inl.inj_iff.trans (padRevAevalRows_eq_iff _ _ _ _))] at h'
  have hByIdentity_349 : entropyFiltration w.A.toGaussianGeometry X ∈ 𝒦 := by
    have h' := hmem k
    simp only [lt_irrefl, ite_false] at h'
    rwa [unfoldSetoidEq (fun o => (Sum.inr (X o) : (Φ × Fin (k + 1) → ℤ) ⊕ Γ)) X
      (fun ω ω' => Sum.inr.inj_iff)] at h'
  set p : ℕ → w.A.M.F := fun i => entropyFiltration w.A.toGaussianGeometry (fun o => truncatedShift (some s) i (T (X o))) with hp
  set u : ℕ → w.A.M.F := fun i => if i < k then p i else entropyFiltration w.A.toGaussianGeometry X with hu
  have hIteFalse : ∀ i, u i ∈ 𝒦 := fun i => by
    by_cases hi : i < k
    · simp only [hu, hi, ite_true]
      exact hF i hi
    · simp only [hu, hi, ite_false]
      exact hByIdentity_349
  have h1 : (distDistBound ((m - k : ℕ) : ℝ≥0) id (famInProof (w := w) k (some s) T)).Y X =
      boxSum (Finset.range k) p ⊞₂ ((m - k : ℕ) : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X := rfl
  have h2 := spanIdentity_142 spanInProof_19 (fun i => if i < k then famInProof_11 1 (fun a => truncatedShift (some s) i (T a))
      else famInProof_11 1 id) X u m fun i _ => ⟨by
        by_cases hi : i < k
        · simp only [hu, hp, hi, ite_true, famInProof_13, one_smul]
        · simp only [hu, hi, ite_false, famInProof_13, one_smul]
          rfl, hIteFalse i⟩
  have hsplit : Finset.range m = Finset.range k ∪ Finset.Ico k m := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k m) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega
  have e1 : boxSum (Finset.range k) u = boxSum (Finset.range k) p := spanIdentity fun i hi => by
    have hi' : i < k := Finset.mem_range.1 hi
    simp only [hu, hi', ite_true]
  have e2 : boxSum (Finset.Ico k m) u = boxSum (Finset.Ico k m) fun _ => entropyFiltration w.A.toGaussianGeometry X :=
    spanIdentity fun i hi => by
      have hi' : ¬ i < k := by
        simp only [Finset.mem_Ico] at hi
        omega
      simp only [hu, hi', ite_false]
  rw [h1, h2, hsplit, SmulBoxMatrixInfixlData.spanIdentity_29 spanInProof_19 hdisj fun i _ => hIteFalse i, e1, e2, spanEqCard, Nat.card_Ico]
  exact (dist_self _).le

theorem famInProof_30 {k m : ℕ} (injRingHom : k ≤ m) (T : Γ → Φ × Fin (k + 1) → ℤ) :
    CondSuccCondition (distDistBound 0 id (famInProof (w := w) k none T))
      (differentialEqAevalAeval (fun i => if i + k < m then aevalIff else famInProof_11 1 fun a => truncatedShift none (i + k - m) (T a)) m)
      0 := by
  intro X hX
  obtain ⟨𝒦, spanInProof_19, hmem⟩ := ArtinLSeries.ShiftedCoefficientFamilies.IsChainSetIntegralCongrFunTheory.existsElimInrSetoid (w := w) X hX (fun i a => padRevAevalRows none i (T a))
    (fun i j hij a b h => padRevAevalRows_eq_of_le none hij h)
  set p : ℕ → w.A.M.F := fun i => entropyFiltration w.A.toGaussianGeometry (fun o => truncatedShift none i (T (X o))) with hp
  have hF : ∀ i, p i ∈ 𝒦 := fun i => by
    simp only [hp]
    rw [← entropyFiltration_padRevAevalRows]
    exact hmem i
  set u : ℕ → w.A.M.F := fun i => if i + k < m then 0 else p (i + k - m) with hu
  have hIteFalse : ∀ i, u i ∈ 𝒦 := fun i => by
    by_cases hi : i + k < m
    · simp only [hu, hi, ite_true]
      exact SmulBoxMatrixInfixlData.zero spanInProof_19
    · simp only [hu, hi, ite_false]
      exact hF _
  have h1 : (distDistBound 0 id (famInProof (w := w) k none T)).Y X =
      boxSum (Finset.range k) p ⊞₂ (0 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X := rfl
  have h2 := spanIdentity_142 spanInProof_19 (fun i => if i + k < m then aevalIff else famInProof_11 1 fun a => truncatedShift none (i + k - m) (T a))
      X u m fun i _ => ⟨by
        by_cases hi : i + k < m
        · simp only [hu, hi, ite_true]
          rfl
        · simp only [hu, hp, hi, ite_false, famInProof_13, one_smul], hIteFalse i⟩
  rw [h1, h2, RadialMetricAction.valueEqZero_3, boxEqTop]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le injRingHom
  have h3 : boxSum (Finset.range (k + d)) u = boxSum (Finset.range k) p := by
    refine SmulBoxMatrixInfixlData.spanIdentity_28 spanInProof_19 (fun i _ => hIteFalse i) (fun i _ => hF i) fun z _ => ?_
    rw [show k + d = d + k from Nat.add_comm k d, Finset.sum_range_add,
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_range] at hi
        simp only [hu, show i + k < k + d by omega, ite_true, matrixEqZero], zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hu, show ¬ (d + j + k < k + d) by omega, ite_false, show d + j + k - (k + d) = j by omega]
  rw [h3]
  exact (dist_self _).le

end SubmoduleConditionMatrixCondition

end ArtinLSeries.CoefficientNets.InjIffRangeAddOneTheory
