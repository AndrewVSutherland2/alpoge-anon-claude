module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.IocEvalIffCondition

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SizedPrimeCondition

variable {A B ι κ : Type} {F F' : Flat} {s G : ℝ}

theorem pIdentity_17 (p : EuclideanPlane) : recInProof_2 (recInProof_2 p) = p := by
  ext i; fin_cases i <;> simp [recInProof_2]

theorem finCasesEq_9 (t : ℝ) (p : EuclideanPlane) : recInProof_2 (t • p) = t • recInProof_2 p := by
  ext i; fin_cases i <;> simp [recInProof_2]

theorem eIdentity_4 (e : PlanarTensorFamily A) : e.reflectLabels.reflectLabels = e := by
  cases e; simp [PlanarTensorFamily.reflectLabels, pIdentity_17]

theorem evalIffIdentity_10 (e : PlanarTensorFamily A) (t : ℝ) : (e.rescale t).reflectLabels = e.reflectLabels.rescale t := by
  unfold PlanarTensorFamily.reflectLabels PlanarTensorFamily.rescale; congr 1; funext l; exact finCasesEq_9 t _

theorem eqvEq_2 (e : PlanarTensorFamily A) (f : PlanarTensorFamily B) : (e.mul f).reflectLabels = e.reflectLabels.mul f.reflectLabels := by
  unfold PlanarTensorFamily.reflectLabels PlanarTensorFamily.mul; congr 1; funext l; rcases l with l | l <;> rfl

theorem onePointIdentity_2 (e : PlanarTensorFamily A) : e.up 0 = e := by
  cases e; simp [PlanarTensorFamily.up]

theorem eqvInProof_2 (e : PlanarTensorFamily A) : e.Eqv e := ⟨.reflImpl e, .reflImpl e⟩

theorem eqvInProof {e e' : PlanarTensorFamily A} (h : e.Eqv e') : e'.Eqv e := ⟨h.2, h.1⟩

theorem eqvE {e e' e'' : PlanarTensorFamily A} (h : e.Eqv e') (h' : e'.Eqv e'') : e.Eqv e'' :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

variable [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

theorem eqvInProof_11 {e e' : PlanarTensorFamily A} (h : e.Eqv e') (c : ℝ) : (e.up c).Eqv (e'.up c) :=
  ⟨h.1.up le_rfl, h.2.up le_rfl⟩

theorem eqvInProof_19 {e e' : PlanarTensorFamily A} {f f' : PlanarTensorFamily B} (h : e.Eqv e') (h' : f.Eqv f') :
    (e.mul f).Eqv (e'.mul f') :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem eqvEEqv {e : PlanarTensorFamily A} (h : e.MvPolynomialLenData) : e.reflectLabels.MvPolynomialLenData :=
  ⟨h.1.matrixGeneralLinearGroup.trans PlanarTensorFamily.addZeroSumConstZero.1, PlanarTensorFamily.addZeroSumConstZero.2.trans h.2.matrixGeneralLinearGroup⟩

theorem leAntisymmMatrixEq (hG : 0 < G) {t t' u u' : PlanarTensorFamily A} (ht : t.Eqv t') (hu : u.Eqv u') :
    (normalizedDiagPairing s t u).ex F G = (normalizedDiagPairing s t' u').ex F G :=
  le_antisymm ((matrixInProof_132 ht.1 hu.1).sumLeCard F hG) ((matrixInProof_132 ht.2 hu.2).sumLeCard F hG)

theorem leAntisymmEq (hG : 0 < G) {b b' : κ → PlanarTensorFamily A} {a a' : ι → PlanarTensorFamily A}
    (hb : ∀ k, (b k).Eqv (b' k)) (ha : ∀ i, (a i).Eqv (a' i)) (m : Matrix κ ι ℚ) :
    (adjoinIdentity s b a m).ex F G = (adjoinIdentity s b' a' m).ex F G :=
  le_antisymm ((zXCondition_adjoinIdentity (fun k => (hb k).1) (fun i => (ha i).1) m).sumLeCard F hG)
    ((zXCondition_adjoinIdentity (fun k => (hb k).2) (fun i => (ha i).2) m).sumLeCard F hG)

theorem transposeIdentityMatrixEq (hm : ExpMulCondition F F') (t u : PlanarTensorFamily A) :
    (normalizedDiagPairing s t u.reflectLabels).ex F G = (normalizedDiagPairing s u t.reflectLabels).ex F' G := by
  rw [← adjoinIdentityIdentity, ← adjoinIdentityIdentity, transposeIdentity hm]
  simp only [eIdentity_4, Matrix.transpose_one]

theorem shiftUnfoldLe (hG : 0 < G) {τ : PlanarTensorFamily A} (hτ : τ.flatValue F ≤ 0) (u : PlanarTensorFamily A) :
    (normalizedDiagPairing s τ u).ex F G ≤ (normalizedDiagPairing s (PlanarTensorFamily.subInProof_9 A) u).ex F G := by
  have h1 : ((normalizedDiagPairing 0 τ (PlanarTensorFamily.subInProof_9 A)).shift !₂[0, s]).ex F G ≤ 1 := by
    unfold WeightedLabelledTensor.ex
    split_ifs with h
    · exact zero_le_one
    · rw [WeightedLabelledTensor.shiftEqZMod F (normalizedDiagPairing 0 τ (PlanarTensorFamily.subInProof_9 A)) h]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hτ hG.le)
  calc (normalizedDiagPairing s τ u).ex F G ≤ _ := (zXConditionShift_2 s τ u).sumLeCard F hG
    _ = _ := WeightedLabelledTensor.mulIdentity_46 F _ _
    _ ≤ (normalizedDiagPairing s (PlanarTensorFamily.subInProof_9 A) u).ex F G * 1 :=
      mul_le_mul_of_nonneg_left h1 (WeightedLabelledTensor.valueNonneg_16 F G _)
    _ = _ := mul_one _

theorem tendstoFilter_5 {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) :
    Tendsto Prod.snd (isHomogeneousEqMatrix 𝒟 𝒱 : Filter (D × S)) 𝒱 := by
  rw [tendsto_iff_forall_eventually_mem]
  exact fun _ hs => filterIff_3.2 (.of_forall fun _ => hs)

theorem elimDistinctLeAtTop_2 : (elimDistinct : Filter ℕ) ≤ atTop :=
  hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le

variable {C R : Type} (r : CardMonoCondition C R)

theorem ackMembershipIdentity (c : C) (k : R) : r.matrixGeneralLinearGroup.ackMembership ⟨c, 0⟩ ⟨k, 0⟩ = r.ackMembership ⟨k, 0⟩ ⟨c, 0⟩ := by
  simp [PreorderMatrixColTagData.ackMembership, PreorderMatrixColTagData.tagIdentity, Tag.neg, Function.comp_def]

end ArithmeticProofFramework.FlatRealization.SizedPrimeCondition
