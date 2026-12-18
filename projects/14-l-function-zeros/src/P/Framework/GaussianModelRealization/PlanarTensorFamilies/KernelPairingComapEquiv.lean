module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.GlueMul

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
open PlanarTensorFamily
variable {A B A' B' ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (F : Flat) {s G R : ℝ}

theorem kernelPairing_comap_equiv (t : PlanarTensorFamily B) (u : PlanarTensorFamily A) (φ : B' ≃ B) (ψ : A' ≃ A) (k : B → A → ℚ) :
    (kernelPairing s (t.comap φ) (u.comap ψ) fun β α => k (φ β) (ψ α)) = kernelPairing s t u k := by
  refine comapIdentity_10 s t u φ ψ fun f => ?_
  exact Fintype.sum_equiv φ _ _ fun β => Fintype.sum_equiv ψ _ _ fun α => rfl

section mul
variable (b : κ → PlanarTensorFamily A) (a : ι → PlanarTensorFamily A) (m : Matrix κ ι ℚ) (b' : κ' → PlanarTensorFamily B) (a' : ι' → PlanarTensorFamily B)
  (m' : Matrix κ' ι' ℚ)

private theorem adjoinIdentityEqExp_5 [Nonempty A] [Nonempty B] :
    (adjoinIdentity s b a m).ex F G * (adjoinIdentity s b' a' m').ex F G =
    Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) * (kernelPairing s (glueMul b b') (glueMul a a')
      fun β α => aevalIdentity_3 (β.2 = α.2) * Matrix.kroneckerMap (· * ·) m m' β.1 α.1).ex F G := by
  rw [adjoinIdentityEqAevalIdentity, adjoinIdentityEqAevalIdentity, WeightedLabelledTensor.expIdentity_8, WeightedLabelledTensor.expIdentity_8, mul_mul_mul_comm, expIdentity_49,
    ← mulIdentity_289, ← kernelPairing_comap_equiv _ _ (Equiv.prodProdProdComm κ κ' A B)
      (Equiv.prodProdProdComm ι ι' A B)]
  congr 1
  refine congrArg (fun k => (kernelPairing s (glueMul b b') (glueMul a a') k).ex F G) ?_
  ext β α
  rw [Prod.ext_iff, aevalIdentityIdentity_4]
  exact mul_mul_mul_comm ..

theorem adjoinIdentityBound [Nonempty A] [Nonempty B] (hG : 0 < G) :
    (adjoinIdentity s b a m).ex F G * (adjoinIdentity s b' a' m').ex F G ≤
      (adjoinIdentity s (fun k : κ × κ' => (b k.1).mul (b' k.2))
        (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) m m')).ex F G := by
  rw [adjoinIdentityEqExp_5, adjoinIdentityEqAevalIdentity, WeightedLabelledTensor.expIdentity_8]
  exact mul_le_mul_of_nonneg_left
    ((shiftUncurry (glueMul_loc b b') (glueMul_loc a a') _).evalDistinct.sumLeCard F hG) (Real.exp_nonneg _)

private theorem expBound_129 {C : Type} [Fintype C] (t : PlanarTensorFamily C) (k : C → (ι × ι') × A × B → ℚ)
    (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) (hG : 0 < G) :
    (kernelPairing s t (glue fun p : ι × ι' => (a p.1).mul (a' p.2)) k).ex F G ≤
      (kernelPairing s t (glueMul a a') k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  have hq : ∀ l, ‖(glueMul a a').d l‖ ≤ R := by
    rintro (l | l)
    · exact normLeR_3 hR ha l
    · exact normLeR_3 hR ha' l
  refine ((shiftUncurry (Loc.reflImpl t) (locGt_5 a a') k).evalDistinct.sumLeCard F hG).trans
    ((labBound_2 F s t _ _ _ (glueMul a a').d (q₀ := .inl none) rfl k hR hq hG).trans ?_)
  exact mul_le_mul_of_nonneg_right
    ((shiftUncurry (Loc.reflImpl t) (lab_glueMul_loc a a') k).evalDistinct.sumLeCard F hG) (Real.exp_nonneg _)

theorem adjoinIdentityBound_4 [Nonempty A] [Nonempty B] (hG : 0 < G) (hR : 0 ≤ R)
    (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hb' : ∀ k l, ‖(b' k).d l‖ ≤ R)
    (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) :
    (adjoinIdentity s (fun k : κ × κ' => (b k.1).mul (b' k.2))
        (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) m m')).ex F G ≤
      (adjoinIdentity s b a m).ex F G * (adjoinIdentity s b' a' m').ex F G * Real.exp (Real.pi * R *
        (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) := by
  rw [adjoinIdentityEqExp_5, adjoinIdentityEqAevalIdentity, WeightedLabelledTensor.expIdentity_8, mul_assoc, mul_add, add_comm, add_div, Real.exp_add,
    ← mul_assoc (WeightedLabelledTensor.ex ..)]
  refine mul_le_mul_of_nonneg_left ((expBound_129 F a a' _ _ hR ha ha' hG).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))) (Real.exp_nonneg _)
  rw [addZeroFinCasesGt, addZeroFinCasesGt F G s (glueMul b b')]
  exact expBound_129 F b b' _ _ hR hb hb' hG
end mul

theorem ex_pow_card_le_ex_pi {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (b : κ → PlanarTensorFamily A)
    (a : ι → PlanarTensorFamily A) (m : Matrix κ ι ℚ) : (adjoinIdentity s b a m).ex F G ^ Fintype.card P ≤
      (adjoinIdentity s (fun g : P → κ => PlanarTensorFamily.pi fun p => b (g p))
        (fun f : P → ι => PlanarTensorFamily.pi fun p => a (f p))
        (Matrix.of fun g f => ∏ p, m (g p) (f p))).ex F G := by
  by_cases hA : ∀ _ : P, Nonempty A
  · rw [← card_univ, ← prod_const, adjoinIdentityEqAevalIdentity, adjoinIdentityEqAevalIdentity, WeightedLabelledTensor.expIdentity_8, WeightedLabelledTensor.expIdentity_8, prod_mul_distrib,
      expIdentity_56 s G hA, ← ex_kernelPairing_pi,
      ← kernelPairing_comap_equiv _ _ (Equiv.arrowProdEquivProdArrow P (fun _ => κ) fun _ => A).symm
        (Equiv.arrowProdEquivProdArrow P (fun _ => ι) fun _ => A).symm]
    refine mul_le_mul_of_nonneg_left (Eq.trans_le ?_
      ((shiftUncurry (gluePi_loc b) (gluePi_loc a) _).evalDistinct.sumLeCard F hG))
      (prod_nonneg fun _ _ => Real.exp_nonneg _)
    refine congrArg (fun k => (kernelPairing s (gluePi b P) (gluePi a P) k).ex F G) ?_
    ext β α
    rw [funext_iff, aevalIdentityIdentity_16]
    exact prod_mul_distrib
  obtain ⟨p, hp⟩ := not_forall.1 hA
  haveI := not_nonempty_iff.1 hp
  rw [WeightedLabelledTensor.valueEqZero_84 F G (funext fun _ => Fintype.sum_empty _),
    zero_pow (Fintype.card_pos_iff.2 ⟨p⟩).ne']
  exact WeightedLabelledTensor.valueNonneg_16 ..

theorem ex_pow_card_le_ex_pi_single {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (t : PlanarTensorFamily A)
    (a : ι → PlanarTensorFamily A) :
    (adjoinIdentity s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (adjoinIdentity s (fun _ : Unit => PlanarTensorFamily.pi fun _ : P => t)
        (fun f : P → ι => PlanarTensorFamily.pi fun p => a (f p)) fun _ _ => 1).ex F G := by
  calc _ ≤ _ := ex_pow_card_le_ex_pi F hG _ a _
    _ = _ := by
      rw [← adjoinIdentityIdentity_2 F _ _ _ (Equiv.refl (P → ι)) (Equiv.ofUnique Unit (P → Unit))]
      exact congrArg (fun m => (adjoinIdentity s _ _ m).ex F G) (by ext; exact prod_const_one)

end ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
