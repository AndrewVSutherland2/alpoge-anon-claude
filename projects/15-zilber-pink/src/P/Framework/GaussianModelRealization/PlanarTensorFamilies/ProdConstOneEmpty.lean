module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.GlueMul
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.FamilyTimesSingleTensor

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
open PlanarTensorFamily
open Flat (Vleft)
variable {A B M ι κ : Type} [Fintype M] [Fintype ι] [Fintype κ] (F : Flat) {s G R : ℝ}

theorem zModBound_30 (a : WeightedLabelledTensor) (v₀ : a.V) (c : a.X v₀ → M) [Nonempty M] (Y : M → WeightedLabelledTensor) (hY : ∀ m, (Y
    m).T ≠ 0)
    (hR : 0 ≤ R) (hq : ∀ m v, dist ((Y m).y v) (a.y v₀) ≤ R) (hG : 0 < G) : (a.recInl_2 v₀ c Y).ex F
        G ≤
      (a.recInProof_3 v₀ fun x => (Y (c x)).flatValue F).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card
          M) / G) := by
  classical
  have key := WeightedLabelledTensor.zModBound_8 F a {v₀}
    (Function.update (β := fun v => a.X v → M) (fun _ _ => Classical.arbitrary M) v₀ c)
    (fun _ _ u hu w hw => by rw [mem_singleton.1 hu, mem_singleton.1 hw]) (mem_singleton_self v₀) Y
        hY hG
  rw [Function.update_self] at key
  have hV : Vleft (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y
      p.2) ≤
      Real.pi * R := by
    refine (vleftBound_2 _ (fun _ => a.y v₀) hR ?_).trans_eq (by rw [vleftEqZero, zero_add])
    rintro (⟨v, hvImpl⟩ | ⟨m, v⟩)
    · simpa [mem_singleton.1 hvImpl] using hR
    · exact hq m v
  have h0 := vleftNonneg fun v : ({v₀} : Finset a.V) => a.y v
  have hl := Real.log_natCast_nonneg (Fintype.card M)
  refine key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (WeightedLabelledTensor.valueNonneg_16 ..))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hl) hG.le

open Classical in
def hidImpl (Y : M → WeightedLabelledTensor) : PlanarTensorFamily M where
  L := Σ m, (Y m).V
  X p := Option ((Y p.1).X p.2)
  T m := WeightedLabelledTensor.recInProof (X := fun m => (Y m).X) m (Y m).T
  d p := (Y p.1).y p.2
  wt p o := o.elim 0 ((Y p.1).wt p.2)
  weightOffset := 0

def supIdentity_18 (Y : M → WeightedLabelledTensor) (m : M) (y : ∀ v, (Y m).X v) : ∀ p, (hidImpl Y).X p :=
  fun p => supIdentity (fun m => endInProof_10 (Y m)) m y (some p)

theorem aevalIdentityIdentity_62 (Y : M → WeightedLabelledTensor) (m : M) (z) : (hidImpl Y).T m z = ∑ y, aevalIdentity_3 (z = supIdentity_18 Y m y) * (Y m).T y :=
    by
  have key := supIdentityIdentity_2 (fun m => endInProof_10 (Y m)) (m, ()) fun | none => m | some p => z p
  refine ((ite_eq_left rfl).symm.trans key).trans (sum_congr rfl fun y _ => ?_)
  refine congrArg (aevalIdentity_3 · * _) (propext ⟨fun h => funext fun p => congrFun h (some p), ?_⟩)
  rintro rfl
  funext o
  cases o <;> rfl

theorem supIdentityIdentity_17 (Y : M → WeightedLabelledTensor) (m : M) (y) : (Y m).weightOffset + (hidImpl Y).totalWeight (supIdentity_18 Y m y) = (Y m).totalWeight y
    := by
  have h := Fintype.sum_option fun o => (glue fun m => endInProof_10 (Y m)).wt o (supIdentity _ m y o)
  refine Eq.trans ?_ (supIdentityIdentity_3 (a := fun m => endInProof_10 (Y m)) y)
  exact (add_assoc ..).symm.trans (congrArg (· + (0 : ℝ)) h.symm)

theorem addIdentity_224 (a : ι → PlanarTensorFamily A) (g : ι → ℝ) (z) :
    (glue fun i => (a i).up (g i)).totalWeight z = (glue a).totalWeight z + g (z none) := by
  have h1 := Fintype.sum_option fun o => (glue fun i => (a i).up (g i)).wt o (z o)
  have h2 := Fintype.sum_option fun o => (glue a).wt o (z o)
  refine (add_zero _).trans (h1.trans (Eq.symm ?_))
  exact (congrArg (· + g (z none)) ((add_zero _).trans h2)).trans (add_right_comm ..)

variable (a : ι → PlanarTensorFamily A) (c : ι → M) (Y : M → WeightedLabelledTensor)

def comapIdentity_2 : PlanarTensorFamily (ι × A) := ((glue fun i => (a i).up (Y (c i)).weightOffset).mul (hidImpl Y)).comap fun ω => (ω, c
    ω.1)

theorem glue_mulConst_loc (hc : ∀ i j, (Y (c j)).V → c j = c i → j = i) :
    (glue fun i => mulConst (a i) (Y (c i))).Loc (comapIdentity_2 a c Y) := by
  refine locInProof_27 (e := comapIdentity_2 a c Y)
    (fun i y => Sum.rec (supIdentity a i fun l => y (.inl l)) (supIdentity_18 Y (c i) fun v => y (.inr v))) (fun ω
        x => ?_)
    (fun i y => ?_) (fun x => fun | none => x (.inl none) | some ⟨i, .inl l⟩ => x (.inl (some ⟨i,
        l⟩))
                                  | some ⟨i, .inr v⟩ => x (.inr ⟨c i, v⟩)) ?_
    fun i y => (iffSupIdentity _).2 ⟨rfl, ?_, ?_⟩
  · refine (congrArg₂ (· * ·) (supIdentityIdentity_2 a ω fun l => x (.inl l)) (aevalIdentityIdentity_62 Y (c ω.1) fun l => x (.inr
      l))).trans
      ((inlEqSum (X := (mulConst (a ω.1) (Y (c ω.1))).X) _ _).symm.trans (sum_congr rfl fun y _ =>
          ?_))
    refine (mul_mul_mul_comm ..).trans (congrArg (· * _) ((aevalIdentityIdentity_4 ..).symm.trans (congrArg aevalIdentity_3
        (propext ?_))))
    refine ⟨fun h => funext ?_, by rintro rfl; exact ⟨rfl, rfl⟩⟩
    rintro (l | l)
    exacts [congrFun h.1 l, congrFun h.2 l]
  · refine Eq.ge ((inlIdentity_4 (glue fun i => (a i).up (Y (c i)).weightOffset) (hidImpl Y) _).trans ?_)
    refine (congrArg (· + _) (addIdentity_224 a (fun i => (Y (c i)).weightOffset) (supIdentity a i fun l => y (.inl
        l)))).trans ?_
    exact (add_assoc ..).trans ((congrArg₂ (· + ·) (supIdentityIdentity_3 _) (supIdentityIdentity_17 ..)).trans (totalWeight_mulConst
        ..).symm)
  · rintro (_ | ⟨i, l | v⟩) x x' h
    exacts [h (.inl none) rfl, h (.inl (some ⟨i, l⟩)) rfl, h (.inr ⟨c i, v⟩) rfl]
  · rintro j (l | v) hj
    exacts [supIdentityEqNone _ hj l, supIdentityEqNone (a := fun m => endInProof_10 (Y m)) _ (mt (hc i j v) hj) v]
  · rintro (l | v)
    exacts [supIdentityIdentity_4 _ l, supIdentityIdentity_4 (a := fun m => endInProof_10 (Y m)) _ v]

variable [Fintype A] [Fintype B]

theorem comapIdentityZXCondition (t : PlanarTensorFamily B) (k : B → ι × A → ℚ) :
    (kernelPairing s t (comapIdentity_2 a c Y) k).ZXCondition ((kernelPairing s t (glue a) k).recInl_2 (.inr none) c Y) := by
  refine WeightedLabelledTensor.ZXCondition.of_pullback
    (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr p => .inr (.inr p)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_)
        fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl
        fun α _ => ?_)))
    refine (mul_assoc ..).trans (congrArg _ ?_)
    by_cases h : z (.inr (.inl none)) = α.1
    · exact congrArg (fun i => _ * (hidImpl Y).T (c i) fun p => z (.inr (.inr p))) h
    · have h0 := valueEqZero_88 (a := a) (z := fun l => z (.inr (.inl l))) h
      exact (mul_eq_zero_of_left h0 _).trans (mul_eq_zero_of_left h0 _).symm
  · refine Eq.le ((inlIdentity_5 ..).trans (Eq.symm ((IteNeRightIffFlatTheory.inlIdentity_14 ..).trans
      ((congrArg (· + _) (inlIdentity_5 ..)).trans ?_))))
    refine (add_assoc ..).trans (congrArg _ (Eq.symm ((inlIdentity_4 _ (hidImpl Y) _).trans ?_)))
    exact (congrArg (· + _) (addIdentity_224 a (fun i => (Y (c i)).weightOffset) _)).trans
      ((add_assoc ..).trans (congrArg _ (congrArg _ (add_zero _))))

theorem ex_mul_le_ex_up_val [Nonempty M] (t : PlanarTensorFamily B) (k : B → ι × A → ℚ) (hc : ∀ i j, (Y (c j)).V → c j
    = c i → j = i)
    (hY : ∀ m, (Y m).T ≠ 0) (hR : 0 ≤ R) (hq : ∀ m v, ‖(Y m).y v‖ ≤ R) (hG : 0 < G) :
    (kernelPairing s t (glue fun i => mulConst (a i) (Y (c i))) k).ex F G ≤
      (kernelPairing s t (glue fun i => (a i).up ((Y (c i)).flatValue F)) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  have argumentInProof_27 : ((kernelPairing s t (glue a) k).recInProof_3 (.inr none) fun x => (Y (c x)).flatValue F).ZXCondition
      (kernelPairing s t (glue fun i => (a i).up ((Y (c i)).flatValue F)) k) := by
    refine WeightedLabelledTensor.ZXCondition.of_pullback id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun z => ?_) fun z _ =>
        ?_
    · rw [prod_const_one, one_mul]
      rfl
    · refine ((IteNeRightIffFlatTheory.addIdentity_138 ..).trans ((congrArg (· + _) (inlIdentity_5 ..)).trans
        ((add_assoc ..).trans ?_))).le
      exact Eq.symm ((inlIdentity_5 ..).trans (congrArg _ (addIdentity_224 a (fun i => (Y (c i)).flatValue F) _)))
  have step := (shiftUncurry (s := s) (Loc.reflImpl t) (glue_mulConst_loc a c Y hc) k).evalDistinct.trans (comapIdentityZXCondition a
      c Y t k)
  have argumentInProof_479 := zModBound_30 F (kernelPairing s t (glue a) k) (.inr none) c Y hY hR
    (fun m v => (dist_zero_right _).trans_le (hq m v)) hG
  exact ((step.sumLeCard F hG).trans argumentInProof_479).trans
    (mul_le_mul_of_nonneg_right (WeightedLabelledTensor.ZXCondition.sumLeCard F argumentInProof_27 hG) (Real.exp_pos _).le)

private def ackMembership : WeightedLabelledTensor := { WeightedLabelledTensor.mvPolynomialIdentity Unit (Empty.elim : Empty → EuclideanPlane) with T := fun _ => 1 }

private theorem zXCondition_mul_unit (e : PlanarTensorFamily A) : e.ZXCondition (mulConst e ackMembership) := by
  refine ZXCondition.of_pullback (Sum.elim id Empty.elim) (Sum.rec (fun _ => rfl) fun v => v.elim)
    (fun l => Or.inr ⟨.inl l, rfl⟩) (fun _ _ => 1) (Sum.rec (fun _ => id) fun v => v.elim) (fun ω z
        => ?_)
    fun ω z _ => ?_
  · rw [prod_const_one, one_mul]
    exact (mul_one _).symm
  · exact Eq.ge ((totalWeight_mulConst ..).trans ((congrArg _ ((add_zero _).trans sum_const_zero)).trans
      (add_zero _)))

omit [Fintype A] in
private theorem addIdentity_22 (e : PlanarTensorFamily A) (c c' : ℝ) : (e.up c).up c' = e.up (c + c') :=
  congrArg (fun w => { e with weightOffset := w }) (add_assoc ..)

theorem adjoinIdentityBound_5 {r r' : PlanarTensorFamily A} {Y : WeightedLabelledTensor} (h : r'.ZXCondition (mulConst r Y)) (hY : Y.T ≠ 0) (hR : 0
    ≤ R)
    (hq : ∀ v, ‖Y.y v‖ ≤ R) (hG : 0 < G) (w : ℝ) (b : κ → PlanarTensorFamily A) (a : ι → PlanarTensorFamily A) (m : Matrix
        (Option κ) ι ℚ) :
    (adjoinIdentity s (fun o => o.elim (r'.up w) b) a m).ex F G ≤
      (adjoinIdentity s (fun o => o.elim (r.up (w + Y.flatValue F)) b) a m).ex F G * Real.exp (Real.pi * R *
          Real.log 2 / G) := by
  have h1 : ackMembership.T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (), one_ne_zero⟩
  have h2 : ackMembership.flatValue F = 0 := IteNeRightIffFlatTheory.subsingletonElimEq F ⟨Empty.elim⟩ h1
  have key := ex_mul_le_ex_up_val F (s := -s) (fun o : Option κ => o.elim (r.up w) b) Option.isSome
    (fun μ => cond μ ackMembership Y) (glue a) (fun α β => aevalIdentity_3 (β.2 = α.2) * m β.1 α.1)
    (by rintro (_ | i) (_ | j) v hvImpl; exacts [rfl, v.elim, absurd hvImpl Bool.false_ne_true, v.elim])
    (by rintro (_ | _); exacts [hY, h1]) hR (by rintro (_ | _) v; exacts [hq v, v.elim]) hG
  rw [← addZeroFinCasesGt, ← addZeroFinCasesGt, Fintype.card_bool, Nat.cast_ofNat] at key
  rw [adjoinIdentityEqAevalIdentity, adjoinIdentityEqAevalIdentity, WeightedLabelledTensor.expIdentity_8, WeightedLabelledTensor.expIdentity_8, mul_assoc]
  refine mul_le_mul_of_nonneg_left (((zXCondition_4 (relationReflTransGen ?_) (ZXCondition.reflImpl _) _).sumLeCard F hG).trans
      (key.trans
    (mul_le_mul_of_nonneg_right ((zXCondition_4 (relationReflTransGen ?_) (ZXCondition.reflImpl _) _).sumLeCard F hG) (Real.exp_pos
        _).le)))
    (Real.exp_pos _).le
  · rintro (_ | k)
    exacts [up_mulConst r Y w ▸ h.up le_rfl, zXCondition_mul_unit _]
  · rintro (_ | k)
    · exact addIdentity_22 r w _ ▸ ZXCondition.reflImpl _
    · simpa [PlanarTensorFamily.up, h2] using ZXCondition.reflImpl (b k)

end ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
