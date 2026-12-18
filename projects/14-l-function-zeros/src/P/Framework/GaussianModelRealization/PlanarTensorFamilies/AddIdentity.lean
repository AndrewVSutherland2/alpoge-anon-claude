module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.PlanarTensorFamily

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagTransposeTransposeTheory

variable {C R A B : Type}

theorem aIdentity_100 (a : Tag C) : a.neg.neg = a := Tag.ext rfl (neg_neg a.h)

theorem matrixTransposeTransposeEq (r : CardMonoCondition C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R)
    (a : ι → Tag C) (m : Matrix κ ι ℚ) : r.matrixGeneralLinearGroup.matrixGeneralLinearGroup.N b a m = r.N b a m := by
  simp only [PreorderMatrixColTagData.tagIdentity, Function.comp_def, aIdentity_100, Matrix.transpose_transpose]

theorem tagTranspose_2 {r : CardMonoCondition C R} {τ t₀ : R} (h : r.TagMatrixCondition_2 τ t₀) : r.matrixGeneralLinearGroup.TagMatrixCondition τ t₀ := by
  intro ι κ _ _ b a m x
  have e (u : R) : Tag.neg ∘ (fun o : Option ι => o.elim ⟨u, x⟩ a) =
      fun o => o.elim ⟨u, -x⟩ (Tag.neg ∘ a) := by
    funext o; cases o <;> rfl
  rw [PreorderMatrixColTagData.tagIdentity, PreorderMatrixColTagData.tagIdentity, e, e]
  exact h _ _ _ _

theorem tagEq_3 (e : PlanarTensorFamily A) (c : ℝ) : (e.up c).reflectLabels = e.reflectLabels.up c := rfl

theorem evalIffIdentity_5 (e : PlanarTensorFamily A) (c t : ℝ) : (e.up c).rescale t = (e.rescale t).up (t * c) := by
  simp only [PlanarTensorFamily.up, PlanarTensorFamily.rescale, mul_add]; rfl

theorem evalIffIdentity (e : PlanarTensorFamily A) (s t : ℝ) : (e.rescale s).rescale t = e.rescale (t * s) := by
  simp only [PlanarTensorFamily.rescale, smul_smul, mul_assoc]

theorem evalIffIdentity_2 (e : PlanarTensorFamily A) (f : PlanarTensorFamily B) (t : ℝ) :
    (e.mul f).rescale t = (e.rescale t).mul (f.rescale t) := by
  simp only [PlanarTensorFamily.rescale, PlanarTensorFamily.mul, mul_add]
  congr 1 <;> funext l <;> cases l <;> rfl

theorem addIdentity_230 (e : PlanarTensorFamily A) (f : PlanarTensorFamily B) (c d : ℝ) :
    (e.up c).mul (f.up d) = (e.mul f).up (c + d) := by
  simp only [PlanarTensorFamily.up, PlanarTensorFamily.mul, add_add_add_comm]; rfl

end ArithmeticProofFramework.FlatRealization.TagTransposeTransposeTheory
