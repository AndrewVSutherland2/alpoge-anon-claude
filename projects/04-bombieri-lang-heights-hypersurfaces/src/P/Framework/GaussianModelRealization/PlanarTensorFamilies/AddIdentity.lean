module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.PlanarTensorFamily

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagTransposeTransposeTheory

variable {C R A B : Type}

theorem aIdentity_100 (a : Tag C) : a.neg.neg = a := by simp [Tag.neg]

theorem matrixTransposeTransposeEq (r : CardMonoCondition C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) : r.matrixGeneralLinearGroup.matrixGeneralLinearGroup.N b a m = r.N b a m := by
  rw [PreorderMatrixColTagData.tagIdentity, PreorderMatrixColTagData.tagIdentity, Matrix.transpose_transpose]
  congr 1 <;> funext _ <;> exact aIdentity_100 _

theorem tagTranspose_2 {r : CardMonoCondition C R} {τ t₀ : R} (h : r.TagMatrixCondition_2 τ t₀) : r.matrixGeneralLinearGroup.TagMatrixCondition τ t₀ := by
  intro ι κ _ _ b a m c
  rw [PreorderMatrixColTagData.tagIdentity, PreorderMatrixColTagData.tagIdentity]
  convert h (Tag.neg ∘ a) (Tag.neg ∘ b) m.transpose (-c) using 2 <;> funext o <;> cases o <;> rfl

theorem tagEq_3 (e : PlanarTensorFamily A) (c : ℝ) : (e.up c).reflectLabels = e.reflectLabels.up c := rfl

theorem evalIffIdentity_5 (e : PlanarTensorFamily A) (c t : ℝ) : (e.up c).rescale t = (e.rescale t).up (t * c) := by
  simp only [PlanarTensorFamily.up, PlanarTensorFamily.rescale, mul_add]
  rfl

theorem evalIffIdentity (e : PlanarTensorFamily A) (s t : ℝ) : (e.rescale s).rescale t = e.rescale (t * s) := by
  simp only [PlanarTensorFamily.rescale, smul_smul, mul_assoc]

theorem evalIffIdentity_2 (e : PlanarTensorFamily A) (f : PlanarTensorFamily B) (t : ℝ) : (e.mul f).rescale t = (e.rescale t).mul (f.rescale t) := by
  simp only [PlanarTensorFamily.rescale, PlanarTensorFamily.mul, mul_add]
  congr 1 <;> funext l <;> cases l <;> rfl

theorem addIdentity_230 (e : PlanarTensorFamily A) (f : PlanarTensorFamily B) (c d : ℝ) : (e.up c).mul (f.up d) = (e.mul f).up (c + d) := by
  simp only [PlanarTensorFamily.up, PlanarTensorFamily.mul]
  congr 1
  ring

end ArithmeticProofFramework.FlatRealization.TagTransposeTransposeTheory
