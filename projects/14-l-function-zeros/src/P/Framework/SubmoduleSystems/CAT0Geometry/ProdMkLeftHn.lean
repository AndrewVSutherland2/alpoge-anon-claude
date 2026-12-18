module

public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace RadialMetricAction
variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {n n' x y z : X}

private theorem matrixBound_284 (z x y : X) : conePairing x z + conePairing y z ≤ conePairing (x ⊞₂ y) z := by
  simpa only [matrixIdentity _ z] using RadialMetricAction.matrixBound z x y

private theorem powLeftInjValueNonnegEq {x y : X} (h : radius x ^ 2 = radius y ^ 2) : radius x = radius y :=
  (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 h

theorem matrixIdentity_21 (h : n ⊞₂ n' = 0) :
    radius n' = radius n ∧ conePairing n n' = -radius n ^ 2 ∧ dist n n' = 2 * radius n := by
  have h1 : radius n' = radius n := by rw [← distIdentity_4 n n', h]; rfl
  have h2 : conePairing n n' = -radius n ^ 2 := by
    have e := powEqMatrix n n'
    norm_num [h, h1] at e; linarith
  refine ⟨h1, h2, (pow_left_inj₀ dist_nonneg (by linarith [valueNonneg n]) two_ne_zero).1 ?_⟩
  rw [integrableOnEqIoi, h1, h2]; ring

theorem valueEqZero_68 (h : radius n' = radius n) (h' : conePairing n n' ≤ -radius n ^ 2) : n ⊞₂ n' = 0 := by
  refine (wIdentity (w := 0) (by simp [valueNonneg]) ?_).symm
  rw [matrixEqZero_2, matrixEqZero_2, powEqMatrix, h]; linarith

theorem valueEqZero_12 (h : n ⊞₂ n' = 0) (a : ℝ≥0) : a • n ⊞₂ a • n' = 0 := by
  rw [← boxIdentity, h, valueEqZero_10]

theorem matrixNonpos_2 (h : n ⊞₂ n' = 0) (z : X) : conePairing z n + conePairing z n' ≤ 0 := by
  simpa [h] using RadialMetricAction.matrixBound z n n'

theorem ConePairingsCancelAt.symm (h : ConePairingsCancelAt n n' z) : ConePairingsCancelAt n' n z := (add_comm _ _).trans h

theorem evalIff_2 (n n' : X) : ConePairingsCancelAt n n' 0 := by simp [ConePairingsCancelAt]

theorem matrixIdentitySmul (h : n ⊞₂ n' = 0) : ConePairingsCancelAt n n' n := by
  simp [ConePairingsCancelAt, matrixEqPow, (matrixIdentity_21 h).2.1]

theorem ConePairingsCancelAt.smul (hz : ConePairingsCancelAt n n' z) (a : ℝ≥0) : ConePairingsCancelAt n n' (a • z) := by
  simp_all [ConePairingsCancelAt, matrixIdentity_4, ← mul_add]

theorem ConePairingsCancelAt.stepCondition (hz : ConePairingsCancelAt n n' z) (a : ℝ≥0) : ConePairingsCancelAt (a • n) (a • n') z := by
  simp_all [ConePairingsCancelAt, matrixIdentity_2, ← mul_add]

theorem ConePairingsCancelAt.box (h : n ⊞₂ n' = 0) (hx : ConePairingsCancelAt n n' x) (hy : ConePairingsCancelAt n n' y) : ConePairingsCancelAt n n' (x ⊞₂ y) := by
  unfold ConePairingsCancelAt at *
  linarith [matrixBound_284 n x y, matrixBound_284 n' x y, matrixNonpos_2 h (x ⊞₂ y)]

theorem isClosedInProof_6 (n n' : X) : IsClosed {z | ConePairingsCancelAt n n' z} :=
  isClosed_eq ((continuousGtMatrix.comp (.prodMk_left n)).add (continuousGtMatrix.comp (.prodMk_left n')))
    continuous_const

theorem isClosedProjIdentity (h : n ⊞₂ n' = 0) : IsCompleteCAT0.IsClosedConvexNonempty {z | ConePairingsCancelAt n n' z} :=
  ⟨isClosedInProof_6 n n',
    projIdentity_7 (fun a _ hz => ConePairingsCancelAt.smul hz a) (fun _ hx _ hy => ConePairingsCancelAt.box h hx hy),
    ⟨0, evalIff_2 n n'⟩⟩

theorem ConePairingsCancelAt.matrixIdentity_15 (h : n ⊞₂ n' = 0) (hx : ConePairingsCancelAt n n' x) (hy : ConePairingsCancelAt n n' y) :
    conePairing n (x ⊞₂ y) = conePairing n x + conePairing n y := by
  have hSubNeSubNeZero_7 := hx.box h hy
  unfold ConePairingsCancelAt at *
  rw [matrixIdentity n (x ⊞₂ y), matrixIdentity n x, matrixIdentity n y]
  linarith [matrixBound_284 n x y, matrixBound_284 n' x y]

theorem ConePairingsCancelAt.equivEqZero (h : n ⊞₂ n' = 0) (hx : ConePairingsCancelAt n n' x) : x ⊞₂ n ⊞₂ n' = x := by
  have h' : n' ⊞₂ n = 0 := boxMidIdentityEq n n' ▸ h
  obtain ⟨sqrtLog_7, hnn, -⟩ := matrixIdentity_21 h
  have e := ConePairingsCancelAt.matrixIdentity_15 h' hx.symm (matrixIdentitySmul h).symm
  unfold ConePairingsCancelAt at hx
  have sq : radius (x ⊞₂ n ⊞₂ n') ^ 2 = radius x ^ 2 := by
    rw [powEqMatrix, powEqMatrix, sqrtLog_7]; linarith [matrixIdentity (x ⊞₂ n) n', matrixIdentity n' x, matrixIdentity n' n]
  refine (wIdentity (powLeftInjValueNonnegEq sq).ge ?_).symm
  rw [sq]; linarith [RadialMetricAction.matrixBound x x n, matrixEqPow x]

theorem ConePairingsCancelAt.matrixBound (h : n ⊞₂ n' = 0) (hx : ConePairingsCancelAt n n' x) (hz : ConePairingsCancelAt n n' z) :
    conePairing z (x ⊞₂ n) = conePairing z x + conePairing z n := by
  have c := RadialMetricAction.matrixBound z (x ⊞₂ n) n'
  rw [hx.equivEqZero h] at c
  unfold ConePairingsCancelAt at hz
  linarith [RadialMetricAction.matrixBound z x n]

theorem ConePairingsCancelAt.distBound (h : n ⊞₂ n' = 0) (hx : ConePairingsCancelAt n n' x) (hy : ConePairingsCancelAt n n' y) :
    dist (x ⊞₂ n) (y ⊞₂ n) = dist x y := by
  refine le_antisymm (by simpa using RadialMetricAction.distBound x n y n) ?_
  simpa [hx.equivEqZero h, hy.equivEqZero h] using RadialMetricAction.distBound (x ⊞₂ n) n' (y ⊞₂ n) n'

theorem ConePairingsCancelAt.elimInProof (h : n ⊞₂ n' = 0) (hx : ConePairingsCancelAt n n' x) (hy : ConePairingsCancelAt n n' y) :
    x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) := by
  have e1 := ConePairingsCancelAt.matrixIdentity_15 h hx hy
  have e2 := ConePairingsCancelAt.matrixBound h hy hx
  have := powEqMatrix (x ⊞₂ y) n
  have := powEqMatrix x y
  have := matrixIdentity (x ⊞₂ y) n
  have := matrixIdentity n x
  have := matrixIdentity n y
  have sq : radius (x ⊞₂ y ⊞₂ n) ^ 2 = radius (x ⊞₂ (y ⊞₂ n)) ^ 2 := by
    linarith [powEqMatrix x (y ⊞₂ n), powEqMatrix y n]
  refine wIdentity (powLeftInjValueNonnegEq sq).le ?_
  rw [← sq]
  linarith [matrixIdentity (x ⊞₂ y ⊞₂ n) x, RadialMetricAction.matrixBound x (x ⊞₂ y) n, RadialMetricAction.matrixBound x x y, matrixEqPow x,
    matrixIdentity (x ⊞₂ y ⊞₂ n) (y ⊞₂ n), RadialMetricAction.matrixBound (y ⊞₂ n) (x ⊞₂ y) n, RadialMetricAction.matrixBound (y ⊞₂ n) x y,
    matrixIdentity (y ⊞₂ n) x, matrixIdentity (y ⊞₂ n) y, RadialMetricAction.matrixBound y y n, matrixEqPow y,
    matrixIdentity (y ⊞₂ n) n, RadialMetricAction.matrixBound n y n, matrixEqPow n]

theorem ConePairingsCancelAt.addIdentity_25 (h : n ⊞₂ n' = 0) (hx : ConePairingsCancelAt n n' x) (a b : ℝ≥0) :
    x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n ∧ x ⊞₂ (a + b) • n ⊞₂ b • n' = x ⊞₂ a • n := by
  have hb := valueEqZero_12 h b
  have hxb : ConePairingsCancelAt (b • n) (b • n') x := hx.stepCondition b
  have hab : ConePairingsCancelAt (b • n) (b • n') (a • n) := ((matrixIdentitySmul h).smul a).stepCondition b
  have first : x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n := by
    rw [hxb.elimInProof hb hab, addIdentity_5]
  exact ⟨first, first ▸ (hxb.box hb hab).equivEqZero hb⟩

theorem matrixIdentityHnEq {m m' : X} (h : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (h₁ : ConePairingsCancelAt n n' m)
    (h₂ : ConePairingsCancelAt n n' m') :
    (m ⊞₂ n) ⊞₂ (m' ⊞₂ n') = 0 ∧ ∀ z, ConePairingsCancelAt n n' z → ConePairingsCancelAt m m' z → ConePairingsCancelAt (m ⊞₂ n) (m' ⊞₂ n') z := by
  have h' : n' ⊞₂ n = 0 := boxMidIdentityEq n n' ▸ h
  have hn := matrixIdentitySmul h
  obtain ⟨nn, starNeZero, -⟩ := matrixIdentity_21 h
  obtain ⟨mm, hMatrixIdentity_254, -⟩ := matrixIdentity_21 hm
  have k : conePairing n m + conePairing n m' = 0 := by rw [← ConePairingsCancelAt.matrixIdentity_15 h h₁ h₂, hm, matrixEqZero]
  have e₁ : conePairing m n + conePairing m n' = 0 := h₁
  have e₂ : conePairing m' n + conePairing m' n' = 0 := h₂
  have sq : radius (m' ⊞₂ n') ^ 2 = radius (m ⊞₂ n) ^ 2 := by
    rw [powEqMatrix, powEqMatrix, nn, mm]; linarith [matrixIdentity m' n, matrixIdentity n m]
  have f1 := ConePairingsCancelAt.matrixBound h h₁ h₂
  have f2 := ConePairingsCancelAt.matrixBound h' h₂.symm (h₁.box h hn).symm
  have f3Impl := ConePairingsCancelAt.matrixIdentity_15 h' h₁.symm hn.symm
  refine ⟨valueEqZero_68 (powLeftInjValueNonnegEq sq) ?_, ?_⟩
  · linarith [powEqMatrix m n, matrixIdentity (m ⊞₂ n) m', matrixIdentity (m ⊞₂ n) n', matrixIdentity m' m,
      matrixIdentity n' n, matrixIdentity n' m, matrixIdentity n m, matrixIdentity n m']
  · intro z hz hz'
    rw [ConePairingsCancelAt, ConePairingsCancelAt.matrixBound h h₁ hz, ConePairingsCancelAt.matrixBound h' h₂.symm hz.symm]
    unfold ConePairingsCancelAt at hz hz'
    linarith
end RadialMetricAction

end ArithmeticProofFramework
