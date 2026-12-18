import P.DiophantineApplications.DirectionalValuations.ValuationIdentityEqToFinset

namespace Arithmetic.LevelSeven
open Arithmetic.ValuationComplexes Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem DualNumberInProof.eqOrNeZeroLtIffLt {p : ℕ} (S : DirectionalSystem p K F D) (d : S.Dir) {g h : F} (H : S.baseValuation g < S.baseValuation h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [primrecSuccIff (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.ord_baseValuation_eq_zero, S.ord_baseValuation_eq_zero]; exact lt_irrefl _)

theorem valueEqZero_106 {ι : Type} {f : ι → ℤ} (hf : f.support.Finite) (h0 : ∀ i, 0 ≤ f i) (hs : ∑ᶠ i, f i ≤ 0)
    (i : ι) : f i = 0 :=
  le_antisymm ((single_le_finsum i hf h0).trans hs) (h0 i)

variable {B : Set F} {T : (F → F) → (F → F) → Set F} (C : ValuationEvalCondition D B T)

theorem ValuationEvalCondition.cardBound (P : C.V → Prop) (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) :
    P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem ValuationEvalCondition.max (val : (Σ x, (C.S x).Dir) → Γ) (b : ℝ → Prop) (hb : ∀ r s, b r → r ≤ s → b s)
    (h1 : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (logSize (val ⟨x, d⟩)) → (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ logSize (val ⟨x, d'⟩) = logSize (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ ord (val ⟨x, d'⟩)) → ∀ d', ord (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ logSize (val e') = logSize (val e) - l * ord (val e))
    (h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ ord (val e)) {e0} (n0 : val e0 ≠ 0) (b0Impl : b (logSize (val e0))) :
    ∃ Y, Y ≠ 0 ∧ ord Y = 0 ∧ ∀ e, val e = Y := by
  have := C.finite
  let A : Set C.V := {x | ∃ d, val ⟨x, d⟩ ≠ 0 ∧ b (logSize (val ⟨x, d⟩))}
  let m : C.V → ℝ := fun x => if h : x ∈ A then logSize (val ⟨x, h.choose⟩) else 0
  have hm : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (logSize (val ⟨x, d⟩)) → m x = logSize (val ⟨x, d⟩) := fun x d n c => by
    have h : x ∈ A := ⟨d, n, c⟩
    simp only [m, dif_pos h]
    exact ((h1 x d n c).1 _).2
  obtain ⟨x0, ⟨d0, n1, b1Impl⟩, hx⟩ := Set.exists_max_image A m (Set.toFinite _) ⟨e0.1, e0.2, n0, b0Impl⟩
  rw [hm x0 d0 n1 b1Impl] at hx
  set M := logSize (val ⟨x0, d0⟩)
  have top : ∀ x, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ logSize (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ logSize (val ⟨x, d⟩) = M ∧ ord (val ⟨x, d⟩) = 0 := by
    rintro x ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x d n (c ▸ b1Impl)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    rcases h3 ⟨x, d'⟩ with ⟨e', he⟩ | h
    · obtain ⟨n', l, hl, el⟩ := h2 _ _ he (p d').1
      by_contra hn
      have : (ord (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < logSize (val e') := by rw [el, (p d').2, c]; nlinarith
      have bbImpl := hb _ _ b1Impl lt.le
      exact absurd (hm e'.1 e'.2 n' bbImpl ▸ hx e'.1 ⟨e'.2, n', bbImpl⟩) (not_le.2 lt)
    · exact h
  have all := C.cardBound (fun x => ∃ d, val ⟨x, d⟩ ≠ 0 ∧ logSize (val ⟨x, d⟩) = M) (fun e e' he h => by
    obtain ⟨n, c, o⟩ := top _ h e.2
    obtain ⟨n', l, -, el⟩ := h2 _ _ he n
    exact ⟨e'.2, n', by rw [el, show ord (val e) = 0 from o, show logSize (val e) = M from c]; simp⟩) ⟨d0, n1, rfl⟩
  have starIdentitySubEqAddNeg := (top _ (all x0) d0).2.2
  exact ⟨_, n1, starIdentitySubEqAddNeg, fun e => have ⟨n, c, o⟩ := top _ (all e.1) e.2; aEqB_8 n n1 c (o.trans starIdentitySubEqAddNeg.symm)⟩

theorem ValuationEvalCondition.subLtOne_2 {e e'} (he : C.Edge e e') {g : F} (hg : g ∈ T ((C.S e.1).δ e.2) (C.q e.1 e.2))
    (n : (C.S e.1).w e.2 g ≠ 0) : (C.S e'.1).w e'.2 g ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      logSize ((C.S e'.1).w e'.2 g) = logSize ((C.S e.1).w e.2 g) - l * ord ((C.S e.1).w e.2 g) :=
  have ⟨_, _, l, hl, h⟩ := C.edge e e' he
  ⟨by simpa using n, l, hl, (h g hg).2.1⟩

theorem FourTermSolution.cardLeFactorial {u : Fin 4 → F} (s : FourTermSolution D u) (σ : Equiv.Perm (Fin 4)) : FourTermSolution D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  atTopAlgebraMap := have ⟨i, j, h⟩ := s.atTopAlgebraMap; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem ValuationEvalCondition.differentiableOnGtFderiv {u : Fin 4 → F} (s : FourTermSolution D u) (hB : baseSet u ⊆ B) (x : C.V) : Nonempty (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.atTopAlgebraMap
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  C.cardBound (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem prodIdentity_10 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E : F) :
    isUnitIffEval w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold isUnitIffEval
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring

end Arithmetic.LevelSeven
