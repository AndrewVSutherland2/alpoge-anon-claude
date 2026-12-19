import Mathlib

/-!
# Bridge: the published statement `AbcInequalityRationals.Statement` implies the Formal Conjectures abc statements

* `FC.ABC`: copies of `ABC.radical`, `ABC.quality` and of the statements of `ABC.abc`,
  `ABC.abc.variants.lt_constant_mul`, `ABC.abc.variants.quality` from
  FormalConjectures/Wikipedia/ABC.lean (google-deepmind/formal-conjectures, commit dafc97c4;
  each sorry'd theorem turned into a `def … : Prop`, its binders into `∀`/`→`; block identical to the one in
  ManyTermAbcBridge.lean). No adjustment was needed.
* `AbcInequalityRationals`: copy of statements/AbcInequalityRationals.lean, one of the 41 published statements
  (proved in project 11), without its last declaration, the placeholder theorem `statement`.

The statement says that for every `n` and all coprime `a + b = c`, `c ≤ K · rad(abc) ^ (1 + 1/(n + 1))` with
`K = tower 3 (12 n + 90)`. Given `ε > 0`, take `n` with `1/(n + 1) < ε`: as `rad(abc) ≥ 1`, this gives
`c < (K + 1) · rad(abc) ^ (1 + ε)`, which is `lt_constant_mul`. Applied with `ε/2` it gives `rad(abc) ^ (ε/2) < K`
for every triple with `rad(abc) ^ (1 + ε) < c`, which bounds the radical and then `c`: that is `abc`. The quality
form follows from `abc`. Formal Conjectures asks for `{a, b, c}` pairwise coprime, which gives `a.Coprime b`.

ManyTermAbcBridge.lean proves the same three statements from the further theorem `ManyTermAbc`.
-/

namespace FC.ABC

/--
The radical of `n` denoted is the product of the distinct prime factors of `n`.
-/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/--
Quality `q(a, b, c)` of the triple `(a, b, c)` is defined as `q(a,b,c) = log (c) / log (rad(abc))`.
-/
noncomputable def quality (a b c : ℕ) : ℝ := (c : ℝ).log / (radical <| a * b * c : ℝ).log

/--
For every positive real number `ε`, there exist only finitely many triples `(a, b, c)` of coprime positive integers, with `a + b = c`, such that `c > rad(abc)^(1+ε)`
-/
def abc_statement : Prop := ∀ ε : ℝ, 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite

/--
For every positive real number ε, there exists a constant `K_ε` such that for all triples (a, b, c) of coprime positive integers, with a + b = c we have `c < K_ε rad(abc)^(1+ε)`.
-/
def lt_constant_mul_statement : Prop := ∀ ε : ℝ, 0 < ε → ∃ K,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ)^(1 + ε)

/--
For every positive real number ε, there exist only finitely many triples `(a, b, c)` of coprime positive integers with `a + b = c` such that `q(a, b, c) > 1 + ε`.
-/
def quality_statement : Prop := ∀ ε : ℝ, 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ quality a b c > (1 + ε)}.Finite

end FC.ABC

section StatementCopy

-- Copy of statements/AbcInequalityRationals.lean of the repository (sha256 3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af), without its import line and without its last declaration, the placeholder theorem `statement`.
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace AbcInequalityRationals

section

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

end AbcStatement

end

section

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

end

section

namespace AbcStatement

def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

end AbcStatement

end

def Statement : Prop :=
  AbcStatement.AbcInequality

end AbcInequalityRationals

end StatementCopy

namespace ABCBridge

open AbcInequalityRationals AbcInequalityRationals.AbcStatement

/-- The two radicals agree. -/
theorem radical_eq (n : ℕ) : FC.ABC.radical n = naturalRadical n := rfl

theorem one_le_radical (n : ℕ) : (1 : ℝ) ≤ (FC.ABC.radical n : ℝ) := by
  have : 0 < FC.ABC.radical n :=
    Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast this

/-- Pairwise coprimality of `{a, b, c}` with `a + b = c`, `0 < a` gives `a.Coprime b`
(also when `a = b`, where the set collapses to `{a, 2a}` and coprimality forces `a = 1`). -/
theorem coprime_of_pairwise {a b c : ℕ} (ha : 0 < a)
    (hp : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime) (habc : a + b = c) : a.Coprime b := by
  by_cases hab : a = b
  · subst hab
    have hac : a ≠ c := by omega
    have h1 : a.Coprime c := hp (by simp) (by simp) hac
    have h2 : a = 1 := Nat.Coprime.eq_one_of_dvd h1 ⟨2, by omega⟩
    rw [h2]
    exact Nat.coprime_one_left _
  · exact hp (by simp) (by simp) hab

/-- A. The published statement implies `ABC.abc.variants.lt_constant_mul`. -/
theorem fc_lt_constant_mul_of_alpoge (h : AbcInequalityRationals.Statement) :
    FC.ABC.lt_constant_mul_statement := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨((tower 3 (12 * n + 90) : ℕ) : ℝ) + 1, ?_⟩
  intro a b c ha hb hc hp habc
  have hcop := coprime_of_pairwise ha hp habc
  have h1 : (c : ℝ) ≤ ((tower 3 (12 * n + 90) : ℕ) : ℝ) *
      (FC.ABC.radical (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) := h n a b c ha hb hcop habc
  have hr := one_le_radical (a * b * c)
  have hT : (0 : ℝ) ≤ ((tower 3 (12 * n + 90) : ℕ) : ℝ) := Nat.cast_nonneg _
  generalize ((tower 3 (12 * n + 90) : ℕ) : ℝ) = T at *
  generalize (FC.ABC.radical (a * b * c) : ℝ) = r at *
  have hpos : 0 < r ^ (1 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hle : r ^ (1 + 1 / ((n : ℝ) + 1)) ≤ r ^ (1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  calc (c : ℝ) ≤ T * r ^ (1 + 1 / ((n : ℝ) + 1)) := h1
    _ ≤ T * r ^ (1 + ε) := mul_le_mul_of_nonneg_left hle hT
    _ < (T + 1) * r ^ (1 + ε) := by linarith

/-- B. The published statement implies `ABC.abc` (finiteness). -/
theorem fc_abc_of_alpoge (h : AbcInequalityRationals.Statement) : FC.ABC.abc_statement := by
  intro ε hε
  obtain ⟨K, hK⟩ := fc_lt_constant_mul_of_alpoge h (ε / 2) (by positivity)
  refine ((Set.finite_Iio ⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊).prod
    ((Set.finite_Iio ⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊).prod
      (Set.finite_Iio ⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊))).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hp, habc, hlt⟩
  have h2 := hK a b c ha hb hc hp habc
  have hr := one_le_radical (a * b * c)
  generalize (FC.ABC.radical (a * b * c) : ℝ) = r at *
  have hr0 : 0 < r := by linarith
  have hsplit : r ^ (1 + ε) = r ^ (1 + ε / 2) * r ^ (ε / 2) := by
    rw [← Real.rpow_add hr0]; ring_nf
  have hx : 0 < r ^ (1 + ε / 2) := Real.rpow_pos_of_pos hr0 _
  have hy : 0 < r ^ (ε / 2) := Real.rpow_pos_of_pos hr0 _
  have hKy : r ^ (ε / 2) < K := by
    have : r ^ (1 + ε / 2) * r ^ (ε / 2) < r ^ (1 + ε / 2) * K := by
      rw [← hsplit, mul_comm _ K]; linarith
    exact lt_of_mul_lt_mul_left this hx.le
  have hK0 : 0 < K := by linarith
  have hrK : r ≤ K ^ (2 / ε) := by
    have h3 : (r ^ (ε / 2)) ^ (2 / ε) ≤ K ^ (2 / ε) :=
      Real.rpow_le_rpow hy.le hKy.le (by positivity)
    rwa [← Real.rpow_mul hr0.le, show ε / 2 * (2 / ε) = 1 by field_simp, Real.rpow_one] at h3
  have hcB : (c : ℝ) < K * (K ^ (2 / ε)) ^ (1 + ε / 2) := by
    have : r ^ (1 + ε / 2) ≤ (K ^ (2 / ε)) ^ (1 + ε / 2) :=
      Real.rpow_le_rpow hr0.le hrK (by positivity)
    calc (c : ℝ) < K * r ^ (1 + ε / 2) := h2
      _ ≤ K * (K ^ (2 / ε)) ^ (1 + ε / 2) := mul_le_mul_of_nonneg_left this hK0.le
  have hcN : c < ⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊ := by
    have : (c : ℝ) < (⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊ : ℝ) :=
      lt_of_lt_of_le hcB (Nat.le_ceil _)
    exact_mod_cast this
  simp only [Set.mem_prod, Set.mem_Iio]
  omega

/-- C. The published statement implies `ABC.abc.variants.quality`. -/
theorem fc_quality_of_alpoge (h : AbcInequalityRationals.Statement) :
    FC.ABC.quality_statement := by
  intro ε hε
  refine (fc_abc_of_alpoge h ε hε).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hp, habc, hq⟩
  refine ⟨ha, hb, hc, hp, habc, ?_⟩
  have hr := one_le_radical (a * b * c)
  unfold FC.ABC.quality at hq
  generalize (FC.ABC.radical (a * b * c) : ℝ) = r at *
  have hr0 : 0 < r := by linarith
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  rcases (Real.log_nonneg hr).eq_or_lt with h0 | h0
  · rw [← h0, div_zero] at hq
    linarith
  · have h1 : (1 + ε) * Real.log r < Real.log c := (lt_div_iff₀ h0).mp hq
    calc r ^ (1 + ε) = Real.exp (Real.log r * (1 + ε)) := Real.rpow_def_of_pos hr0 _
      _ < Real.exp (Real.log c) := Real.exp_lt_exp.mpr (by linarith)
      _ = c := Real.exp_log hc0

end ABCBridge

#print FC.ABC.lt_constant_mul_statement
#print axioms ABCBridge.fc_lt_constant_mul_of_alpoge
#print axioms ABCBridge.fc_abc_of_alpoge
#print axioms ABCBridge.fc_quality_of_alpoge
