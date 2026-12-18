import Mathlib

/-!
# Bridge: the published statement `ExtendedRiemannHypothesis.Statement` implies the Formal Conjectures statement
# `ERH.extended_riemann_hypothesis`

The statement gives, for every number field `F : Type`, an entire function `Z₀` with `Z₀ s = (s - 1) ζ_F(s)` for
`1 < Re s` whose zeros with `0 < Re s` lie on `Re s = 1/2`. Formal Conjectures asks that every zero `s` with
`0 < Re s < 1` of every `Z` holomorphic on `ℂ ∖ {1}` that agrees with `ζ_K` on `1 < Re s` have `Re s = 1/2`.
Such a `Z` agrees with `s ↦ Z₀ s / (s - 1)` on `ℂ ∖ {1}` (identity theorem on this connected open set), so its
zeros there are zeros of `Z₀`. This gives `fc_extendedRiemannHypothesis_type_of_alpoge`, for number fields
`K : Type`.

Formal Conjectures states the conjecture for `K : Type*`, in every universe, while the statement quantifies only
over `F : Type`. A number field `K : Type u` is isomorphic to `AdjoinRoot (minpoly ℚ α) : Type` for a primitive
element `α` (`AdjoinRoot (minpoly ℚ α) ≃ ℚ⟮α⟯ = K`), and a ring isomorphism `K ≃+* L` does not change
`NumberField.dedekindZeta`: it restricts to the rings of integers, `comap` along it is a bijection between their
ideals, and it preserves `Ideal.absNorm` (the index of the ideal as an additive subgroup), so the coefficients
`#{I : absNorm I = n}` of the two Dirichlet series agree. This gives `fc_extended_riemann_hypothesis_of_alpoge`,
the Formal Conjectures statement in every universe.

Sources:
* `FC.ERH`: copies of `ERH.IsDedekindZeta`, `ERH.ExtendedRiemannHypothesis` and of the statement of
  `ERH.extended_riemann_hypothesis` from FormalConjectures/Millennium/RiemannHypothesis.lean
  (google-deepmind/formal-conjectures, commit dafc97c4; the sorry'd theorem turned into a `def … : Prop`). One
  adjustment: the universe of `K`, left anonymous by the theorem's binder `(K : Type*)`, is named `u`, so that
  `extended_riemann_hypothesis_statement.{u}` says which universe it speaks of. The two definitions are copied
  unchanged.
* `ExtendedRiemannHypothesis`: copy of statements/ExtendedRiemannHypothesis.lean, one of the 41 published
  statements (proved in project 14), without its last declaration, the placeholder theorem `statement`.
-/

namespace FC.ERH

/-- `Z` is a Dedekind zeta function of the number field `K`: it is holomorphic away from $s = 1$
and agrees with the Dedekind zeta series of `K` on $\operatorname{Re} s > 1$, where that series
converges. Such a `Z` is uniquely determined on $\mathbb{C} \setminus \{1\}$.

Mathlib's `NumberField.dedekindZeta` is only the Dirichlet series. Outside
$\operatorname{Re} s > 1$ it takes the junk value $0$, so we quantify over continuations
instead. -/
def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

/-- The **Extended Riemann Hypothesis** for a number field $K$: every zero of (the analytic
continuation of) the Dedekind zeta function $\zeta_K$ in the critical strip
$0 < \operatorname{Re} s < 1$ has real part $\frac{1}{2}$. -/
def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

/-- The **Extended Riemann Hypothesis**: for every number field $K$, all zeros of the Dedekind
zeta function $\zeta_K$ in the critical strip $0 < \operatorname{Re} s < 1$ have real part
$\frac{1}{2}$. -/
def extended_riemann_hypothesis_statement.{u} : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K], ExtendedRiemannHypothesis K

end FC.ERH

section StatementCopy

-- Copy of statements/ExtendedRiemannHypothesis.lean of the repository (sha256 babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f), without its import line and without its last declaration, the placeholder theorem `statement`.
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ExtendedRiemannHypothesis

def Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

end ExtendedRiemannHypothesis

end StatementCopy

namespace ERHBridge

open NumberField

/-- Identity theorem on `ℂ ∖ {1}`: two functions holomorphic on `{1}ᶜ` which agree with a common
function `g` on the half-plane `1 < re s` agree on all of `{1}ᶜ`. -/
theorem eqOn_compl_one (g Z W : ℂ → ℂ)
    (hZ : DifferentiableOn ℂ Z {1}ᶜ) (hZg : ∀ s : ℂ, 1 < s.re → Z s = g s)
    (hW : DifferentiableOn ℂ W {1}ᶜ) (hWg : ∀ s : ℂ, 1 < s.re → W s = g s) :
    Set.EqOn Z W {1}ᶜ := by
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hpre : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    simp
  have hU : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  refine (hZ.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    (hW.analyticOnNhd hopen) hpre h2 ?_
  filter_upwards [hU] with s hs
  rw [hZg s hs, hWg s hs]

/-- A. The published statement implies `ERH.ExtendedRiemannHypothesis K` for every number field `K : Type`. -/
theorem fc_extendedRiemannHypothesis_type_of_alpoge (h : ExtendedRiemannHypothesis.Statement)
    (K : Type) [Field K] [NumberField K] : FC.ERH.ExtendedRiemannHypothesis K := by
  obtain ⟨Z₀, hZ₀, hZ₀eq, hzero⟩ := h K
  rintro Z ⟨hZ, hZeq⟩ s hs0 hs1 hZs
  have hs : s ∈ ({1}ᶜ : Set ℂ) := by
    rintro rfl
    simp at hs1
  have hW : DifferentiableOn ℂ (fun s : ℂ ↦ Z₀ s / (s - 1)) {1}ᶜ := by
    intro t ht
    have ht' : t - 1 ≠ 0 := sub_ne_zero.mpr ht
    exact ((hZ₀ t).div ((differentiableAt_id).sub_const 1) ht').differentiableWithinAt
  have hWeq : ∀ t : ℂ, 1 < t.re →
      (fun s : ℂ ↦ Z₀ s / (s - 1)) t = NumberField.dedekindZeta K t := by
    intro t ht
    have ht' : t - 1 ≠ 0 := by
      intro h0
      rw [sub_eq_zero.mp h0] at ht
      simp at ht
    simp only [hZ₀eq t ht]
    field_simp
  have key := eqOn_compl_one (NumberField.dedekindZeta K) Z _ hZ hZeq hW hWeq hs
  have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  refine hzero s hs0 ?_
  have : Z₀ s / (s - 1) = 0 := by rw [← hZs]; exact key.symm
  simpa [hs'] using this

/-- A ring isomorphism of number fields `e : K ≃+* L` preserves absolute norms: the ideal `J` of `𝓞 L` and its
preimage under the induced isomorphism `𝓞 K ≃+* 𝓞 L` have the same index. -/
theorem absNorm_comap_mapRingEquiv {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (e : K ≃+* L) (J : Ideal (𝓞 L)) :
    Ideal.absNorm (J.comap (RingOfIntegers.mapRingEquiv e)) = Ideal.absNorm J := by
  let f : 𝓞 K →+ 𝓞 L := (RingOfIntegers.mapRingEquiv e).toAddEquiv.toAddMonoidHom
  have hJ : (J.comap (RingOfIntegers.mapRingEquiv e)).toAddSubgroup = J.toAddSubgroup.comap f :=
    AddSubgroup.ext fun _ ↦ Iff.rfl
  rw [Ideal.absNorm_eq_index, Ideal.absNorm_eq_index, hJ]
  exact AddSubgroup.index_comap_of_surjective _ (RingOfIntegers.mapRingEquiv e).surjective

/-- The Dedekind zeta function is invariant under ring isomorphisms of number fields (`K` and `L` may lie in
different universes). -/
theorem dedekindZeta_eq_of_ringEquiv {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (e : K ≃+* L) : dedekindZeta K = dedekindZeta L := by
  funext s
  unfold dedekindZeta
  congr 1
  funext n
  congr 1
  refine (Nat.card_congr ((RingOfIntegers.mapRingEquiv e).idealComapOrderIso.toEquiv.subtypeEquiv
    fun J ↦ ?_)).symm
  change _ ↔ Ideal.absNorm (J.comap (RingOfIntegers.mapRingEquiv e)) = n
  rw [absNorm_comap_mapRingEquiv]

/-- `ERH.ExtendedRiemannHypothesis` transfers along a ring isomorphism of number fields. -/
theorem extendedRiemannHypothesis_of_ringEquiv {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] (e : K ≃+* L) (hK : FC.ERH.ExtendedRiemannHypothesis K) :
    FC.ERH.ExtendedRiemannHypothesis L := by
  intro Z hZ
  exact hK Z ⟨hZ.1, fun s hs ↦ by rw [hZ.2 s hs, dedekindZeta_eq_of_ringEquiv e]⟩

/-- B. The published statement implies `ERH.extended_riemann_hypothesis` in every universe: a number field
`K : Type u` with primitive element `α` is isomorphic to `AdjoinRoot (minpoly ℚ α) : Type`, to which A applies. -/
theorem fc_extended_riemann_hypothesis_of_alpoge.{u} (h : ExtendedRiemannHypothesis.Statement) :
    FC.ERH.extended_riemann_hypothesis_statement.{u} := by
  intro K _ _
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have : Fact (Irreducible (minpoly ℚ α)) := ⟨minpoly.irreducible hint⟩
  let e : AdjoinRoot (minpoly ℚ α) ≃+* K :=
    ((IntermediateField.adjoinRootEquivAdjoin ℚ hint).trans
      ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)).toRingEquiv
  exact extendedRiemannHypothesis_of_ringEquiv e
    (fc_extendedRiemannHypothesis_type_of_alpoge h (AdjoinRoot (minpoly ℚ α)))

end ERHBridge

#print FC.ERH.extended_riemann_hypothesis_statement
#print axioms ERHBridge.fc_extendedRiemannHypothesis_type_of_alpoge
#print axioms ERHBridge.fc_extended_riemann_hypothesis_of_alpoge
