import P.DiophantineApplications.DirectionalValuations.Local

noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.ValuationComplexes Arithmetic.PadicValuationGraphs IntermediateField


namespace inlPrimrecSucc

theorem unfoldPrimrecSuccEq {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : logSize γ = logSize γ')
    (ho : ord γ = ord γ') : γ = γ' := by
  unfold logSize at hl
  unfold ord at ho
  rw [dif_neg h0, dif_neg h1] at hl ho
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_unzero h1]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by linarith)

theorem oNonneg {A A' M len : ℝ} {o : ℤ} (hlen : 0 < len) (h1 : A' = A - len * o)
    (h2 : A' ≤ M) (h3 : A = M) : 0 ≤ o := by
  have h4 : (0 : ℝ) ≤ len * o := by linarith
  have h5 : (0 : ℝ) ≤ (o : ℝ) := by
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_neg_of_pos_of_neg hlen hneg]
  exact_mod_cast h5

theorem backRelation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (P : C.V → Prop)
    (hP : ∀ x d x' d', C.Edge ⟨x, d⟩ ⟨x', d'⟩ → P x → P x') (x0 : C.V) (h0 : P x0) (x : C.V) :
    P x := by
  have back : ∀ z, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) C.root z →
      P z → P C.root := by
    intro z h
    induction h with
    | refl => exact id
    | tail _ hbc ih =>
      intro hz
      obtain ⟨d, d', he⟩ := hbc
      exact ih (hP _ _ _ _ (C.symm _ _ he) hz)
  have key : ∀ y z, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) y z →
      P y → P z := by
    intro y z h
    induction h with
    | refl => exact id
    | tail _ hbc ih =>
      intro hy
      obtain ⟨d, d', he⟩ := hbc
      exact hP _ _ _ _ he (ih hy)
  exact key _ _ (C.conn x) (back _ (C.conn x0) h0)

theorem powNePrimrecSucc_2 {X : Γ} (hX : X ≠ 0) (hPrimrecSuccEqZero_3 : ord X = 0) :
    X ^ 2 ≠ 0 ∧ ord (X ^ 2) = 0 := by
  refine ⟨pow_ne_zero 2 hX, ?_⟩
  have e : ∀ m : Multiplicative (ℝ ×ₗ ℤ),
      ord (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
    intro m
    unfold ord
    rw [dif_neg WithZero.coe_ne_zero]
    rfl
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp hX
  rw [← WithZero.coe_pow, e, toAdd_pow]
  rw [e] at hPrimrecSuccEqZero_3
  change -((2 • ofLex (Multiplicative.toAdd m)).2) = 0
  rw [Prod.smul_snd]
  have h2 : (ofLex (Multiplicative.toAdd m)).2 = 0 := by linarith
  rw [h2]
  simp

theorem algebraMapEqPow_3 (hT : ForAllDataValCondition) (hE : SubmonoidEndCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => boundedTestProducts D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : EighthPowerSolution D a)
    (X : Γ) (hX : X ≠ 0) (hPrimrecSuccEqZero_3 : ord X = 0) (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩)
    (h : xi2 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2) :
    xi2 D (C.S x').baseValuation (C.S x').δ0 a (algebraMap K F z) = X ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hsq := powNePrimrecSucc_2 hX hPrimrecSuccEqZero_3
  obtain ⟨hδ, len, -, hg⟩ := C.edge _ _ he
  obtain ⟨g, hgt, h1, h2⟩ := (hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a
    (algebraMap K F z) hz' ha (fun g hg' => (hg g hg').2.2)).1 _ (Set.mem_insert _ _)
  have hMem_25 : (C.S x).w d g = X ^ 2 := h1.symm.trans h
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hMem_25
    exact hsq.1 hMem_25.symm
  obtain ⟨ho, hl, -⟩ := hg g hgt
  have hd' : xi2 D ((C.S x').w d') ((C.S x').δ d') a (algebraMap K F z) = X ^ 2 := by
    have hLe_2 : (C.S x).δ d = (C.S x').δ d' := hδ
    rw [← hLe_2, h2]
    apply unfoldPrimrecSuccEq (((C.S x').w d').ne_zero_iff.mpr hg0) hsq.1
    · rw [hl, hMem_25, hsq.2]
      simp
    · rw [ho, hMem_25, hsq.2]
      simp
  obtain ⟨hne0, hdir⟩ := hT K F D (C.S x') a z X hz ha
  obtain ⟨-, hlg, -⟩ := hdir d'
  obtain ⟨g0Impl, -, h3, -⟩ := (hE K F D (C.S x').baseValuation (C.S x').baseValuation (C.S x').δ0 a (algebraMap K F z)
    hz' ha (fun _ _ => Iff.rfl)).1 _ (Set.mem_insert _ _)
  apply unfoldPrimrecSuccEq hne0 hsq.1
  · rw [← hlg, hd']
  · rw [h3, (C.S x').ord_baseValuation_eq_zero, hsq.2]

theorem algebraMapIff_56 (hE : SubmonoidEndCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => boundedTestProducts D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : EighthPowerSolution D a)
    (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩) (q : Fin 3 × Bool) :
    WronskianValuationBounds D ((C.S x).w d) ((C.S x).δ d) (orientedPairingTuple a (algebraMap K F z) q) ↔
      WronskianValuationBounds D ((C.S x').w d') ((C.S x').δ d') (orientedPairingTuple a (algebraMap K F z) q) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ, len, -, hg⟩ := C.edge _ _ he
  have hmono := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z)
    (by rw [← map_pow, hz, map_neg, map_one]) ha (fun g hgt => (hg g hgt).2.2)
  have h := (hmono.2 q).1
  simp only at hδ
  rw [← hδ]
  exact h

theorem algebraMapInProof_88 (hC : Choice) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : DirectionalSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : EighthPowerSolution D a)
    (htop : Top S a (algebraMap K F z) X) :
    NoBoundedPairingAt D S.baseValuation S.δ0 a (algebraMap K F z) X ∨ ∃ i, MaxNonnegativeFullCondition D S.baseValuation S.δ0 (pairingTuple (algebraMap K F z) i a) X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.baseValuation 2 < 1 := by simpa using S.small
  by_cases hr : ∃ q, WronskianValuationBounds D S.baseValuation S.δ0 (orientedPairingTuple a (algebraMap K F z) q)
  · right
    obtain ⟨q, hq⟩ := hr
    obtain ⟨-, hc⟩ := hC K F D S.baseValuation S.δ0 a (algebraMap K F z) h2 S.base_isApproximateDerivation hz' ha q
    obtain ⟨hx, hn, -⟩ := hc hq
    refine ⟨q.1, q.2, hq, ?_, ?_⟩
    · rw [← htop.2.1, hx]; rfl
    · have := htop.2.2.1
      rw [hn] at this
      exact this
  · left
    exact ⟨hr, htop.2.1, htop.2.2.1⟩

theorem algebraMapMapOfNatEq_4 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalSystem 2 K F D) (d : S.Dir) : S.w d 2 = S.baseValuation 2 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hNeInProof : (2 : F) ≠ 0 := by
    rw [h2]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  apply unfoldPrimrecSuccEq
  · exact (Valuation.ne_zero_iff _).mpr hNeInProof
  · exact (Valuation.ne_zero_iff _).mpr hNeInProof
  · exact S.size d 2
  · rw [S.ord_baseValuation_eq_zero, h2, S.const d 2]

theorem algebraMapInProof_110 (hC : Choice) (hT : ForAllDataValCondition) (hO : NoBoundedPairingInAllDirections) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : DirectionalSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : EighthPowerSolution D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (s : Bool) (d : S.Dir)
    (hr : WronskianValuationBounds D (S.w d) (S.δ d) (orientedPairingTuple a (algebraMap K F z) (i, s))) :
    MaxNonnegativeFullCondition D S.baseValuation S.δ0 (pairingTuple (algebraMap K F z) i a) X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.baseValuation 2 < 1 := by simpa using S.small
  have h2InProof_3 : S.w d 2 < 1 := by rw [algebraMapMapOfNatEq_4 S d]; exact h2
  have hex : ∃ q, WronskianValuationBounds D S.baseValuation S.δ0 (orientedPairingTuple a (algebraMap K F z) q) := by
    by_contra hno
    have hout : NoBoundedPairingAt D S.baseValuation S.δ0 a (algebraMap K F z) X := ⟨hno, htop.2.1, htop.2.2.1⟩
    exact (hO K F D S a z X hz ha htop hout d).1 ⟨(i, s), hr⟩
  obtain ⟨⟨j, t⟩, hj⟩ := hex
  obtain ⟨s', hs'⟩ := ((hT K F D S a z X hz ha).2 d).2.2 j ⟨t, hj⟩
  have hij : i = j :=
    ((hC K F D (S.w d) (S.δ d) a _ h2InProof_3 (S.ap d) hζ ha (j, s')).2 hs').2.2 (i, s) hr
  subst hij
  obtain ⟨hx, hn, -⟩ := (hC K F D S.baseValuation S.δ0 a _ h2 S.base_isApproximateDerivation hζ ha (i, t)).2 hj
  refine ⟨t, hj, ?_, ?_⟩
  · exact hx.symm.trans htop.2.1
  · exact hn ▸ htop.2.2.1

theorem algebraMapEqPow_14 (hC : Choice) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : DirectionalSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : EighthPowerSolution D a) (i : Fin 3) (d : S.Dir)
    (h : MaxNonnegativeFullCondition D (S.w d) (S.δ d) (pairingTuple (algebraMap K F z) i a) X) :
    xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 := by
  obtain ⟨s, hr, hz2, -⟩ := h
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h2 : algebraMap K F 2 ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
    rwa [map_ofNat] at h2
  have hw2Impl : S.w d 2 < 1 := by
    have e : S.w d 2 = S.baseValuation 2 := by
      apply unfoldPrimrecSuccEq ((S.w d).ne_zero_iff.2 ofMulPow_2) (S.baseValuation.ne_zero_iff.2 ofMulPow_2) (S.size d 2)
      rw [S.ord_baseValuation_eq_zero]
      have hc := S.const d 2
      rwa [map_ofNat] at hc
    rw [e]
    have hs := S.small
    simpa using hs
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hx := ((hC K F D (S.w d) (S.δ d) a (algebraMap K F z) hw2Impl (S.ap d) hζ ha (i, s)).2 hr).1
  rw [hx]
  exact hz2

theorem mulEqPrimrecSucc_8 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) :
    logSize (γ * η) = logSize γ + logSize η ∧ ord (γ * η) = ord γ + ord η := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hη
  rw [← WithZero.coe_mul]
  simp only [logSize, ord, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨trivial, by ring⟩

theorem powEqPrimrecSucc_2 {γ : Γ} (hγ : γ ≠ 0) (n : ℕ) :
    logSize (γ ^ n) = n * logSize γ ∧ ord (γ ^ n) = n * ord γ := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [pow_zero, h1, logSize, ord, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
      toAdd_one, ofLex_zero, Prod.fst_zero, Prod.snd_zero, CharP.cast_eq_zero, zero_mul,
      neg_zero, and_self]
  | succ n ih =>
    rw [pow_succ, (mulEqPrimrecSucc_8 (pow_ne_zero n hγ) hγ).1,
      (mulEqPrimrecSucc_8 (pow_ne_zero n hγ) hγ).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem ofLexEq {γ η : Γ} {len : ℝ} (h0 : γ = 0 ↔ η = 0) (ho : ord η = -ord γ)
    (hl : logSize η = logSize γ - len * ord γ) (hγ : ord γ = 0) : η = γ := by
  by_cases hz : γ = 0
  · rw [hz, ← h0.1 hz]
  · refine unfoldPrimrecSuccEq (fun h => hz (h0.2 h)) hz ?_ ?_
    · rw [hl, hγ]; simp
    · rw [ho, hγ]; simp

theorem powIdentity_1138 {gcdInProof_2 gcdInProof_3 hOneBound_26 hNormEqBy : Γ} {len : ℝ} {n : ℕ} (hn : 0 < n)
    (h1 : gcdInProof_2 = 0 ↔ hOneBound_26 = 0) (hPrimrecSuccIdentity : ord hOneBound_26 = -ord gcdInProof_2) (hl1Impl : logSize hOneBound_26 = logSize gcdInProof_2 - len * ord gcdInProof_2)
    (h2 : gcdInProof_3 = 0 ↔ hNormEqBy = 0) (hPrimrecSuccIdentity_2 : ord hNormEqBy = -ord gcdInProof_3) (hl2Impl : logSize hNormEqBy = logSize gcdInProof_3 - len * ord gcdInProof_3)
    (h : gcdInProof_2 = gcdInProof_3 ^ n) : hOneBound_26 = hNormEqBy ^ n := by
  by_cases hz : gcdInProof_3 = 0
  · have e : gcdInProof_2 = 0 := by rw [h, hz, zero_pow hn.ne']
    rw [h1.1 e, h2.1 hz, zero_pow hn.ne']
  · have hLe_52 : hNormEqBy ≠ 0 := fun e => hz (h2.2 e)
    have hSubMemIdeal_2 : gcdInProof_2 ≠ 0 := by rw [h]; exact pow_ne_zero _ hz
    have hOneBound_22 : hOneBound_26 ≠ 0 := fun e => hSubMemIdeal_2 (h1.2 e)
    obtain ⟨a1, a2⟩ := powEqPrimrecSucc_2 hz n
    obtain ⟨b1Impl, b2Impl⟩ := powEqPrimrecSucc_2 hLe_52 n
    refine unfoldPrimrecSuccEq hOneBound_22 (pow_ne_zero _ hLe_52) ?_ ?_
    · rw [hl1Impl, b1Impl, hl2Impl, h, a1, a2]; push_cast; ring
    · rw [hPrimrecSuccIdentity, b2Impl, hPrimrecSuccIdentity_2, h, a2]; ring

theorem gMemUnivImage {F : Type} [Field F] {L : List F} {g : F} {N : ℕ} (hN : 1 ≤ N)
    (hg : g ∈ L) : g ∈ boundedLaurentMonomials N L := by
  obtain ⟨n, rfl⟩ := List.get_of_mem hg
  refine ⟨fun j => if j = n then 1 else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs
    · simp only [abs_one]; exact_mod_cast hN
    · simp
  · rw [Finset.prod_eq_single n]
    · simp
    · intro b _ hb; simp [hb]
    · simp

theorem gMemUnivImage_7 {F : Type} [Field F] {L : List F} {g : F} (hg : g ∈ boundedLaurentMonomials 20 L) :
    g ∈ boundedLaurentMonomials 200 L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun j => (he j).trans (by norm_num), rfl⟩

theorem unfoldMemAppendMem {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (i : Fin 3) :
    scaledEighthPowerSymbol D δ (pairingTuple ζ i a) ∈ testGenerators D δ a ζ := by
  unfold testGenerators
  refine List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  refine List.mem_flatMap.2 ⟨0, List.mem_finRange 0, ?_⟩
  refine List.mem_append.2 (Or.inl ?_)
  simp [equivPermLam]

theorem oneStrictBound_78 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalSystem 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hNeInProof : (2 : F) ≠ 0 := two_ne_zero
  have e : S.w d 2 = S.baseValuation 2 := by
    refine unfoldPrimrecSuccEq ((Valuation.ne_zero_iff _).2 hNeInProof) ((Valuation.ne_zero_iff _).2 hNeInProof)
      (S.size d 2) ?_
    rw [S.ord_baseValuation_eq_zero 2, h2, S.const d 2]
  rw [e]
  simpa using S.small

theorem fullAlgebraMap_2 (hC : Choice) (hE : SubmonoidEndCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => boundedTestProducts D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : EighthPowerSolution D a)
    (X : Γ) (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩)
    (htop : Top (C.S x') a (algebraMap K F z) X) (i : Fin 3)
    (h : FlatAt D ((C.S x).w d) ((C.S x).δ d) (pairingTuple (algebraMap K F z) i a) X) :
    FlatAt D ((C.S x').w d') ((C.S x').δ d') (pairingTuple (algebraMap K F z) i a) X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ, len, -, homogeneousComponentMemMove⟩ := C.edge _ _ he
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have residueEqZero_2 := htop.2.2.2 d'
  have hX : X ≠ 0 := htop.1.1
  have hPrimrecSuccEqZero_3 : ord X = 0 := htop.1.2.1
  have hPairwiseGt := (C.S x').ap d'
  change (C.S x).δ d = (C.S x').δ d' at hδ
  rw [← hδ] at residueEqZero_2 hPairwiseGt ⊢
  have hR : ∀ g ∈ boundedTestProducts D ((C.S x).δ d) a (algebraMap K F z),
      ((C.S x).w d g = 0 ↔ (C.S x').w d' g = 0) ∧ ord ((C.S x').w d' g) = -ord ((C.S x).w d g) ∧
        logSize ((C.S x').w d' g) = logSize ((C.S x).w d g) - len * ord ((C.S x).w d g) := by
    intro g hg
    have hm := homogeneousComponentMemMove g hg
    exact ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], hm.1, hm.2.1⟩
  have coreInProof_94 := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z) hz' ha
    (fun g hg => (homogeneousComponentMemMove g hg).2.2)
  have pderivInProof_11 := hC K F D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)
    (oneStrictBound_78 (C.S x) d) ((C.S x).ap d) hz' ha
  have hAlgebraMapIdentity_52 := hC K F D ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z)
    (oneStrictBound_78 (C.S x') d') hPairwiseGt hz' ha
  obtain ⟨⟨s, hr, hz2, -⟩, hnb⟩ := h
  have hr' : WronskianValuationBounds D ((C.S x').w d') ((C.S x).δ d) (orientedPairingTuple a (algebraMap K F z) (i, s)) :=
    ((coreInProof_94.2 (i, s)).1).1 hr
  obtain ⟨hx1, -⟩ := (pderivInProof_11 (i, s)).2 hr
  obtain ⟨hx1Impl, hLeTransIdentity_3, -⟩ := (hAlgebraMapIdentity_52 (i, s)).2 hr'
  obtain ⟨g, hg, hxg, hxgImpl⟩ := coreInProof_94.1 _ (Or.inl rfl)
  have hX2 : ord (X ^ 2) = 0 := by rw [(powEqPrimrecSucc_2 hX 2).2, hPrimrecSuccEqZero_3]; simp
  have hMem_25 : (C.S x).w d g = X ^ 2 := by rw [← hxg, hx1]; exact hz2
  have hOfLex_3 : (C.S x').w d' g = (C.S x).w d g :=
    ofLexEq (hR g hg).1 (hR g hg).2.1 (hR g hg).2.2 (by rw [hMem_25]; exact hX2)
  refine ⟨⟨s, hr', ?_, ?_⟩, ?_⟩
  · change maxNonnegative_3 D _ _ (orientedPairingTuple a (algebraMap K F z) (i, s)) = X ^ 2
    rw [← hx1Impl, hxgImpl, hOfLex_3, hMem_25]
  · change maxNonnegativeNonnegative D _ _ (orientedPairingTuple a (algebraMap K F z) (i, s)) ≤ _
    rw [← hLeTransIdentity_3]
    exact residueEqZero_2
  · rcases hnb with hnb | hnb
    · left
      have hq := (coreInProof_94.2 (i, false)).2.2
      have hs : orientedPairingTuple a (algebraMap K F z) (i, false) = pairingTuple (algebraMap K F z) i a := by
        simp [orientedPairingTuple, swapPairsIf]
      rw [hs] at hq
      obtain ⟨g1, hg1, e1, e1'⟩ := hq _ (Or.inr (Or.inr (Or.inr rfl)))
      obtain ⟨g2, hg2, e2, e2'⟩ := hq _ (Or.inr (Or.inl rfl))
      have h1 := hR g1 (gMemUnivImage_7 hg1)
      have h2 := hR g2 (gMemUnivImage_7 hg2)
      rw [e1', e2']
      exact powIdentity_1138 (n := 8) (by norm_num) h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
        (by rw [← e1, ← e2]; exact hnb)
    · right
      have hm : scaledEighthPowerSymbol D ((C.S x).δ d) (pairingTuple (algebraMap K F z) i a) ∈
          boundedTestProducts D ((C.S x).δ d) a (algebraMap K F z) :=
        gMemUnivImage (by norm_num) (unfoldMemAppendMem D _ a _ i)
      rw [ofLexEq (hR _ hm).1 (hR _ hm).2.1 (hR _ hm).2.2 (by rw [hnb]; exact hPrimrecSuccEqZero_3)]
      exact hnb

theorem ofLexIdentity_21 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    logSize (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold logSize
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem primrecSuccEqOfLex_6 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    ord (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold ord
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem primrecSuccIdentity_112 : logSize (1 : Γ) = 0 ∧ ord (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, ofLexIdentity_21, primrecSuccEqOfLex_6]
  exact ⟨rfl, neg_zero⟩

theorem mulEqPrimrecSucc_11 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logSize (x * y) = logSize x + logSize y ∧ ord (x * y) = ord x + ord y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, ofLexIdentity_21, ofLexIdentity_21, ofLexIdentity_21,
    primrecSuccEqOfLex_6, primrecSuccEqOfLex_6, primrecSuccEqOfLex_6]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd u')).2) = _
  ring

theorem primrecSuccIdentity_189 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logSize (x / y) = logSize x - logSize y ∧ ord (x / y) = ord x - ord y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_div, ofLexIdentity_21, ofLexIdentity_21, ofLexIdentity_21,
    primrecSuccEqOfLex_6, primrecSuccEqOfLex_6, primrecSuccEqOfLex_6]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd u)).2 - (ofLex (Multiplicative.toAdd u')).2) = _
  ring

theorem powEqPrimrecSucc_6 {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    logSize (x ^ n) = n * logSize x ∧ ord (x ^ n) = n * ord x := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; exact primrecSuccIdentity_112
  | succ n ih =>
    rw [pow_succ, (mulEqPrimrecSucc_11 (pow_ne_zero _ hx) hx).1,
      (mulEqPrimrecSucc_11 (pow_ne_zero _ hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem ltOfLtOfLeZeroLtIffLe_4 {x y : Γ} (hx : x ≠ 0) (hxy : x ≤ y) : logSize x ≤ logSize y := by
  have hy : y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr hx) hxy).ne'
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [ofLexIdentity_21, ofLexIdentity_21]
  exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hxy))

theorem oneIdentity_453 {F : Type} [Field F] (v : Valuation F Γ) {ζ : F}
    (hz : ζ ^ 8 = -1) : v ζ = 1 := by
  have h8Impl : v ζ ^ 8 = 1 := by rw [← v.map_pow, hz, v.map_neg, v.map_one]
  have h0 : v ζ ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num)] at h8Impl
    exact zero_ne_one h8Impl
  have hp := powEqPrimrecSucc_6 h0 8
  rw [h8Impl, primrecSuccIdentity_112.1, primrecSuccIdentity_112.2] at hp
  apply unfoldPrimrecSuccEq h0 one_ne_zero
  · rw [primrecSuccIdentity_112.1]
    have := hp.1
    push_cast at this
    linarith
  · rw [primrecSuccIdentity_112.2]
    have := hp.2
    push_cast at this
    omega

theorem maxIdentity_234 {x y x' y' : Γ} (hx : logSize x = logSize x' ∧ (x = 0 ↔ x' = 0))
    (hy : logSize y = logSize y' ∧ (y = 0 ↔ y' = 0)) :
    logSize (max x y) = logSize (max x' y') ∧ (max x y = 0 ↔ max x' y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, max_eq_right zero_le, max_eq_right zero_le]
    exact hy
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, max_eq_left zero_le, max_eq_left zero_le]
    exact hx
  have h0Impl : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h1Impl : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  have hm : max x y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr h0) (le_max_left x y)).ne'
  have hm' : max x' y' ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr h0Impl) (le_max_left x' y')).ne'
  refine ⟨?_, iff_of_false hm hm'⟩
  rcases le_total x y with h | h <;> rcases le_total x' y' with h' | h'
  · rw [max_eq_right h, max_eq_right h']
    exact hy.1
  · rw [max_eq_right h, max_eq_left h']
    have := ltOfLtOfLeZeroLtIffLe_4 h0 h
    have := ltOfLtOfLeZeroLtIffLe_4 h1Impl h'
    linarith [hx.1, hy.1]
  · rw [max_eq_left h, max_eq_right h']
    have := ltOfLtOfLeZeroLtIffLe_4 h1 h
    have := ltOfLtOfLeZeroLtIffLe_4 h0Impl h'
    linarith [hx.1, hy.1]
  · rw [max_eq_left h, max_eq_left h']
    exact hx.1

theorem minIdentity_27 {x y x' y' : Γ} (hx : logSize x = logSize x' ∧ (x = 0 ↔ x' = 0))
    (hy : logSize y = logSize y' ∧ (y = 0 ↔ y' = 0)) :
    logSize (min x y) = logSize (min x' y') ∧ (min x y = 0 ↔ min x' y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, min_eq_left zero_le, min_eq_left zero_le]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, min_eq_right zero_le, min_eq_right zero_le]
    exact ⟨rfl, Iff.rfl⟩
  have h0Impl : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h1Impl : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  have hm : min x y ≠ 0 := by rcases min_choice x y with h | h <;> rw [h] <;> assumption
  have hm' : min x' y' ≠ 0 := by rcases min_choice x' y' with h | h <;> rw [h] <;> assumption
  refine ⟨?_, iff_of_false hm hm'⟩
  rcases le_total x y with h | h <;> rcases le_total x' y' with h' | h'
  · rw [min_eq_left h, min_eq_left h']
    exact hx.1
  · rw [min_eq_left h, min_eq_right h']
    have := ltOfLtOfLeZeroLtIffLe_4 h0 h
    have := ltOfLtOfLeZeroLtIffLe_4 h1Impl h'
    linarith [hx.1, hy.1]
  · rw [min_eq_right h, min_eq_left h']
    have := ltOfLtOfLeZeroLtIffLe_4 h1 h
    have := ltOfLtOfLeZeroLtIffLe_4 h0Impl h'
    linarith [hx.1, hy.1]
  · rw [min_eq_right h, min_eq_right h']
    exact hy.1

theorem mulIdentity_1551 {x y x' y' : Γ} (hx : logSize x = logSize x' ∧ (x = 0 ↔ x' = 0))
    (hy : logSize y = logSize y' ∧ (y = 0 ↔ y' = 0)) :
    logSize (x * y) = logSize (x' * y') ∧ (x * y = 0 ↔ x' * y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, zero_mul, zero_mul]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, mul_zero, mul_zero]
    exact ⟨rfl, Iff.rfl⟩
  have h0Impl : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h1Impl : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  refine ⟨?_, iff_of_false (mul_ne_zero h0 h1) (mul_ne_zero h0Impl h1Impl)⟩
  rw [(mulEqPrimrecSucc_11 h0 h1).1, (mulEqPrimrecSucc_11 h0Impl h1Impl).1, hx.1, hy.1]

theorem iffEqOrNeZeroDiv {x y x' y' : Γ} (hx : logSize x = logSize x' ∧ (x = 0 ↔ x' = 0))
    (hy : logSize y = logSize y' ∧ (y = 0 ↔ y' = 0)) :
    logSize (x / y) = logSize (x' / y') ∧ (x / y = 0 ↔ x' / y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, zero_div, zero_div]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, div_zero, div_zero]
    exact ⟨rfl, Iff.rfl⟩
  have h0Impl : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h1Impl : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  refine ⟨?_, iff_of_false (div_ne_zero h0 h1) (div_ne_zero h0Impl h1Impl)⟩
  rw [(primrecSuccIdentity_189 h0 h1).1, (primrecSuccIdentity_189 h0Impl h1Impl).1, hx.1, hy.1]

theorem powIdentity_1104 {x x' : Γ} (hx : logSize x = logSize x' ∧ (x = 0 ↔ x' = 0)) (n : ℕ) :
    logSize (x ^ n) = logSize (x' ^ n) ∧ (x ^ n = 0 ↔ x' ^ n = 0) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ⟨rfl, Iff.rfl⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mulIdentity_1551 ih hx

theorem supIdentity_25 {ι : Type} (s : Finset ι) (f f' : ι → Γ)
    (h : ∀ i, logSize (f i) = logSize (f' i) ∧ (f i = 0 ↔ f' i = 0)) :
    logSize (s.sup f) = logSize (s.sup f') ∧ (s.sup f = 0 ↔ s.sup f' = 0) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · exact ⟨rfl, Iff.rfl⟩
  · intro i s _ ih
    rw [Finset.sup_insert, Finset.sup_insert]
    exact maxIdentity_234 (h i) ih

theorem iffZeroIffUnfold_2 {F : Type} [Field F] (v v' : Valuation F Γ)
    (hvImpl : ∀ g, logSize (v g) = logSize (v' g)) (b : Fin 4 → F) :
    logSize (smallerPairValuationRatio v b) = logSize (smallerPairValuationRatio v' b) ∧ (smallerPairValuationRatio v b = 0 ↔ smallerPairValuationRatio v' b = 0) := by
  have hg : ∀ g, logSize (v g) = logSize (v' g) ∧ (v g = 0 ↔ v' g = 0) :=
    fun g => ⟨hvImpl g, by rw [v.zero_iff, v'.zero_iff]⟩
  unfold smallerPairValuationRatio maxCoordinateValuation
  exact iffEqOrNeZeroDiv (minIdentity_27 (maxIdentity_234 (hg _) (hg _))
    (maxIdentity_234 (hg _) (hg _))) (supIdentity_25 _ _ _ fun i => hg (b i))

theorem iffZeroIffUnfold {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v v' : Valuation F Γ) (hvImpl : ∀ g, logSize (v g) = logSize (v' g)) (b : Fin 4 → F) :
    logSize (maxWronskianRatio D v b) = logSize (maxWronskianRatio D v' b) ∧ (maxWronskianRatio D v b = 0 ↔ maxWronskianRatio D v' b = 0) := by
  have hg : ∀ g, logSize (v g) = logSize (v' g) ∧ (v g = 0 ↔ v' g = 0) :=
    fun g => ⟨hvImpl g, by rw [v.zero_iff, v'.zero_iff]⟩
  unfold maxWronskianRatio maxCoordinateValuation
  exact iffEqOrNeZeroDiv (supIdentity_25 _ _ _ fun q => hg _)
    (powIdentity_1104 (supIdentity_25 _ _ _ fun i => hg (b i)) 2)

theorem valueNeZero_675 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) : maxCoordinateValuation v b ≠ 0 := by
  unfold maxCoordinateValuation
  exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 0)))
    (Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ 0))).ne'

theorem valueNeZero_358 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) : smallerPairValuationRatio v b ≠ 0 := by
  unfold smallerPairValuationRatio
  refine div_ne_zero ?_ (valueNeZero_675 v b hb)
  rcases min_choice (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) with h | h <;> rw [h]
  · exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 0))) (le_max_left _ _)).ne'
  · exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 2))) (le_max_left _ _)).ne'

theorem valueNeZero_550 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ha : Arithmetic.FourTermEighthPowers.EighthPowerSolution D a) : maxWronskianRatio D v a ≠ 0 := by
  unfold maxWronskianRatio
  refine div_ne_zero ?_ (pow_ne_zero _ (valueNeZero_675 v a ha.ne))
  exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (ha.coordinateWronskian_ne_zero 0 1 (by decide))))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (0, 1)))).ne'

theorem algebraMapUnfoldEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a b : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (c : Fin 4 → K) (hc : ∀ i, v (algebraMap K F (c i)) = 1)
    (hb : ∀ i, b i = algebraMap K F (c i) * a (σ i)) : maxWronskianRatio D v b = maxWronskianRatio D v a := by
  have hplImpl : ∀ i j, v (coordinateWronskian D b i j) = v (coordinateWronskian D a (σ i) (σ j)) := by
    intro i j
    have h : coordinateWronskian D b i j = algebraMap K F (c i) * algebraMap K F (c j) * coordinateWronskian D a (σ i) (σ j) := by
      unfold coordinateWronskian
      rw [hb i, hb j, Derivation.leibniz, Derivation.leibniz, D.map_algebraMap, D.map_algebraMap]
      simp only [smul_eq_mul, mul_zero, add_zero]
      ring
    rw [h, map_mul, map_mul, hc, hc, one_mul, one_mul]
  have hn : maxCoordinateValuation v b = maxCoordinateValuation v a := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      show v (b i) ≤ _
      rw [hb i, map_mul, hc, one_mul]
      exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)
    · apply Finset.sup_le
      intro i _
      show v (a i) ≤ _
      have h1 : v (a i) = v (b (σ.symm i)) := by
        rw [hb, map_mul, hc, one_mul, Equiv.apply_symm_apply]
      rw [h1]
      exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ _)
  unfold maxWronskianRatio
  rw [hn]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    show v (coordinateWronskian D b q.1 q.2) ≤ _
    rw [hplImpl]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
  · apply Finset.sup_le
    intro q _
    show v (coordinateWronskian D a q.1 q.2) ≤ _
    have h1 : v (coordinateWronskian D a q.1 q.2) = v (coordinateWronskian D b (σ.symm q.1) (σ.symm q.2)) := by
      rw [hplImpl, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [h1]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (σ.symm q.1, σ.symm q.2))

theorem algebraMapIdentity_569 {K F : Type} [Field K] [Field F] [Algebra K F]
    (a : Fin 4 → F) (z : K) (i : Fin 3) : ∃ (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → K),
      (∀ j, c j = 1 ∨ c j = z) ∧
        ∀ j, pairingTuple (algebraMap K F z) i a j = algebraMap K F (c j) * a (σ j) := by
  fin_cases i
  · refine ⟨Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, fun j => ?_⟩
    simp [pairingTuple]
  · refine ⟨Equiv.swap 1 2, fun _ => 1, fun _ => Or.inl rfl, fun j => ?_⟩
    fin_cases j <;> simp [pairingTuple, Equiv.swap_apply_of_ne_of_ne]
  · refine ⟨Equiv.swap 1 3, ![1, z, 1, z], fun j => ?_, fun j => ?_⟩
    · fin_cases j <;> simp
    · fin_cases j <;> simp [pairingTuple, Equiv.swap_apply_of_ne_of_ne]

theorem algebraMapIdentity_532 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (i : Fin 3) : maxWronskianRatio D v (pairingTuple (algebraMap K F z) i a) = maxWronskianRatio D v a := by
  have hvImpl : v (algebraMap K F z) = 1 :=
    oneIdentity_453 v (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨σ, c, hc, hb⟩ := algebraMapIdentity_569 a z i
  refine algebraMapUnfoldEq D v a _ σ c (fun j => ?_) hb
  rcases hc j with h | h <;> rw [h]
  · rw [map_one, map_one]
  · exact hvImpl

theorem algebraMapNeZero_22 {K F : Type} [Field K] [Field F] [Algebra K F]
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : ∀ j, a j ≠ 0) (i : Fin 3) :
    ∀ j, pairingTuple (algebraMap K F z) i a j ≠ 0 := by
  have hz0Impl : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  obtain ⟨σ, c, hc, hb⟩ := algebraMapIdentity_569 a z i
  intro j
  rw [hb j]
  refine mul_ne_zero ?_ (ha _)
  rcases hc j with h | h <;> rw [h]
  · rw [map_one]
    exact one_ne_zero
  · exact (map_ne_zero (algebraMap K F)).mpr hz0Impl

theorem gMemUnivImage_8 {F : Type} [Field F] (L : List F) {g : F} (h : g ∈ boundedLaurentMonomials 20 L) :
    g ∈ boundedLaurentMonomials 200 L := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, fun i => (he i).trans (by norm_num), rfl⟩

theorem lenIdentity_7 {F : Type} [Field F] (v v' : Valuation F Γ) (T : Set F) (len : ℝ)
    (hT : ∀ g ∈ T, logSize (v' g) = logSize (v g) - len * ord (v g))
    (f : Valuation F Γ → Γ) (hf : ∃ g ∈ T, f v = v g ∧ f v' = v' g) :
    logSize (f v') = logSize (f v) - len * ord (f v) := by
  obtain ⟨g, hg, h1, h2⟩ := hf
  rw [h1, h2]
  exact hT g hg

theorem lenEqAlgebraMap (hE : SubmonoidEndCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => boundedTestProducts D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : EighthPowerSolution D a)
    (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩) :
    ∃ len : ℝ, 0 < len ∧ ∀ i : Fin 3,
      logSize (smallerPairValuationRatio (C.S x').baseValuation (pairingTuple (algebraMap K F z) i a) * maxWronskianRatio D (C.S x').baseValuation a) =
        logSize (smallerPairValuationRatio (C.S x).baseValuation (pairingTuple (algebraMap K F z) i a) * maxWronskianRatio D (C.S x).baseValuation a) -
          len * ord (smallerPairValuationRatio ((C.S x).w d) (pairingTuple (algebraMap K F z) i a) * maxWronskianRatio D ((C.S x).w d) a) ∧
      logSize (wronskianToPairRatio D (C.S x').baseValuation (pairingTuple (algebraMap K F z) i a)) =
        logSize (wronskianToPairRatio D (C.S x).baseValuation (pairingTuple (algebraMap K F z) i a)) -
          len * ord (wronskianToPairRatio D ((C.S x).w d) (pairingTuple (algebraMap K F z) i a)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨-, len, hlen, edgeInProof_7⟩ := C.edge _ _ he
  have hT : ∀ g ∈ Arithmetic.FourTermEighthPowers.boundedTestProducts D ((C.S x).δ d) a (algebraMap K F z),
      ord ((C.S x').w d' g) = -ord ((C.S x).w d g) ∧
        logSize ((C.S x').w d' g) = logSize ((C.S x).w d g) - len * ord ((C.S x).w d g) ∧
        ((C.S x).w d g ≤ 1 ↔ (C.S x').w d' g ≤ 1) := edgeInProof_7
  obtain ⟨hE1, hE2Impl⟩ := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a
    (algebraMap K F z) hz' ha (fun g hg => (hT g hg).2.2)
  have hT' : ∀ g ∈ Arithmetic.FourTermEighthPowers.boundedTestProducts D ((C.S x).δ d) a (algebraMap K F z),
      logSize ((C.S x').w d' g) = logSize ((C.S x).w d g) - len * ord ((C.S x).w d g) :=
    fun g hg => (hT g hg).2.1
  have hep := lenIdentity_7 _ _ _ len hT' (fun v => maxWronskianRatio D v a)
    (hE1 _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  refine ⟨len, hlen, fun i => ?_⟩
  obtain ⟨-, -, hq⟩ := hE2Impl (i, false)
  obtain ⟨g, hg, h1, h2⟩ := hq _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hscImpl := lenIdentity_7 _ _ _ len hT' (fun v => smallerPairValuationRatio v (pairingTuple (algebraMap K F z) i a))
    ⟨g, gMemUnivImage_8 _ hg, h1, h2⟩
  have hb := algebraMapNeZero_22 a z hz ha.ne i
  have hs0 : ∀ v : Valuation F Γ, smallerPairValuationRatio v (pairingTuple (algebraMap K F z) i a) ≠ 0 :=
    fun v => valueNeZero_358 v _ hb
  have he0 : ∀ v : Valuation F Γ, maxWronskianRatio D v a ≠ 0 := fun v => valueNeZero_550 D v a ha
  have heightLeFinrank : ∀ (y : C.V) (e : (C.S y).Dir),
      logSize (smallerPairValuationRatio (C.S y).baseValuation (pairingTuple (algebraMap K F z) i a)) =
               logSize (smallerPairValuationRatio ((C.S y).w e) (pairingTuple (algebraMap K F z) i a)) ∧
        logSize (maxWronskianRatio D (C.S y).baseValuation a) = logSize (maxWronskianRatio D ((C.S y).w e) a) := fun y e =>
    ⟨(iffZeroIffUnfold_2 _ _ (fun g => ((C.S y).size e g).symm) _).1,
      (iffZeroIffUnfold D _ _ (fun g => ((C.S y).size e g).symm) a).1⟩
  obtain ⟨k1Impl, k2Impl⟩ := heightLeFinrank x d
  obtain ⟨k3, k4⟩ := heightLeFinrank x' d'
  unfold wronskianToPairRatio
  rw [algebraMapIdentity_532 D _ a z hz i, algebraMapIdentity_532 D _ a z hz i,
    algebraMapIdentity_532 D _ a z hz i]
  rw [(mulEqPrimrecSucc_11 (hs0 _) (he0 _)).1, (mulEqPrimrecSucc_11 (hs0 _) (he0 _)).1,
    (mulEqPrimrecSucc_11 (hs0 _) (he0 _)).2, (primrecSuccIdentity_189 (he0 _) (hs0 _)).1,
    (primrecSuccIdentity_189 (he0 _) (hs0 _)).1, (primrecSuccIdentity_189 (he0 _) (hs0 _)).2]
  push_cast
  constructor
  · rw [mul_add]
    linarith
  · rw [mul_sub]
    linarith

theorem primrecSuccEqZero_147 : ord (0 : Γ) = 0 := by
  unfold ord
  simp

theorem primrecSuccIdentity_236 (x : Γ) : ord x⁻¹ = -ord x := by
  by_cases hx : x = 0
  · subst hx
    simp [primrecSuccEqZero_147]
  · obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
    rw [← WithZero.coe_inv]
    unfold ord
    rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
    simp only [WithZero.unzero_coe, toAdd_inv]
    rfl

theorem primrecSuccIdentity_188 (x y : Γ) : ord (x * y) = 0 ∨ ord (x * y) = ord x + ord y := by
  by_cases hx : x = 0
  · left
    subst hx
    simp [primrecSuccEqZero_147]
  by_cases hy : y = 0
  · left
    subst hy
    simp [primrecSuccEqZero_147]
  right
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨h, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  unfold ord
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_mul]
  change -((ofLex (Multiplicative.toAdd g)).2 + (ofLex (Multiplicative.toAdd h)).2) = _
  ring

theorem primrecSuccIdentity_108 (x y : Γ) : ord (x / y) = 0 ∨ ord (x / y) = ord x - ord y := by
  rw [div_eq_mul_inv]
  rcases primrecSuccIdentity_188 x y⁻¹ with h | h
  · exact Or.inl h
  · right
    rw [h, primrecSuccIdentity_236]
    ring

theorem primrecSuccIdentity_149 (x y : Γ) : ord (max x y) = ord x ∨ ord (max x y) = ord y := by
  rcases max_choice x y with h | h <;> simp [h]

theorem primrecSuccIdentity_133 (x y : Γ) : ord (min x y) = ord x ∨ ord (min x y) = ord y := by
  rcases min_choice x y with h | h <;> simp [h]

theorem primrecSuccEqZero_146 {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → Γ)
    (h : ∀ i, ord (f i) = 0) : ord (Finset.univ.sup f) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  rw [hi]
  exact h i

theorem oneIdentity_373 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F)
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have h8Impl : w ζ ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · have := pow_lt_one₀ (zero_le : (0 : Γ) ≤ w ζ) h1 (n := 8) (by norm_num)
    rw [h8Impl] at this
    exact absurd this (lt_irrefl 1)
  · exact h1
  · have := one_lt_pow₀ h1 (n := 8) (by norm_num)
    rw [h8Impl] at this
    exact absurd this (lt_irrefl 1)

theorem mulIdentity_1366 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 3) :
    ∃ (σ : Fin 4 ≃ Fin 4) (c : Fin 4 → F), (∀ j, pairingTuple ζ i a j = c j * a (σ j)) ∧
      ∀ j, c j = 1 ∨ c j = ζ := by
  fin_cases i
  · exact ⟨Equiv.refl _, fun _ => 1, fun j => by simp [pairingTuple], fun _ => Or.inl rfl⟩
  · refine ⟨Equiv.swap 1 2, fun _ => 1, fun j => ?_, fun _ => Or.inl rfl⟩
    fin_cases j <;> simp [pairingTuple, Equiv.swap_apply_of_ne_of_ne]
  · refine ⟨Equiv.swap 1 3, ![1, ζ, 1, ζ], fun j => ?_, fun j => ?_⟩
    · fin_cases j <;> simp [pairingTuple, Equiv.swap_apply_of_ne_of_ne]
    · fin_cases j <;> simp

theorem mapMulOneMulEq_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Fin 4 ≃ Fin 4) (c : Fin 4 → F)
    (hb : ∀ j, b j = c j * a (σ j)) (hc : ∀ j, w (c j) = 1 ∧ D (c j) = 0) :
    maxCoordinateValuation w b = maxCoordinateValuation w a ∧ maxWronskianRatio D w b = maxWronskianRatio D w a := by
  have hw : ∀ j, w (b j) = w (a (σ j)) := fun j => by rw [hb, map_mul, (hc j).1, one_mul]
  have hplImpl : ∀ p q, w (coordinateWronskian D b p q) = w (coordinateWronskian D a (σ p) (σ q)) := by
    intro p q
    have : coordinateWronskian D b p q = c p * c q * coordinateWronskian D a (σ p) (σ q) := by
      simp only [coordinateWronskian, hb, Derivation.leibniz, (hc p).2, (hc q).2, smul_eq_mul]
      ring
    rw [this, map_mul, map_mul, (hc p).1, (hc q).1, one_mul, one_mul]
  have hn : maxCoordinateValuation w b = maxCoordinateValuation w a := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · exact Finset.sup_le fun j _ => (hw j).symm ▸
        Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ j))
    · refine Finset.sup_le fun j _ => ?_
      have := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ (σ.symm j))
      simpa [hw] using this
  refine ⟨hn, ?_⟩
  unfold maxWronskianRatio
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (hplImpl q.1 q.2).symm ▸
      Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (σ.symm q.1, σ.symm q.2))
    simpa [hplImpl] using this

theorem minIdentity_26 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : smallerPairValuationRatio w b = min (firstPairValuationRatio w b) (firstPairValuationRatio w (swapCoordinatePairs b)) := by
  have hn : maxCoordinateValuation w (swapCoordinatePairs b) = maxCoordinateValuation w b :=
    (mapMulOneMulEq_6 D w b (swapCoordinatePairs b) ((Equiv.swap 0 2).trans (Equiv.swap 1 3)) (fun _ => 1)
      (fun j => by fin_cases j <;> simp [swapCoordinatePairs, Equiv.swap_apply_of_ne_of_ne])
      (fun _ => ⟨map_one w, D.map_one_eq_zero⟩)).1
  have hmono : Monotone fun x : Γ => x / maxCoordinateValuation w b := fun x y hxy => by
    simp only [div_eq_mul_inv]
    rw [mul_comm x, mul_comm y]
    exact mul_le_mul_right hxy _
  unfold smallerPairValuationRatio firstPairValuationRatio
  rw [hn]
  simpa [swapCoordinatePairs] using hmono.map_min

theorem primrecSuccNonneg_21 (hF : ForAllDataValuationIdentityCondition) (hN : SubmonoidEndPlaceCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : DirectionalSystem 2 K F D) (a : Fin 4 → F) (z : K) (B : Set F) (hz : z ^ 8 = -1) (ha : EighthPowerSolution D a) (hm : PlaceMaxCondition K a)
    (hb : baseSet D a ⊆ B) (d : S.Dir)
    (hd : S.HasStableSubalgebra B d ∨ ∃ n : ℤ, 0 ≤ n ∧ S.HasComparisonValuation (boundedTestProducts D (S.δ d) a (algebraMap K F z)) n d) (i : Fin 3) :
    0 ≤ ord (smallerPairValuationRatio (S.w d) (pairingTuple (algebraMap K F z) i a) * maxWronskianRatio D (S.w d) a) ∧
      0 ≤ ord (wronskianToPairRatio D (S.w d) (pairingTuple (algebraMap K F z) i a)) := by
  have hAlgebraMapEqMapPow_3 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.w d (algebraMap K F z) = 1 := oneIdentity_373 _ _ hAlgebraMapEqMapPow_3
  have aevalMvPolynomial_21 : D (algebraMap K F z) = 0 := D.map_algebraMap z
  obtain ⟨σ, c, hfam, hc⟩ := mulIdentity_1366 (algebraMap K F z) a i
  have hc' : ∀ j, S.w d (c j) = 1 ∧ D (c j) = 0 := fun j => by
    rcases hc j with h | h <;> rw [h]
    · exact ⟨map_one _, D.map_one_eq_zero⟩
    · exact ⟨hζ, aevalMvPolynomial_21⟩
  have permInProof_11 := mapMulOneMulEq_6 D (S.w d) a _ σ c hfam hc'
  have key : ord (smallerPairValuationRatio (S.w d) (pairingTuple (algebraMap K F z) i a)) = 0 ∧ 0 ≤ ord (maxWronskianRatio D (S.w d) a) := by
    rcases hd with transcendentalAlgebraMap_9 | ⟨n, hn, hend⟩
    · have h := (hF K F D S a z 1 hz ha d B hb transcendentalAlgebraMap_9).2.2
      have haj : ∀ j, ord (S.w d (a j)) = 0 := fun j => h _ ⟨j, j, Or.inl rfl⟩
      have hFEqMvPolynomial : ∀ j, ord (S.w d (pairingTuple (algebraMap K F z) i a j)) = 0 := fun j => by
        rw [hfam j, map_mul, (hc' j).1, one_mul]
        exact haj _
      have hnA : ord (maxCoordinateValuation (S.w d) a) = 0 := primrecSuccEqZero_146 _ haj
      have hPowEqZeroLtIff : ord (maxCoordinateValuation (S.w d) a ^ 2) = 0 := by
        rw [pow_two]
        rcases primrecSuccIdentity_188 (maxCoordinateValuation (S.w d) a) (maxCoordinateValuation (S.w d) a) with h1 | h1 <;> omega
      constructor
      · unfold smallerPairValuationRatio
        rw [permInProof_11.1]
        have hm : ord (min (max (S.w d (pairingTuple (algebraMap K F z) i a 0))
            (S.w d (pairingTuple (algebraMap K F z) i a 1))) (max (S.w d (pairingTuple (algebraMap K F z) i a 2))
            (S.w d (pairingTuple (algebraMap K F z) i a 3)))) = 0 := by
          rcases primrecSuccIdentity_133 (max (S.w d (pairingTuple (algebraMap K F z) i a 0))
            (S.w d (pairingTuple (algebraMap K F z) i a 1))) (max (S.w d (pairingTuple (algebraMap K F z) i a 2))
            (S.w d (pairingTuple (algebraMap K F z) i a 3))) with h1 | h1 <;> rw [h1]
          · rcases primrecSuccIdentity_149 (S.w d (pairingTuple (algebraMap K F z) i a 0))
              (S.w d (pairingTuple (algebraMap K F z) i a 1)) with h2 | h2 <;> rw [h2] <;> exact hFEqMvPolynomial _
          · rcases primrecSuccIdentity_149 (S.w d (pairingTuple (algebraMap K F z) i a 2))
              (S.w d (pairingTuple (algebraMap K F z) i a 3)) with h2 | h2 <;> rw [h2] <;> exact hFEqMvPolynomial _
        rcases primrecSuccIdentity_108 _ (maxCoordinateValuation (S.w d) a) with h1 | h1 <;> omega
      · unfold maxWronskianRatio
        have hs : ord (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2)) = 0 :=
          primrecSuccEqZero_146 _ fun q => h _ ⟨q.1, q.2, Or.inr (Or.inr (Or.inr rfl))⟩
        rcases primrecSuccIdentity_108
          (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
          (maxCoordinateValuation (S.w d) a ^ 2) with h1 | h1 <;> omega
    · have h := hN K F D S a z 1 hz ha hm d n hn hend
      have h0 := (h.2.2.2 (i, false)).1
      have h1 := (h.2.2.2 (i, true)).1
      simp only [orientedPairingTuple, swapPairsIf] at h0 h1
      refine ⟨?_, h.2.2.1⟩
      rw [minIdentity_26 D]
      rcases primrecSuccIdentity_133 (firstPairValuationRatio (S.w d) (pairingTuple (algebraMap K F z) i a))
        (firstPairValuationRatio (S.w d) (swapCoordinatePairs (pairingTuple (algebraMap K F z) i a))) with h2 | h2 <;> rw [h2]
      · exact h0
      · exact h1
  obtain ⟨hs, he⟩ := key
  unfold wronskianToPairRatio
  rw [permInProof_11.2]
  constructor
  · rcases primrecSuccIdentity_188 (smallerPairValuationRatio (S.w d) (pairingTuple (algebraMap K F z) i a)) (maxWronskianRatio D (S.w d) a)
      with h | h <;> omega
  · rcases primrecSuccIdentity_108 (maxWronskianRatio D (S.w d) a) (smallerPairValuationRatio (S.w d) (pairingTuple (algebraMap K F z) i a))
      with h | h <;> omega

theorem ofLexIdentity_14 (m : Multiplicative (ℝ ×ₗ ℤ)) :
    logSize (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 ∧
      ord (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
  unfold logSize ord
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp

theorem existsMultiplicative {γ : Γ} (h : γ ≠ 0) :
    ∃ m : Multiplicative (ℝ ×ₗ ℤ), (m : Γ) = γ :=
  ⟨_, WithZero.coe_unzero h⟩

theorem valueNeZero_653 {γ γ' : Γ} (h : γ ≠ 0) (hle : γ ≤ γ') : γ' ≠ 0 := by
  rintro rfl
  exact h (le_antisymm hle zero_le)

theorem primrecSuccIff_76 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ ≤ γ' ↔ logSize γ < logSize γ' ∨ logSize γ = logSize γ' ∧ ord γ' ≤ ord γ := by
  obtain ⟨m, rfl⟩ := existsMultiplicative h
  obtain ⟨m', rfl⟩ := existsMultiplicative h'
  rw [(ofLexIdentity_14 m).1, (ofLexIdentity_14 m').1, (ofLexIdentity_14 m).2,
    (ofLexIdentity_14 m').2, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩

theorem ofLexLe {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    logSize γ ≤ logSize γ' := by
  rcases (primrecSuccIff_76 h h').1 hle with h1 | ⟨h1, -⟩
  · exact h1.le
  · exact h1.le

theorem mulEqPrimrecSucc_16 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    logSize (γ * γ') = logSize γ + logSize γ' ∧ ord (γ * γ') = ord γ + ord γ' := by
  obtain ⟨m, rfl⟩ := existsMultiplicative h
  obtain ⟨m', rfl⟩ := existsMultiplicative h'
  rw [← WithZero.coe_mul, (ofLexIdentity_14 _).1, (ofLexIdentity_14 _).2,
    (ofLexIdentity_14 m).1, (ofLexIdentity_14 m).2, (ofLexIdentity_14 m').1,
    (ofLexIdentity_14 m').2]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd m)).2 + (ofLex (Multiplicative.toAdd m')).2) = _
  ring

theorem primrecSuccIdentity_217 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    logSize (γ / γ') = logSize γ - logSize γ' ∧ ord (γ / γ') = ord γ - ord γ' := by
  obtain ⟨m, rfl⟩ := existsMultiplicative h
  obtain ⟨m', rfl⟩ := existsMultiplicative h'
  rw [← WithZero.coe_div, (ofLexIdentity_14 _).1, (ofLexIdentity_14 _).2,
    (ofLexIdentity_14 m).1, (ofLexIdentity_14 m).2, (ofLexIdentity_14 m').1,
    (ofLexIdentity_14 m').2]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd m)).2 - (ofLex (Multiplicative.toAdd m')).2) = _
  ring

theorem maxIdentity_145 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logSize (max x y) = max (logSize x) (logSize y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (ofLexLe hx hy h)]
  · rw [max_eq_left h, max_eq_left (ofLexLe hy hx h)]

theorem minIdentity_14 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logSize (min x y) = min (logSize x) (logSize y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (ofLexLe hx hy h)]
  · rw [min_eq_right h, min_eq_right (ofLexLe hy hx h)]

theorem maxDistinct_7 {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ logSize x = logSize x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ logSize y = logSize y') :
    max x y ≠ 0 ∧ max x' y' ≠ 0 ∧ logSize (max x y) = logSize (max x' y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, h6Impl⟩ := hy
  refine ⟨valueNeZero_653 h1 (le_max_left _ _), valueNeZero_653 h2 (le_max_left _ _), ?_⟩
  rw [maxIdentity_145 h1 h4, maxIdentity_145 h2 h5, h3, h6Impl]

theorem minDistinct {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ logSize x = logSize x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ logSize y = logSize y') :
    min x y ≠ 0 ∧ min x' y' ≠ 0 ∧ logSize (min x y) = logSize (min x' y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, h6Impl⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x' y' with e | e <;> rw [e] <;> assumption
  · rw [minIdentity_14 h1 h4, minIdentity_14 h2 h5, h3, h6Impl]

theorem divNeZeroNe {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ logSize x = logSize x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ logSize y = logSize y') :
    x / y ≠ 0 ∧ x' / y' ≠ 0 ∧ logSize (x / y) = logSize (x' / y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, h6Impl⟩ := hy
  refine ⟨div_ne_zero h1 h4, div_ne_zero h2 h5, ?_⟩
  rw [(primrecSuccIdentity_217 h1 h4).1, (primrecSuccIdentity_217 h2 h5).1, h3, h6Impl]

theorem powDistinct_34 {x x' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ logSize x = logSize x') :
    x ^ 2 ≠ 0 ∧ x' ^ 2 ≠ 0 ∧ logSize (x ^ 2) = logSize (x' ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨pow_ne_zero _ h1, pow_ne_zero _ h2, ?_⟩
  rw [pow_two, pow_two, (mulEqPrimrecSucc_16 h1 h1).1, (mulEqPrimrecSucc_16 h2 h2).1, h3]

theorem supDistinct {F ι : Type} [Field F] (s : Finset ι) (u v : Valuation F Γ)
    (f : ι → F) (hs : ∀ g, logSize (u g) = logSize (v g)) (q0 : ι) (h0 : q0 ∈ s) (hq0Impl : f q0 ≠ 0) :
    (s.sup fun q => u (f q)) ≠ 0 ∧ (s.sup fun q => v (f q)) ≠ 0 ∧
      logSize (s.sup fun q => u (f q)) = logSize (s.sup fun q => v (f q)) := by
  have hNeInProof : s.Nonempty := ⟨q0, h0⟩
  obtain ⟨q1Impl, hq1Impl, e1⟩ := Finset.exists_mem_eq_sup s hNeInProof fun q => u (f q)
  obtain ⟨q2Impl, hq2Impl, e2⟩ := Finset.exists_mem_eq_sup s hNeInProof fun q => v (f q)
  have a1 : v (f q1Impl) ≤ v (f q2Impl) := by
    rw [← e2]; exact Finset.le_sup (f := fun q => v (f q)) hq1Impl
  have a2 : u (f q2Impl) ≤ u (f q1Impl) := by
    rw [← e1]; exact Finset.le_sup (f := fun q => u (f q)) hq2Impl
  have a3 : u (f q0) ≤ u (f q1Impl) := by
    rw [← e1]; exact Finset.le_sup (f := fun q => u (f q)) h0
  have a4Impl : v (f q0) ≤ v (f q2Impl) := by
    rw [← e2]; exact Finset.le_sup (f := fun q => v (f q)) h0
  have n1 : u (f q1Impl) ≠ 0 := valueNeZero_653 ((u.ne_zero_iff).2 hq0Impl) a3
  have n2Impl : v (f q2Impl) ≠ 0 := valueNeZero_653 ((v.ne_zero_iff).2 hq0Impl) a4Impl
  have hNeZeroIffDistinct : v (f q1Impl) ≠ 0 := (v.ne_zero_iff).2 ((u.ne_zero_iff).1 n1)
  have hNeZeroIffDistinct_2 : u (f q2Impl) ≠ 0 := (u.ne_zero_iff).2 ((v.ne_zero_iff).1 n2Impl)
  rw [e1, e2]
  refine ⟨n1, n2Impl, le_antisymm ?_ ?_⟩
  · rw [hs]; exact ofLexLe hNeZeroIffDistinct n2Impl a1
  · rw [← hs]; exact ofLexLe hNeZeroIffDistinct_2 n1 a2

theorem primrecSuccEqZero_162 {F ι : Type} [Field F] (s : Finset ι) (v : Valuation F Γ)
    (f : ι → F) (hvImpl : ∀ g, ord (v g) = 0) (hNeInProof : s.Nonempty) :
    ord (s.sup fun q => v (f q)) = 0 := by
  obtain ⟨q1Impl, -, e1⟩ := Finset.exists_mem_eq_sup s hNeInProof fun q => v (f q)
  rw [e1]
  exact hvImpl _

theorem primrecSuccIdentity_191 {x y : Γ} (hx : ord x = 0) (hy : ord y = 0) :
    ord (max x y) = 0 ∧ ord (min x y) = 0 := by
  constructor
  · rcases max_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption

theorem primrecSuccDistinct_3 {x y : Γ} (hx : x ≠ 0 ∧ ord x = 0) (hy : y ≠ 0 ∧ ord y = 0) :
    x / y ≠ 0 ∧ ord (x / y) = 0 := by
  refine ⟨div_ne_zero hx.1 hy.1, ?_⟩
  rw [(primrecSuccIdentity_217 hx.1 hy.1).2, hx.2, hy.2, sub_zero]

theorem powNePrimrecSucc {x : Γ} (hx : x ≠ 0 ∧ ord x = 0) : x ^ 2 ≠ 0 ∧ ord (x ^ 2) = 0 := by
  refine ⟨pow_ne_zero _ hx.1, ?_⟩
  rw [pow_two, (mulEqPrimrecSucc_16 hx.1 hx.1).2, hx.2, add_zero]

theorem baseNeZeroIffNe {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u v : Valuation F Γ) (b : Fin 4 → F)
    (hs : ∀ g, logSize (u g) = logSize (v g)) (hb : ∀ k, b k ≠ 0) (hp : coordinateWronskian D b 0 1 ≠ 0) :
    wronskianToPairRatio D u b ≠ 0 ∧ wronskianToPairRatio D v b ≠ 0 ∧ logSize (wronskianToPairRatio D u b) = logSize (wronskianToPairRatio D v b) := by
  have base : ∀ k, u (b k) ≠ 0 ∧ v (b k) ≠ 0 ∧ logSize (u (b k)) = logSize (v (b k)) :=
    fun k => ⟨(u.ne_zero_iff).2 (hb k), (v.ne_zero_iff).2 (hb k), hs _⟩
  have hA : (Finset.univ.sup fun k : Fin 4 => u (b k)) ≠ 0 ∧
      (Finset.univ.sup fun k : Fin 4 => v (b k)) ≠ 0 ∧
      logSize (Finset.univ.sup fun k : Fin 4 => u (b k)) =
        logSize (Finset.univ.sup fun k : Fin 4 => v (b k)) :=
    supDistinct Finset.univ u v b hs 0 (Finset.mem_univ _) (hb 0)
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => u (coordinateWronskian D b q.1 q.2)) ≠ 0 ∧
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D b q.1 q.2)) ≠ 0 ∧
      logSize (Finset.univ.sup fun q : Fin 4 × Fin 4 => u (coordinateWronskian D b q.1 q.2)) =
        logSize (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D b q.1 q.2)) :=
    supDistinct Finset.univ u v (fun q : Fin 4 × Fin 4 => coordinateWronskian D b q.1 q.2) hs (0, 1)
      (Finset.mem_univ _) hp
  have hM := minDistinct (maxDistinct_7 (base 0) (base 1))
    (maxDistinct_7 (base 2) (base 3))
  exact divNeZeroNe (divNeZeroNe hS (powDistinct_34 hA))
    (divNeZeroNe hM hA)

theorem primrecSuccEqZero_145 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (hvImpl : ∀ g, ord (v g) = 0)
    (hb : ∀ k, b k ≠ 0) (hp : coordinateWronskian D b 0 1 ≠ 0) : ord (wronskianToPairRatio D v b) = 0 := by
  have hA : (Finset.univ.sup fun k : Fin 4 => v (b k)) ≠ 0 ∧
      ord (Finset.univ.sup fun k : Fin 4 => v (b k)) = 0 :=
    ⟨(supDistinct Finset.univ v v b (fun _ => rfl) 0 (Finset.mem_univ _) (hb 0)).1,
      primrecSuccEqZero_162 Finset.univ v b hvImpl Finset.univ_nonempty⟩
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D b q.1 q.2)) ≠ 0 ∧
      ord (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D b q.1 q.2)) = 0 :=
    ⟨(supDistinct Finset.univ v v (fun q : Fin 4 × Fin 4 => coordinateWronskian D b q.1 q.2)
        (fun _ => rfl) (0, 1) (Finset.mem_univ _) hp).1,
      primrecSuccEqZero_162 Finset.univ v (fun q : Fin 4 × Fin 4 => coordinateWronskian D b q.1 q.2) hvImpl
        Finset.univ_nonempty⟩
  have base : ∀ k, v (b k) ≠ 0 ∧ v (b k) ≠ 0 ∧ logSize (v (b k)) = logSize (v (b k)) :=
    fun k => ⟨(v.ne_zero_iff).2 (hb k), (v.ne_zero_iff).2 (hb k), rfl⟩
  have hM : min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) ≠ 0 ∧
      ord (min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3)))) = 0 :=
    ⟨(minDistinct (maxDistinct_7 (base 0) (base 1))
        (maxDistinct_7 (base 2) (base 3))).1,
      (primrecSuccIdentity_191 (primrecSuccIdentity_191 (hvImpl (b 0)) (hvImpl (b 1))).1
        (primrecSuccIdentity_191 (hvImpl (b 2)) (hvImpl (b 3))).1).2⟩
  exact (primrecSuccDistinct_3 (primrecSuccDistinct_3 hS (powNePrimrecSucc hA))
    (primrecSuccDistinct_3 hM hA)).2

theorem powBoundOneBound_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : EighthPowerSolution D a) :
    EighthPowerSolution D ![a 0, a 2, a 1, a 3] := by
  obtain ⟨heq, hNeInProof, ⟨oneMemPow, powBoundInProof, oneBound⟩, algebraMapInProof_147⟩ := ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · show a 0 ^ 8 + a 3 ^ 8 = a 2 ^ 8 + a 1 ^ 8
    linear_combination heq
  · intro k
    fin_cases k
    exacts [hNeInProof 0, hNeInProof 2, hNeInProof 1, hNeInProof 3]
  · exact ⟨powBoundInProof, oneMemPow, oneBound⟩
  · intro r s hrs
    have hσ : Function.Injective (![0, 2, 1, 3] : Fin 4 → Fin 4) := by decide
    have e : coordinateWronskian D ![a 0, a 2, a 1, a 3] r s =
        coordinateWronskian D a ((![0, 2, 1, 3] : Fin 4 → Fin 4) r) ((![0, 2, 1, 3] : Fin 4 → Fin 4) s) := by
      fin_cases r <;> fin_cases s <;> rfl
    rw [e]
    exact algebraMapInProof_147 _ _ (hσ.ne hrs)

theorem powBoundOneBound_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : EighthPowerSolution D a) (ζ : F) (hζ : ζ ^ 8 = -1)
    (aevalMvPolynomial_21 : D ζ = 0) : EighthPowerSolution D ![a 0, ζ * a 3, a 2, ζ * a 1] := by
  obtain ⟨heq, hNeInProof, ⟨oneMemPow, powBoundInProof, oneBound⟩, algebraMapInProof_147⟩ := ha
  have hValueNonneg_2 : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · show a 0 ^ 8 + (ζ * a 1) ^ 8 = (ζ * a 3) ^ 8 + a 2 ^ 8
    linear_combination heq + (a 1 ^ 8 - a 3 ^ 8) * hζ
  · intro k
    fin_cases k
    exacts [hNeInProof 0, mul_ne_zero hValueNonneg_2 (hNeInProof 3), hNeInProof 2, mul_ne_zero hValueNonneg_2 (hNeInProof 1)]
  · show a 0 ^ 8 ≠ (ζ * a 3) ^ 8
    intro h
    apply oneBound
    linear_combination h + a 3 ^ 8 * hζ
  · exact powBoundInProof
  · show a 0 ^ 8 + (ζ * a 1) ^ 8 ≠ 0
    intro h
    apply oneMemPow
    linear_combination h - a 1 ^ 8 * hζ
  · intro r s hrs
    have hσ : Function.Injective (![0, 3, 2, 1] : Fin 4 → Fin 4) := by decide
    have hc : ∀ r, (![1, ζ, 1, ζ] : Fin 4 → F) r ≠ 0 := by
      intro r
      fin_cases r
      exacts [one_ne_zero, hValueNonneg_2, one_ne_zero, hValueNonneg_2]
    have e : coordinateWronskian D ![a 0, ζ * a 3, a 2, ζ * a 1] r s =
        (![1, ζ, 1, ζ] : Fin 4 → F) r * (![1, ζ, 1, ζ] : Fin 4 → F) s *
          coordinateWronskian D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) r) ((![0, 3, 2, 1] : Fin 4 → Fin 4) s) := by
      fin_cases r <;> fin_cases s <;> simp [coordinateWronskian, Derivation.leibniz, aevalMvPolynomial_21] <;> ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero (hc r) (hc s)) (algebraMapInProof_147 _ _ (hσ.ne hrs))

theorem algebraMapInProof_130 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : EighthPowerSolution D a)
    (i : Fin 3) : EighthPowerSolution D (pairingTuple (algebraMap K F z) i a) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  fin_cases i
  · exact ha
  · exact powBoundOneBound_7 D a ha
  · exact powBoundOneBound_8 D a ha _ hζ (D.map_algebraMap z)

theorem algebraMapNePrimrecSucc_2 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : DirectionalSystem 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : EighthPowerSolution D a) (i : Fin 3) :
    EighthPowerSolution D (pairingTuple (algebraMap K F z) i a) ∧ wronskianToPairRatio D S.baseValuation (pairingTuple (algebraMap K F z) i a) ≠ 0 ∧
      ord (wronskianToPairRatio D S.baseValuation (pairingTuple (algebraMap K F z) i a)) = 0 ∧
      ∀ d, 0 ≤ ord (wronskianToPairRatio D (S.w d) (pairingTuple (algebraMap K F z) i a)) →
        wronskianToPairRatio D (S.w d) (pairingTuple (algebraMap K F z) i a) ≤ wronskianToPairRatio D S.baseValuation (pairingTuple (algebraMap K F z) i a) := by
  have aevalElim_16 := algebraMapInProof_130 D a z hz ha i
  have hb := aevalElim_16.ne
  have hp := aevalElim_16.coordinateWronskian_ne_zero 0 1 (by decide)
  have h0 := baseNeZeroIffNe D S.baseValuation S.baseValuation _ (fun _ => rfl) hb hp
  have subgroupZMod_3 := primrecSuccEqZero_145 D S.baseValuation _ S.ord_baseValuation_eq_zero hb hp
  refine ⟨aevalElim_16, h0.1, subgroupZMod_3, fun d hd => ?_⟩
  obtain ⟨hn1, hn2, hl⟩ := baseNeZeroIffNe D (S.w d) S.baseValuation _ (S.size d) hb hp
  exact (primrecSuccIff_76 hn1 hn2).2 (Or.inr ⟨hl, by rw [subgroupZMod_3]; exact hd⟩)

end inlPrimrecSucc

theorem inlPrimrecSucc : PlaceMaxPermConditionCondition := by
  intro hC hT hF hN coreInProof_94 hE hO hFu hNu hSp K F _ _ _ _ _ D a z B C hz ha hm hb polynomialPadicAlgCl_2
  obtain ⟨⟨inlInProof, dirInProof_11⟩, X, ⟨x0, hTopEqPosOfNeZero⟩, hallImpl⟩ := hE K F D a z B C hz ha hm hb polynomialPadicAlgCl_2
  have hX : X ≠ 0 := hTopEqPosOfNeZero.1.1
  have hPrimrecSuccEqZero_3 : ord X = 0 := hTopEqPosOfNeZero.1.2.1
  have step : ∀ x d x' d', C.Edge ⟨x, d⟩ ⟨x', d'⟩ →
      xi2 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 → Top (C.S x') a (algebraMap K F z) X :=
    fun x d x' d' he h => hallImpl x' (inlPrimrecSucc.algebraMapEqPow_3 hT coreInProof_94 K F D a z B C hz ha X hX hPrimrecSuccEqZero_3 x x' d d' he h)
  refine ⟨X, hX, ?_⟩
  rcases inlPrimrecSucc.algebraMapInProof_88 hC K F D (C.S x0) a z X hz ha hTopEqPosOfNeZero with hout | ⟨i, hAlgebraMap_8⟩
  · left
    have hAlgebraMapEqBy_5 : ∀ x, NoBoundedPairingAt D (C.S x).baseValuation (C.S x).δ0 a (algebraMap K F z) X ∧ Top (C.S x) a (algebraMap K F z) X := by
      refine inlPrimrecSucc.backRelation C _ ?_ x0 ⟨hout, hTopEqPosOfNeZero⟩
      rintro x d x' d' he ⟨subringIdentity_59, htx⟩
      have subgroupZMod_3 := hO K F D (C.S x) a z X hz ha htx subringIdentity_59 d
      have ht' := step x d x' d' he subgroupZMod_3.2.1
      refine ⟨⟨?_, ht'.2.1, ht'.2.2.1⟩, ht'⟩
      rintro ⟨q, hq⟩
      obtain ⟨s, hs⟩ := ((hT K F D (C.S x') a z X hz ha).2 d').2.2 q.1 ⟨q.2, hq⟩
      exact subgroupZMod_3.1 ⟨(q.1, s), (inlPrimrecSucc.algebraMapIff_56 coreInProof_94 K F D a z B C hz ha x x' d d' he (q.1, s)).2 hs⟩
    intro x d
    exact hO K F D (C.S x) a z X hz ha (hAlgebraMapEqBy_5 x).2 (hAlgebraMapEqBy_5 x).1 d
  · by_cases hfull : FlatAt D (C.S x0).baseValuation (C.S x0).δ0 (pairingTuple (algebraMap K F z) i a) X
    · right
      have hflatImpl : ∀ x, Flat (C.S x) (pairingTuple (algebraMap K F z) i a) X := by
        refine inlPrimrecSucc.backRelation C _ ?_ x0 (hFu K F D (C.S x0) a z X hz ha hTopEqPosOfNeZero i hfull)
        intro x d x' d' he hfx
        have hfd := hfx.2.2.2 d
        have ht' := step x d x' d' he (inlPrimrecSucc.algebraMapEqPow_14 hC K F D (C.S x) a z X hz ha i d hfd.1)
        have hFiniteDimensionalIdentity_4 := inlPrimrecSucc.fullAlgebraMap_2 hC coreInProof_94 K F D a z B C hz ha X x x' d d' he ht' i hfd
        obtain ⟨s, hs, -, -⟩ := hFiniteDimensionalIdentity_4.1
        have hz' := inlPrimrecSucc.algebraMapInProof_110 hC hT hO K F D (C.S x') a z X hz ha ht' i s d' hs
        have hFullEqBy : FlatAt D (C.S x').baseValuation (C.S x').δ0 (pairingTuple (algebraMap K F z) i a) X := by
          by_contra hn
          exact (hNu K F D (C.S x') a z X hz ha ht' i hz' hn).2.1 d' hFiniteDimensionalIdentity_4
        exact hFu K F D (C.S x') a z X hz ha ht' i hFullEqBy
      have := C.finite
      have : Nonempty C.V := ⟨x0⟩
      obtain ⟨x1, hx1⟩ := Finite.exists_max fun x => logSize (wronskianToPairRatio D (C.S x).baseValuation (pairingTuple (algebraMap K F z) i a))
      generalize hL : wronskianToPairRatio D (C.S x1).baseValuation (pairingTuple (algebraMap K F z) i a) = L at hx1
      have hmax : ∀ x, wronskianToPairRatio D (C.S x).baseValuation (pairingTuple (algebraMap K F z) i a) = L → EtaleCoordinatesCondition_4 (C.S x) (pairingTuple (algebraMap K F z) i a) L := by
        intro x hx
        obtain ⟨hOfLex_4, -, -, hle⟩ := inlPrimrecSucc.algebraMapNePrimrecSucc_2 K F D (C.S x) a z hz ha i
        have hst := hSp K F D (C.S x) (pairingTuple (algebraMap K F z) i a) z X hz hOfLex_4 (hflatImpl x) (fun d => hle d (by
          rcases C.kinds x d with ⟨⟨x', d'⟩, he⟩ | hk | hk
          · obtain ⟨len, hlen, hI⟩ := inlPrimrecSucc.lenEqAlgebraMap coreInProof_94 K F D a z B C hz ha x x' d d' he
            exact inlPrimrecSucc.oNonneg hlen (hI i).2 (hx1 x') (by rw [hx])
          · exact (inlPrimrecSucc.primrecSuccNonneg_21 hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inl hk) i).2
          · exact (inlPrimrecSucc.primrecSuccNonneg_21 hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inr hk) i).2))
        rw [hx] at hst
        exact hst
      have hM : ∀ x, wronskianToPairRatio D (C.S x).baseValuation (pairingTuple (algebraMap K F z) i a) = L := by
        refine inlPrimrecSucc.backRelation C _ ?_ x1 hL
        intro x d x' d' he hx
        have hst := hmax x hx
        obtain ⟨-, hNeInProof, subgroupZMod_3, -⟩ := inlPrimrecSucc.algebraMapNePrimrecSucc_2 K F D (C.S x) a z hz ha i
        obtain ⟨-, hne', argumentInProof_418, -⟩ := inlPrimrecSucc.algebraMapNePrimrecSucc_2 K F D (C.S x') a z hz ha i
        obtain ⟨len, -, hI⟩ := inlPrimrecSucc.lenEqAlgebraMap coreInProof_94 K F D a z B C hz ha x x' d d' he
        have h1 := (hI i).2
        have h2 : ord (wronskianToPairRatio D ((C.S x).w d) (pairingTuple (algebraMap K F z) i a)) = 0 := by
          rw [hst.2.1 d, ← hx]; exact subgroupZMod_3
        rw [h2] at h1
        simp only [Int.cast_zero, mul_zero, sub_zero] at h1
        rw [← hx]
        exact inlPrimrecSucc.unfoldPrimrecSuccEq hne' hNeInProof h1 (by rw [argumentInProof_418, subgroupZMod_3])
      exact ⟨i, L, fun x => ⟨hflatImpl x, hmax x (hM x)⟩⟩
    · exfalso
      obtain ⟨Φ, hΦ⟩ : ∃ Φ : C.V → ℝ, ∀ x,
          Φ x = logSize (smallerPairValuationRatio (C.S x).baseValuation (pairingTuple (algebraMap K F z) i a) * maxWronskianRatio D (C.S x).baseValuation a) := ⟨_, fun _ => rfl⟩
      obtain ⟨Z, hZImpl⟩ : ∃ Z : C.V → Prop, ∀ x, Z x ↔ (Top (C.S x) a (algebraMap K F z) X ∧
          MaxNonnegativeFullCondition D (C.S x).baseValuation (C.S x).δ0 (pairingTuple (algebraMap K F z) i a) X ∧
          ¬ FlatAt D (C.S x).baseValuation (C.S x).δ0 (pairingTuple (algebraMap K F z) i a) X) := ⟨_, fun _ => Iff.rfl⟩
      have hnext : ∀ x d x' d', Z x → C.Edge ⟨x, d⟩ ⟨x', d'⟩ →
          xi2 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 → Z x' := by
        intro x d x' d' hx he hxi
        rw [hZImpl] at hx
        have ht' := step x d x' d' he hxi
        obtain ⟨s, hs, -, -⟩ := hx.2.1
        obtain ⟨s', hs'⟩ := ((hT K F D (C.S x) a z X hz ha).2 d).2.2 i ⟨s, hs⟩
        have hr' := (inlPrimrecSucc.algebraMapIff_56 coreInProof_94 K F D a z B C hz ha x x' d d' he (i, s')).1 hs'
        rw [hZImpl]
        refine ⟨ht', inlPrimrecSucc.algebraMapInProof_110 hC hT hO K F D (C.S x') a z X hz ha ht' i s' d' hr', ?_⟩
        intro hf
        have hfl := hFu K F D (C.S x') a z X hz ha ht' i hf
        have hback := inlPrimrecSucc.fullAlgebraMap_2 hC coreInProof_94 K F D a z B C hz ha X x' x d' d (C.symm _ _ he) hx.1 i
          (hfl.2.2.2 d')
        exact (hNu K F D (C.S x) a z X hz ha hx.1 i hx.2.1 hx.2.2).2.1 d hback
      have := C.finite
      obtain ⟨x1, hExistsMaxImageToFinite, hx1⟩ := Set.exists_max_image {x | Z x} Φ (Set.toFinite _)
        ⟨x0, (hZImpl x0).2 ⟨hTopEqPosOfNeZero, hAlgebraMap_8, hfull⟩⟩
      have hM : ∀ x, Z x ∧ Φ x = Φ x1 := by
        refine inlPrimrecSucc.backRelation C _ ?_ x1 ⟨hExistsMaxImageToFinite, rfl⟩
        rintro x d x' d' he ⟨hx, polynomialAeval_27⟩
        have hx' := (hZImpl x).1 hx
        have mvPolynomialInProof_1019 := hNu K F D (C.S x) a z X hz ha hx'.1 i hx'.2.1 hx'.2.2
        have hdir : ∀ d, xi2 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 →
            0 ≤ ord (smallerPairValuationRatio ((C.S x).w d) (pairingTuple (algebraMap K F z) i a) * maxWronskianRatio D ((C.S x).w d) a) := by
          intro d hd
          rcases C.kinds x d with ⟨⟨x'', d''⟩, heImpl⟩ | hk | hk
          · have hZImpl_2 := hnext x d x'' d'' hx heImpl hd
            obtain ⟨len, hlen, hI⟩ := inlPrimrecSucc.lenEqAlgebraMap coreInProof_94 K F D a z B C hz ha x x'' d d'' heImpl
            have h2 := hx1 x'' hZImpl_2
            rw [hΦ, hΦ] at h2
            rw [hΦ, hΦ] at polynomialAeval_27
            exact inlPrimrecSucc.oNonneg hlen (hI i).1 h2 polynomialAeval_27
          · exact (inlPrimrecSucc.primrecSuccNonneg_21 hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inl hk) i).1
          · exact (inlPrimrecSucc.primrecSuccNonneg_21 hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inr hk) i).1
        obtain ⟨hxi, hMulVecMulVec⟩ := mvPolynomialInProof_1019.2.2 hdir d
        refine ⟨hnext x d x' d' hx he hxi, ?_⟩
        obtain ⟨len, -, hI⟩ := inlPrimrecSucc.lenEqAlgebraMap coreInProof_94 K F D a z B C hz ha x x' d d' he
        have h1 := (hI i).1
        rw [hMulVecMulVec] at h1
        simp only [Int.cast_zero, mul_zero, sub_zero] at h1
        rw [hΦ x', h1, ← hΦ x]
        exact polynomialAeval_27
      have hxm := (hZImpl inlInProof).1 (hM inlInProof).1
      exact (hNu K F D (C.S inlInProof) a z X hz ha hxm.1 i hxm.2.1 hxm.2.2).1 dirInProof_11

end Arithmetic.FourTermEighthPowers
