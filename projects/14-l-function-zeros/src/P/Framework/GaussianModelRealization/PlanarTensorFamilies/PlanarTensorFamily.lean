module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.SSupIdentity
public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ExistsFlat
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.TagPreorder

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open Flat (Vleft)

structure WeightedLabelledTensor : Type 1 where
  V : Type
  X : V → Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  [fintypeX : ∀ v, Fintype (X v)]
  T : (∀ v, X v) → ℚ
  y : V → EuclideanPlane
  wt : ∀ v, X v → ℝ
  weightOffset : ℝ

attribute [instance] WeightedLabelledTensor.fintypeV WeightedLabelledTensor.decEqV WeightedLabelledTensor.fintypeX

def recInProof_2 (p : EuclideanPlane) : EuclideanPlane := !₂[p 0, -p 1]

namespace WeightedLabelledTensor
def flatValue (F : Flat) (a : WeightedLabelledTensor) : ℝ := (polynomialGNonneg F.toTensorValuation a.y).sSupInProof_2 a.T a.wt + a.weightOffset
open Classical in
def ex (F : Flat) (G : ℝ) (a : WeightedLabelledTensor) : ℝ := if a.T = 0 then 0 else Real.exp (a.flatValue F / G)
def totalWeight (a : WeightedLabelledTensor) (x : ∀ v, a.X v) : ℝ := ∑ v, a.wt v (x v) + a.weightOffset

def up (a : WeightedLabelledTensor) (c : ℝ) : WeightedLabelledTensor := { a with weightOffset := a.weightOffset + c }
def withTensor (a : WeightedLabelledTensor) (T : (∀ v, a.X v) → ℚ) : WeightedLabelledTensor := { a with T := T }
def withLabelsAndWeights (a : WeightedLabelledTensor) (y : a.V → EuclideanPlane) (wt : ∀ v, a.X v → ℝ) (argumentInProof_399 : ℝ) : WeightedLabelledTensor :=
  { a with y := y, wt := wt, weightOffset := argumentInProof_399 }
def rescale (a : WeightedLabelledTensor) (t : ℝ) : WeightedLabelledTensor := a.withLabelsAndWeights (fun v => t • a.y v) (fun v x => t * a.wt v x) (t * a.weightOffset)
def shift (a : WeightedLabelledTensor) (c : EuclideanPlane) : WeightedLabelledTensor := a.withLabelsAndWeights (fun v => a.y v + c) a.wt a.weightOffset
def reflectLabels (a : WeightedLabelledTensor) : WeightedLabelledTensor := a.withLabelsAndWeights (fun v => recInProof_2 (a.y v)) a.wt a.weightOffset

def mul (a b : WeightedLabelledTensor) : WeightedLabelledTensor where
  V := a.V ⊕ b.V
  X := Sum.rec a.X b.X
  fintypeX := Sum.rec a.fintypeX b.fintypeX
  T z := a.T (fun v => z (.inl v)) * b.T fun v => z (.inr v)
  y := Sum.elim a.y b.y
  wt := Sum.rec a.wt b.wt
  weightOffset := a.weightOffset + b.weightOffset

open Classical in
def mvPolynomialIdentity {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] (y : V → EuclideanPlane) : WeightedLabelledTensor where
  V := V
  X _ := M
  T z := if ∀ u v, z u = z v then 1 else 0
  y := y
  wt _ _ := 0
  weightOffset := 0

open Classical in
def recGt (a : WeightedLabelledTensor) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → EuclideanPlane) : WeightedLabelledTensor where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ => M
  fintypeX := Sum.rec a.fintypeX fun _ => inferInstance
  T z := if ∀ p, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ => 0
  weightOffset := a.weightOffset

open Classical in
def recInProof {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)]
    [∀ i, DecidableEq (L i)] [∀ i l, Fintype (X i l)] (i : ι) (T : (∀ l, X i l) → ℚ)
    (z : ∀ p : Σ i, L i, Option (X p.1 p.2)) : ℚ :=
  if ∀ j l, j ≠ i → z ⟨j, l⟩ = none then ∑ x, if ∀ l, z ⟨i, l⟩ = some (x l) then T x else 0 else 0

open Classical in
def recInl_2 (a : WeightedLabelledTensor) {M : Type} [Fintype M] (v₀ : a.V) (c : a.X v₀ → M) (Y : M → WeightedLabelledTensor) : WeightedLabelledTensor where
  V := a.V ⊕ Σ m, (Y m).V
  X := Sum.rec a.X fun p => Option ((Y p.1).X p.2)
  fintypeX := Sum.rec a.fintypeX fun _ => inferInstance
  T z := a.T (fun v => z (.inl v)) *
    recInProof (X := fun m => (Y m).X) (c (z (.inl v₀))) (Y _).T fun p => z (.inr p)
  y := Sum.elim a.y fun p => (Y p.1).y p.2
  wt := Sum.rec (fun v x => a.wt v x + if h : v = v₀ then (Y (c (h ▸ x))).weightOffset else 0)
    fun p o => o.elim 0 ((Y p.1).wt p.2)
  weightOffset := a.weightOffset

open Classical in
def recInProof_3 (a : WeightedLabelledTensor) (v₀ : a.V) (g : a.X v₀ → ℝ) : WeightedLabelledTensor :=
  a.withLabelsAndWeights a.y (fun v x => a.wt v x + if h : v = v₀ then g (h ▸ x) else 0) a.weightOffset
end WeightedLabelledTensor

structure ZModPlaceHpRecData (𝕜 : Type) {V V' : Type} (X : V → Type) (X' : V' → Type) (y : V → EuclideanPlane)
    (y' : V' → EuclideanPlane) : Type 1 where
  Z : Type
  [zMod_35 : Fintype Z]
  place : Z → EuclideanPlane
  p : V → Z
  p' : V' → Z
  hp : ∀ v, y v = place (p v)
  hp' : ∀ v, y' v = place (p' v)
  A : Z → (∀ v, X v) → (∀ v, X' v) → 𝕜
  loc : ∀ z x₁ x₂ x₁' x₂', (∀ v, p v = z → x₁ v = x₂ v) → (∀ v, p' v = z → x₁' v = x₂' v) →
    A z x₁ x₁' = A z x₂ x₂'

attribute [instance] ZModPlaceHpRecData.zMod_35

def WeightedLabelledTensor.MatrixTranslateIsSymmPhaseCases (a b : WeightedLabelledTensor) : Prop :=
  ∃ S : ZModPlaceHpRecData ℚ a.X b.X a.y b.y, (∀ x, a.T x = ∑ x', (∏ z, S.A z x x') * b.T x') ∧
    ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → a.totalWeight x ≤ b.totalWeight x'

def WeightedLabelledTensor.ZXCondition : WeightedLabelledTensor → WeightedLabelledTensor → Prop := Relation.ReflTransGen WeightedLabelledTensor.MatrixTranslateIsSymmPhaseCases

def WeightedLabelledTensor.TotalDegreeTopCondition (a b : WeightedLabelledTensor) : Prop :=
  ∃ (S : ZModPlaceHpRecData (Polynomial ℚ) a.X b.X a.y b.y) (e : ℕ),
    (∀ x, ∀ i ≤ e, (∑ x', (∏ z, S.A z x x') * Polynomial.C (b.T x')).coeff i =
      if i = e then a.T x else 0) ∧
    ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → a.totalWeight x ≤ b.totalWeight x'

structure PlanarTensorFamily (A : Type) : Type 1 where
  L : Type
  X : L → Type
  [blankInProof_4 : Fintype L]
  [blankInProof_3 : DecidableEq L]
  [fintypeX : ∀ l, Fintype (X l)]
  T : A → (∀ l, X l) → ℚ
  d : L → EuclideanPlane
  wt : ∀ l, X l → ℝ
  weightOffset : ℝ

attribute [instance] PlanarTensorFamily.blankInProof_4 PlanarTensorFamily.blankInProof_3 PlanarTensorFamily.fintypeX

namespace PlanarTensorFamily
variable {A B : Type}
def labelRadius (e : PlanarTensorFamily A) : ℝ := ⨆ l, ‖e.d l‖
def totalWeight (e : PlanarTensorFamily A) (x : ∀ l, e.X l) : ℝ := ∑ l, e.wt l (x l) + e.weightOffset
def up (e : PlanarTensorFamily A) (c : ℝ) : PlanarTensorFamily A := { e with weightOffset := e.weightOffset + c }
def rescale (e : PlanarTensorFamily A) (t : ℝ) : PlanarTensorFamily A :=
  { e with d := fun l => t • e.d l, wt := fun l x => t * e.wt l x, weightOffset := t * e.weightOffset }
def reflectLabels (e : PlanarTensorFamily A) : PlanarTensorFamily A := { e with d := fun l => recInProof_2 (e.d l) }
def comap (e : PlanarTensorFamily A) (f : B → A) : PlanarTensorFamily B := { e with T := fun b => e.T (f b) }

open Classical in
def subInProof_9 (A : Type) [Fintype A] : PlanarTensorFamily A where
  L := Unit
  X _ := A
  T ω z := if z () = ω then 1 else 0
  d _ := 0
  wt _ _ := 0
  weightOffset := 0

def mul (e : PlanarTensorFamily A) (e' : PlanarTensorFamily B) : PlanarTensorFamily (A × B) where
  L := e.L ⊕ e'.L
  X := Sum.rec e.X e'.X
  fintypeX := Sum.rec e.fintypeX e'.fintypeX
  T ω z := e.T ω.1 (fun l => z (.inl l)) * e'.T ω.2 fun l => z (.inr l)
  d := Sum.elim e.d e'.d
  wt := Sum.rec e.wt e'.wt
  weightOffset := e.weightOffset + e'.weightOffset

open Classical in
def pi {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, PlanarTensorFamily (A p)) : PlanarTensorFamily (∀ p, A p) where
  L := Σ p, (e p).L
  X l := (e l.1).X l.2
  T ω z := ∏ p, (e p).T (ω p) fun l => z ⟨p, l⟩
  d l := (e l.1).d l.2
  wt l := (e l.1).wt l.2
  weightOffset := ∑ p, (e p).weightOffset

open Classical in
def glue {ι : Type} [Fintype ι] (a : ι → PlanarTensorFamily A) : PlanarTensorFamily (ι × A) where
  L := Option (Σ i, (a i).L)
  X := Option.rec ι fun p => Option ((a p.1).X p.2)
  fintypeX := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω.1 then
    WeightedLabelledTensor.recInProof (X := fun i => (a i).X) ω.1 ((a ω.1).T ω.2) fun p => z (some p) else 0
  d := fun o => o.elim 0 fun p => (a p.1).d p.2
  wt := Option.rec (fun i => (a i).weightOffset) fun p o => o.elim 0 ((a p.1).wt p.2)
  weightOffset := 0

def MatrixTranslateIsSymmPhaseCases (e e' : PlanarTensorFamily A) : Prop :=
  (∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) ∧ ∃ S : ZModPlaceHpRecData ℚ e.X e'.X e.d e'.d,
    (∀ ω x, e.T ω x = ∑ x', (∏ z, S.A z x x') * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → e.totalWeight x ≤ e'.totalWeight x'

def ZXCondition : PlanarTensorFamily A → PlanarTensorFamily A → Prop := Relation.ReflTransGen MatrixTranslateIsSymmPhaseCases
def Eqv (e e' : PlanarTensorFamily A) : Prop := e.ZXCondition e' ∧ e'.ZXCondition e
def MvPolynomialLenData [Fintype A] (e : PlanarTensorFamily A) : Prop := e.Eqv (subInProof_9 A)
end PlanarTensorFamily

def kernelPairing {A B : Type} [Fintype A] [Fintype B] (s : ℝ) (t : PlanarTensorFamily B) (u : PlanarTensorFamily A) (k : B → A → ℚ) :
    WeightedLabelledTensor where
  V := t.L ⊕ u.L
  X := Sum.rec t.X u.X
  fintypeX := Sum.rec t.fintypeX u.fintypeX
  T z := ∑ β, ∑ α, k β α * t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)
  y := Sum.elim (fun l => t.d l + !₂[0, s]) u.d
  wt := Sum.rec t.wt u.wt
  weightOffset := t.weightOffset + u.weightOffset

open Classical in
def normalizedDiagPairing {A : Type} [Fintype A] (s : ℝ) (t u : PlanarTensorFamily A) : WeightedLabelledTensor :=
  (kernelPairing s t u fun β α => if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A)))

open Classical in
def adjoinIdentity {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) (b : κ → PlanarTensorFamily A)
    (a : ι → PlanarTensorFamily A) (m : Matrix κ ι ℚ) : WeightedLabelledTensor :=
  (kernelPairing s (PlanarTensorFamily.glue b) (PlanarTensorFamily.glue a) fun β α => if β.2 = α.2 then m β.1 α.1 else 0).up
    (-(s * Real.log (Fintype.card A)))

def PlanarTensorFamily.flatValue (F : Flat) {A : Type} [Fintype A] (τ : PlanarTensorFamily A) : ℝ := (normalizedDiagPairing 0 τ (PlanarTensorFamily.subInProof_9 A)).flatValue F

def TagMatrixCondition_3 (F : Flat) {S C R : Type} (𝒰 : Filter S) {A : S → Type} [∀ σ, Fintype (A σ)] (s : ℝ)
    (u : C → ∀ σ, PlanarTensorFamily (A σ)) (t : R → ∀ σ, PlanarTensorFamily (A σ)) (r : CardMonoCondition C R) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    Tendsto (fun σ => (adjoinIdentity s (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m).ex F s) 𝒰 (𝓝 (r.N b a m))

def LabelRadiusTendstoZero {S C : Type} (𝒰 : Filter S) {A : S → Type} (u : C → ∀ σ, PlanarTensorFamily (A σ)) : Prop :=
  ∀ c, Tendsto (fun σ => (u c σ).labelRadius) 𝒰 (𝓝 0)

end ArithmeticProofFramework.FlatRealization
