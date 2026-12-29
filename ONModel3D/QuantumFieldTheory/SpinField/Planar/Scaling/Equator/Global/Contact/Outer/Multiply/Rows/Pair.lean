module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Rows

/-! The two-core regularizing factor is a bounded magnetic signal.
Each marginal reads only one annulus. The joint law uses the full
exterior of both cores, including the space between their buffers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Rows

open Filter Critical MeasureTheory UniqueCFT.Entropy Loop.Time.Light
open Equator.Plane (block)
open Equator.Plane.Bridge (Config)
open Equator.Plane.Bridge.Bits (table)
open Entry.Reveal (seen)
open Entry (Head head rim observe)
open Recovery.Plane (Realization Transports)
open Redraw (flag)

variable {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {μ : FieldLaw 2} {ν : ProbabilityMeasure Config} {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {F : ℕ → Config → Field 2} (r : Realization ρ ν.toMeasure μ π g F)
    {j : ι → ℕ} {V : Ultrafilter ι} (hj : Tendsto j V atTop)
    {A B P Q R : Sites} {k : ℕ → ℕ} {I J : Type} [DecidableEq I] [DecidableEq J]
    {a : ∀ n, Head (A n) (P n) (k n) → I} {b : ∀ n, Head (B n) (Q n) (k n) → J}
    {L : Field 2 → I} {N : Field 2 → J}

variable (ha : ∀ n, A n ⊆ P n) (hb : ∀ n, B n ⊆ Q n) (hd : ∀ n, Disjoint (P n) (Q n))
    (hR : ∀ n, P n ∪ Q n ⊆ R n)

def coin (ν : ProbabilityMeasure Config) {A P : Finset Sweep.Site}
    {k : ℕ} (a : Head A P k → I) (i : I) (σ : Config) :=
  let u := rim A P k σ
  Clamp.mass (Clamp.kernel ν.toMeasure (head A P k) u) (fun x => a (x,u)) i

theorem coin_unit (ν : ProbabilityMeasure Config) {A P : Finset Sweep.Site}
    {k : ℕ} (a : Head A P k → I) (i : I) (σ : Config) :
    0 ≤ coin ν a i σ ∧ coin ν a i σ ≤ 1 :=
  Reset.kernel_label_unit ν k a (rim A P k σ) i

def jointCoin (ν : ProbabilityMeasure Config) {A B P Q : Finset Sweep.Site}
    (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q) (R : Finset Sweep.Site) (k : ℕ)
    (a : Head A P k → I) (b : Head B Q k → J) (i : I) (l : J) (σ : Config) :=
  Reset.labelProbability (Reset.siteTable ν ha hb hd R k) a b
    (rim A P k σ) (rim B Q k σ) (observe (block k R \ (block k P ∪ block k Q)) σ) i l

theorem jointCoin_nonneg [Fintype I] [Fintype J] (ν : ProbabilityMeasure Config)
    {A B P Q : Finset Sweep.Site} (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q)
    (R : Finset Sweep.Site) (k : ℕ) (a : Head A P k → I) (b : Head B Q k → J)
    (i : I) (l : J) (σ : Config) : 0 ≤ jointCoin ν ha hb hd R k a b i l σ :=
  (Reset.labelProbability_unit ν (R := R) ha hb hd k a b i l (rim A P k σ) (rim B Q k σ)
    (observe (block k R \ (block k P ∪ block k Q)) σ)).1

private theorem scale_observe (ν : ProbabilityMeasure Config) {A B P Q R : Finset Sweep.Site}
    (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q) (hR : P ∪ Q ⊆ R) (k : ℕ)
    (a : Head A P k → I) (b : Head B Q k → J) (u : ℝ) (σ : Config) :
    (Reset.siteScale ν ha hb hd hR k a b u (observe (block k R) σ)).re =
      let i := a (head A P k σ)
      let l := b (head B Q k σ)
      Real.sqrt (jointCoin ν ha hb hd R k a b i l σ) /
        Real.sqrt (coin ν a i σ + u) / Real.sqrt (coin ν b l σ + u) := by
  let p := Reset.siteTable ν ha hb hd R k
  let i := a (head A P k σ)
  let l := b (head B Q k σ)
  let c := rim A P k σ
  let d := rim B Q k σ
  change Real.sqrt (jointCoin ν ha hb hd R k a b i l σ) /
    Real.sqrt (Reset.labelMass (Label.left p) a c i + u) /
    Real.sqrt (Reset.labelMass (Label.right p) b d l + u) = _
  rw [Reset.labelMass,Reset.labelMass,
    show Reset.conditional (Label.left p) c = Clamp.kernel ν.toMeasure (head A P k) c from
      funext (Reset.conditional_site_left ν ha hb hd R k c),
    show Reset.conditional (Label.right p) d = Clamp.kernel ν.toMeasure (head B Q k) d from
      funext (Reset.conditional_site_right ν ha hb hd R k d)]
  rfl

set_option maxHeartbeats 800000 in
include r hj in
theorem scale_signal [Fintype I] [Fintype J]
    (hL : ∀ i, MeasurableSet (L ⁻¹' {i})) (hN : ∀ i, MeasurableSet (N ⁻¹' {i}))
    (hs : Strong (A := A) (P := P) (k := k) ρ π g L a)
    (ht : Strong (A := B) (P := Q) (k := k) ρ π g N b)
    (hp : Digits ρ ν μ π g (fun n => P n \ A n) k)
    (hq : Digits ρ ν μ π g (fun n => Q n \ B n) k)
    (hu : Digits ρ ν μ π g (fun n => R n \ (A n ∪ B n)) k)
    {u : ℝ} (hr : 0 < u) :
    Signal ρ μ π g j V (fun p σ =>
      let n := j p
      (Reset.siteScale ν (ha n) (hb n) (hd n) (hR n) (k n) (a n) (b n) u
        (observe (block (k n) (R n)) σ)).re) := by
  let x (p : ι) (σ : Config) := a (j p) (head (A (j p)) (P (j p)) (k (j p)) σ)
  let y (p : ι) (σ : Config) := b (j p) (head (B (j p)) (Q (j p)) (k (j p)) σ)
  let f (i : I) (l : J) (p : ι) (σ : Config) :=
    let n := j p
    Real.sqrt (jointCoin ν (ha n) (hb n) (hd n) (R n) (k n) (a n) (b n) i l σ) /
      Real.sqrt (coin ν (a n) i σ + u) / Real.sqrt (coin ν (b n) l σ + u)
  have hf (i : I) (l : J) : Signal ρ μ π g j V (f i l) := by
    have h := joint_signal r hj ha hb hd hR hL hN hs ht hu i l
    have h₁ := h.sqrt r.mesh r.field (fun p σ => jointCoin_nonneg ν (ha (j p)) (hb (j p))
      (hd (j p)) (R (j p)) (k (j p)) (a (j p)) (b (j p)) i l σ)
    have h₂ := h₁.div_sqrt (hs.mass r hj hL hp i) r.mesh r.field
      (fun p σ => (coin_unit ν (a (j p)) i σ).1) hr
    exact h₂.div_sqrt (ht.mass r hj hN hq l) r.mesh r.field
      (fun p σ => (coin_unit ν (b (j p)) l σ).1) hr
  have hsel (i : I) := Signal.select (a := y) (b := f i) r.mesh r.field
    (ht.signal r hj hN) (hf i)
  have he := Signal.select (a := x) (b := fun i p σ => f i (y p σ) p σ)
    r.mesh r.field (hs.signal r hj hL) hsel
  convert he using 1
  funext p σ
  exact scale_observe ν (ha (j p)) (hb (j p)) (hd (j p)) (hR (j p)) (k (j p))
    (a (j p)) (b (j p)) u σ

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
