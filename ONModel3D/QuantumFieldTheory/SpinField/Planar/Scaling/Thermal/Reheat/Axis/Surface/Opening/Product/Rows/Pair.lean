module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Rows.Price

/-! Read the regularized two-core coefficient by conditioning and
finite selection. Each side has the price of its own observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Matrix
open Equator.Contact.Outer.Multiply.Rows
open Equator.Plane (Bit block layer)
open scoped Matrix.Norms.L2Operator
open Equator.Contact.Outer.Entry (Head head observe)
open scoped Topology

variable {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {μ : FieldLaw 2} {β : ℕ → Band} {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {F : ℕ → Config → Field 2} (r : Realization ρ β μ π g F)
    {j : ι → ℕ} {V : Ultrafilter ι} (hj : Tendsto j V atTop)
    {A B P Q R : Sites} {k : ℕ → ℕ} {I J : Type} [DecidableEq I] [DecidableEq J]
    {a : ∀ n, Head (A n) (P n) (k n) → I} {b : ∀ n, Head (B n) (Q n) (k n) → J}
    {L : Field 2 → I} {N : Field 2 → J}

variable (ha : ∀ n, A n ⊆ P n) (hb : ∀ n, B n ⊆ Q n) (hd : ∀ n, Disjoint (P n) (Q n))
    (hR : ∀ n, P n ∪ Q n ⊆ R n)

set_option maxHeartbeats 800000 in
include r hj in
theorem scale_signal [Fintype I] [Fintype J]
    (hL : ∀ i, MeasurableSet (L ⁻¹' {i})) (hN : ∀ i, MeasurableSet (N ⁻¹' {i}))
    (hs : Strong (A := A) (P := P) (k := k) ρ π g L a)
    (ht : Strong (A := B) (P := Q) (k := k) ρ π g N b)
    (hp : Digits ρ β μ π g (fun n => P n \ A n) k)
    (hq : Digits ρ β μ π g (fun n => Q n \ B n) k)
    (hu : Digits ρ β μ π g (fun n => R n \ (A n ∪ B n)) k)
    {u : ℝ} (hr : 0 < u) :
    Signal ρ μ π g j V (fun p σ =>
      let n := j p
      (Reset.siteScale (XY.freeState (β n)) (ha n) (hb n) (hd n) (hR n) (k n) (a n) (b n) u
        (observe (block (k n) (R n)) σ)).re) := by
  let x (p : ι) (σ : Config) := a (j p) (head (A (j p)) (P (j p)) (k (j p)) σ)
  let y (p : ι) (σ : Config) := b (j p) (head (B (j p)) (Q (j p)) (k (j p)) σ)
  let f (i : I) (l : J) (p : ι) (σ : Config) :=
    let n := j p
    Real.sqrt (jointCoin (XY.freeState (β n)) (ha n) (hb n) (hd n) (R n) (k n) (a n) (b n) i l σ) /
      Real.sqrt (coin (XY.freeState (β n)) (a n) i σ + u) / Real.sqrt (coin (XY.freeState (β n)) (b n) l σ + u)
  have hf (i : I) (l : J) : Signal ρ μ π g j V (f i l) := by
    have h := joint_signal r hj ha hb hd hR hL hN hs ht hu i l
    have h₁ := Product.Signal.sqrt h r.mesh r.field (fun p σ => jointCoin_nonneg (XY.freeState (β (j p))) (ha (j p)) (hb (j p))
      (hd (j p)) (R (j p)) (k (j p)) (a (j p)) (b (j p)) i l σ)
    have h₂ := Product.Signal.div_sqrt h₁ (Strong.mass r hj hL hs hp i) r.mesh r.field
      (fun p σ => (coin_unit (XY.freeState (β (j p))) (a (j p)) i σ).1) hr
    exact Product.Signal.div_sqrt h₂ (Strong.mass r hj hN ht hq l) r.mesh r.field
      (fun p σ => (coin_unit (XY.freeState (β (j p))) (b (j p)) l σ).1) hr
  have hsel (i : I) := Product.Signal.select (a := y) (b := f i) r.mesh r.field
    (Strong.signal r hj hN ht) (hf i)
  have he := Product.Signal.select (a := x) (b := fun i p σ => f i (y p σ) p σ)
    r.mesh r.field (Strong.signal r hj hL hs) hsel
  convert he using 1
  funext p σ
  exact scale_observe (XY.freeState (β (j p))) (ha (j p)) (hb (j p)) (hd (j p)) (hR (j p)) (k (j p))
    (a (j p)) (b (j p)) u σ

theorem paired_price {β : ℕ → Band} {A B P Q R : Sites} {k : ℕ → ℕ}
    (ha : ∀ i, A i ⊆ P i) (hb : ∀ i, B i ⊆ Q i) (hd : ∀ i, Disjoint (P i) (Q i))
    (hR : ∀ i, P i ∪ Q i ⊆ R i)
    {I J : Type} [DecidableEq I] [DecidableEq J]
    {a : ∀ i, Entry.Head (A i) (P i) (k i) → I} {b : ∀ i, Entry.Head (B i) (Q i) (k i) → J}
    {η θ : ℝ} (h₁ : Price (k := k) β a η) (h₂ : Price (k := k) β b θ) :
    ∀ᶠ i in atTop, let p := Reset.siteTable (XY.freeState (β i)) (ha i) (hb i) (hd i) (R i) (k i)
      Label.leftError (a i) p ≤ η ∧ Label.rightError (b i) p ≤ θ := by
  filter_upwards [h₁.exterior,h₂.exterior] with i hleft hright
  constructor
  · rw [leftError_site (XY.freeState (β i)) (ha i) (hb i) (hd i) (hR i) (k i)]
    exact hleft _ disjoint_sdiff_self_left
  · unfold Reset.siteTable
    rw [Label.Plane.right_swap]
    exact (leftError_site (XY.freeState (β i)) (hb i) (ha i) (hd i).symm (by simpa only [Finset.union_comm] using hR i) (k i) (b i)).trans_le
      (hright _ disjoint_sdiff_self_left)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows
end
