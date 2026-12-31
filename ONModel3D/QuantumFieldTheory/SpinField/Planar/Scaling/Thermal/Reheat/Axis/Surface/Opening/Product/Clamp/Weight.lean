module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows.Signal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Magnetic.Weight

/-! Both probabilities in the regularized inner coefficient are
forecasts of a common label. Their ratio has a magnetic reading
at every fixed positive regularization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Coefficient

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Contact.Outer.Multiply.Clamp Equator.Contact.Outer.Multiply.Clamp.Inner
open Equator.Contact.Outer.Multiply.Clamp.Inner.Magnetic
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Set
open Entry (Head rim)
open Multiply.Rows (Strong)
open Product.Rows (Digits)
open scoped Topology MeasureTheory Matrix.Norms.L2Operator

variable {I : Type} [DecidableEq I]

variable {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {μ : FieldLaw 2} {β : ℕ → Band} {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {F : ℕ → Config → Field 2} (r : Realization ρ β μ π g F)
    {j : ι → ℕ} {V : Ultrafilter ι} (hj : Tendsto j V atTop)
    {A C B D : Multiply.Rows.Sites} {k : ℕ → ℕ} {L : Field 2 → I}
    {b : ∀ n, Head (A n) (C n) (k n) → I}
    (hAC : ∀ n, A n ⊆ C n) (hCB : ∀ n, C n ⊆ B n) (hBD : ∀ n, B n ⊆ D n)

include r hj hAC hCB hBD in
set_option maxHeartbeats 600000 in
theorem scale_signal (hL : ∀ i, MeasurableSet (L ⁻¹' {i}))
    (hs : Strong (A := A) (P := C) (k := k) ρ π g L b)
    (hC : Digits ρ β μ π g (fun n => C n \ A n) k)
    (hD : Digits ρ β μ π g (fun n => D n \ A n) k)
    {u : ℝ} (hu : 0 < u) (i : I) :
    Multiply.Signal ρ μ π g j V (fun p σ =>
      let n := j p
      labelScale (Sites.table (XY.freeState (β n)) (A n) (C n) (B n) (D n) (k n)) (b n) u
        (rim (A n) (C n) (k n) σ) (Sites.outside (C n) (B n) (D n) (k n) σ) i) := by
  let q (n : ℕ) := Sites.table (XY.freeState (β n)) (A n) (C n) (B n) (D n) (k n)
  let χ (p : ι) (σ : Config) :=
    let n := j p
    labelGiven (q n) (b n) (rim (A n) (C n) (k n) σ)
      (Sites.outside (C n) (B n) (D n) (k n) σ) i
  have hb (p : ι) (σ : Config) : 0 ≤ χ p σ ∧ χ p σ ≤ 1 :=
    given_unit (p := q (j p)) (Sites.table_nonneg (XY.freeState (β (j p))) _) (b (j p)) _ _ i
  have hχ : Multiply.Signal ρ μ π g j V χ := by
    refine hD.forecast r hj (Product.Rows.Strong.signal r hj hL hs i) ?_ hb (fun p =>
      Sites.labelGiven_forecast (XY.freeState (β (j p))) (k (j p)) (hAC (j p)) (hCB (j p)) (hBD (j p)) (b (j p)) i)
    intro p
    let n := j p
    exact measurable_rings (A := A n) (C := C n) (B := B n) (D := D n) (k := k n)
      (fun u s => labelGiven (q n) (b n) u s i)
  have hs' := Product.Signal.sqrt hχ r.mesh r.field (fun p σ => (hb p σ).1)
  have h := Product.Signal.div_sqrt hs' (Product.Rows.Strong.mass r hj hL hs hC i) r.mesh r.field
    (fun p σ => (Multiply.Rows.coin_unit (XY.freeState (β (j p))) (b (j p)) i σ).1) hu
  convert h using 1
  funext p σ
  exact scale_read (XY.freeState (β (j p))) (B := B (j p)) (D := D (j p)) (k (j p)) (b (j p)) u i σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Coefficient
end
