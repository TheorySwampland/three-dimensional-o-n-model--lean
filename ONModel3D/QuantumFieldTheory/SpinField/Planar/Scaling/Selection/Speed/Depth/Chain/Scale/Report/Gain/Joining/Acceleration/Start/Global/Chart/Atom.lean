module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Integral

/-! Form a physical chart row from a measurable family of unpriced outputs and a scalar density. The upper-width price is attached exactly once, before the output is used by any test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart

open Network Network.Flow
open Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical Spherical.Projection
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology

variable {κ I Z : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {η θ a b : Wide} {B : ℝ}
local notation "Y" => Cell n
local notation "V" => Surface.Chart M n
local notation "W" => Surface.State I Z M n
local notation "D" => 1/(n:ℝ)
local notation "U" => Surface.State (Cell n) Unit M n
set_option maxHeartbeats 1600000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} {v : Ω → Surface.Chart M n}

def priceAt (M : Model F) (n : ℕ) (a : Wide) (g : Surface.Chart M n) :=
  Surface.price M (1/(n:ℝ)) a g.val

theorem priceAt_pos (a : Wide) (g : V) : 0 < priceAt M n a g := Surface.price_pos ..

theorem priceAt_measurable (M : Model F) (n : ℕ) (a : Wide) :
    Measurable (priceAt M n a) :=
  (Surface.price_measurable M _ _).comp measurable_subtypeVal

def produce (θ : Wide) (hv : Measurable v)
    (hw : Integrable (fun z => f z * priceAt M n θ (v z)) μ) : N V :=
  N.weighted hw v hv

theorem produce_eval (θ : Wide) (hv : Measurable v)
    (hw : Integrable (fun z => f z * priceAt M n θ (v z)) μ) (T : Table.Map V) :
    N.eval _ (produce θ hv hw) T =
      ∫ z, f z * priceAt M n θ (v z) * T (v z) ∂μ :=
  N.eval_weighted ..

theorem produce_support (θ : Wide) (hv : Measurable v)
    (hw : Integrable (fun z => f z * priceAt M n θ (v z)) μ)
    (P : V → Prop) (hs : ∀ z, f z ≠ 0 → P (v z))
    (T : Table.Map V) (ht : ∀ g, P g → T g = 0) :
    N.eval _ (produce θ hv hw) T = 0 := by
  rw [produce_eval]
  refine integral_eq_zero_of_ae ?_
  refine .of_forall fun z => ?_
  change f z * priceAt M n θ (v z) * T (v z) = 0
  by_cases hz : f z = 0
  · rw [hz,zero_mul,zero_mul]
  rw [ht _ (hs _ hz),mul_zero]

theorem produce_test {Γ : Type} [MeasurableSpace Γ] [SFinite μ]
    {r : Γ → Ω → ℝ} {u : Γ → Ω → Surface.Chart M n} (θ : Wide)
    (hr : Measurable (fun p : Γ × Ω => r p.1 p.2))
    (hu : Measurable (fun p : Γ × Ω => u p.1 p.2))
    (hw : ∀ g, Integrable (fun z => r g z * priceAt M n θ (u g z)) μ)
    (T : Table.Map V) :
    Measurable (fun g => N.eval _
      (produce θ (v := u g) (hu.comp (measurable_const.prodMk measurable_id)) (hw g)) T) := by
  simp only [produce_eval]
  exact ((hr.mul ((priceAt_measurable M n θ).comp hu)).mul
    ((Table.measurable T).comp hu)).stronglyMeasurable.integral_prod_right'.measurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
