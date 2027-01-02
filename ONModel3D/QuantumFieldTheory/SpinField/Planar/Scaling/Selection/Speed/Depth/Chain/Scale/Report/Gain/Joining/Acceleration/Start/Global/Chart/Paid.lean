module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Atom

/-! Test the weighted image at lower width directly against a positive majorant. This bound charges the graph at the lower width without the section loss of the physical test. -/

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

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f u : Ω → ℝ} {v : Ω → Surface.Chart M n}

theorem produce_norm (θ : Wide) (hv : Measurable v)
    (hw : Integrable (fun z => f z * priceAt M n θ (v z)) μ)
    (r : V → ℝ) (hr : Measurable r) (hr₁ : ∀ g, |r g| ≤ 1)
    (hu : Integrable u μ)
    (hb : ∀ z, |f z * (priceAt M n θ (v z) * r (v z))| ≤ u z) :
    ‖N.push id r measurable_id hr zero_le_one hr₁ (produce θ hv hw)‖ ≤ ∫ z, u z ∂μ := by
  let P := N.push id r measurable_id hr zero_le_one hr₁ (produce θ hv hw)
  change ‖N.eval _ P‖ ≤ _
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun z =>
    (abs_nonneg _).trans (hb z)) fun T => ?_
  rw [← integral_mul_const]
  dsimp only [P]
  rw [N.eval_push,produce_eval]
  refine norm_integral_le_of_norm_le (hu.mul_const ‖T‖) (.of_forall fun z => ?_)
  rw [N.pull_apply,id_eq,← mul_assoc,mul_assoc (f z),norm_mul,Real.norm_eq_abs]
  exact mul_le_mul (hb z) (Table.norm_eval_le T _) (norm_nonneg _)
    ((abs_nonneg _).trans (hb z))

theorem produce_down (hv : Measurable v)
    (hw : Integrable (fun z => f z * priceAt M n θ (v z)) μ)
    (ha : a.val ≤ θ.val) (hu : Integrable u μ)
    (hb : ∀ z, |f z * priceAt M n a (v z)| ≤ u z) :
    ‖down a θ (produce θ hv hw)‖ ≤ ∫ z, u z ∂μ := by
  unfold down
  refine produce_norm _ _ _ _ _ _ hu fun z => ?_
  have he : priceAt M n θ (v z) * Surface.relax a θ (plain,v z) = priceAt M n a (v z) :=
    lower_price ha (plain,v z)
  rw [he]
  exact hb z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
