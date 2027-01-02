module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Localized
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Grade

/-! Isolate the first displacement from a bare spherical source. No bound on the linear input is needed for this term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology
variable {κ I Z : Type} {F : Frame κ} {M : Model F} {m n k h₀ : ℕ}
    {η θ : Wide} {B : ℝ}
local notation "W" => Surface.State I Z M m

variable {a b c : Wide} {l j r : ℕ} {K : Kernel I Z M m} {T : Reading I Z M m}

namespace Bound
open Precision.Shuffle (advance splitAt coefficient sign)
variable (h : Bound η θ h₀ B K)
    (x : ℕ → N (Surface.State I Z M m)) (t : ℝ)
    {A s : ℝ}

theorem order_zero : h.reverse x t 0 = lower η θ (x 0) := by
  rw [← h.reverse_zero x 0]
  simp [reverse,Precision.Shuffle.coefficient,Precision.Shuffle.final,splitAt]

theorem order_one :
    h.reverse x t 1 - h.reverse x 0 1 =
      t^(1-0:ℕ) • sign 1 • h.terminal 1 1 (h.history x 1 0 1 (1-0-1)) := by
  simp [reverse,Precision.Shuffle.coefficient,Precision.Shuffle.final,Precision.Shuffle.evaluate,
    splitAt,sum_range_succ,history]

theorem order_one_bound (hs : 0 ≤ s) (ht : |t| * (4*h.reverseCost) ≤ s)
    (hx : ‖x 0‖ ≤ A) (h₁ : h₀ ≤ 1) :
    ‖h.reverse x t 1 - h.reverse x 0 1‖ ≤ A * (s * exp 1) := by
  rw [h.order_one]
  simpa only [pow_one] using h.individual_small x t hs ht
    (l := 0) (k := 1) (by rw [pow_zero,mul_one]; exact hx : ‖x 0‖ ≤ A*s^0)
    h₁ zero_le_one le_rfl

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
