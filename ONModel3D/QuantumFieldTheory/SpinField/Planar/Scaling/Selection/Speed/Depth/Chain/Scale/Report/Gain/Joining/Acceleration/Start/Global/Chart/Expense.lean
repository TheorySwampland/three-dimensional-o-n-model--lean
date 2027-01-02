module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The inverse-cube integral has the linear support and spherical size charge required by each physical row, including the empty background. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Mixed (Graph)
open Spherical.Atlas (Cell Space area)
open Spherical.Pressure.Convolution (inventory entry)
open MeasureTheory Metric
open scoped Classical ENNReal Topology

variable {g v : Graph} {d r : ℝ} {y z : Space}
set_option maxHeartbeats 900000

open Shield.Frontier.Letter.Activation.Record.Arc
variable {κ : Type} {n : ℕ} {A : Finset (Cell n)} {E : Set Space}

def densityCost (F : Frame κ) (r : ℝ) := areaCost r + 3 / gapRate F.ratio.val

theorem densityCost_pos (F : Frame κ) (hr : 0 < r) : 0 < densityCost F r :=
  add_pos (areaCost_pos hr) (div_pos zero_lt_three (gapRate_pos _))

theorem density_cost (F : Frame κ) (hd : 0 < d) (hr : 0 < r)
    (he : ∀ y ∈ E, ‖y‖ = 1 → ∃ i ∈ A, dist y (Cell.center i) < r*d) (g : Graph) :
    (∫ y in E, density d g y ∂area) ≤ (A.card + Surface.size F d g) * densityCost F r := by
  have hp := gapRate_pos F.ratio.val
  have hg : gapRate F.ratio.val * g.gap d ≤ A.card + Surface.size F d g := by
    rw [Surface.size,Registration.Model.extent]
    exact le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_left (by positivity))
  refine (density_bound hd g E).trans ?_
  rw [densityCost,mul_add]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (area_bound hd hr he)
      (show 0 ≤ (d^3)⁻¹ by positivity)).trans ?_
    rw [← mul_assoc (A.card:ℝ),mul_left_comm,inv_mul_cancel₀ (pow_pos hd _).ne',mul_one]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Surface.size_nonneg ..))
      (areaCost_pos hr).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ 3/gapRate F.ratio.val))
  exact le_of_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
