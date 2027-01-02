module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Spatial
import Mathlib.Tactic.Positivity

/-! The clipped inverse cube on an arbitrary selected region is paid by its area and the gap of the original graph. In particular no lower bound on the number of occupied cells is used. -/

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

variable {E : Set Space}

def density (d : ℝ) (g : Graph) (y : Space) := ((reach d g y)^3)⁻¹

theorem density_nonneg (hd : 0 < d) (g : Graph) (y : Space) :
    0 ≤ density d g y := (inv_pos.mpr (pow_pos (reach_pos hd g y) _)).le

theorem measurable_density (d : ℝ) :
    Measurable fun x : Graph × Space => density d x.1 x.2 :=
  ((measurable_reach d).pow_const 3).inv

open Seed.Cap.Occupied.History (Cloud)

theorem measurable_adaptive (a : Cloud) (d : ℝ) :
    Measurable fun z : Graph × Space => adaptive a d z.1 z.2 := by
  simp only [adaptive,clipped_add]
  exact (measurable_reach d).min ((clipped_measurable a d).comp measurable_snd)

theorem density_integrable (hd : 0 < d) (g : Graph) (E : Set Space) :
    IntegrableOn (density d g) E area :=
  inverseCube_integrable hd (Cloud.actual g) E

theorem density_bound (hd : 0 < d) (g : Graph) (E : Set Space) :
    (∫ y in E, density d g y ∂area) ≤ (d^3)⁻¹ * area.real E + 3*g.gap d :=
  inverseCube_bound hd (Cloud.actual g) E

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
