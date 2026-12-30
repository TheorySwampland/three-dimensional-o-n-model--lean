module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Driver
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Rate
import UniqueCFT.Selection.Loop.Envelope

/-! Directional motion of the smoothed potential at a fixed temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift

open Equator Equator.Loop Equator.Loop.Time
open Filter MeasureTheory Real Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open scoped Topology
open StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {p x α : ℝ}

theorem potential_rates (hI : Input) (τ : Length.Band) (ha : 0 < α) (hp : 0 < p)
    (hx : exp x < 1/16) (t : ℝ) :
    Rates (potential (Surface.entropy τ) α p) t x
      (smooth α (driver (Surface.entropy τ) p x) t)
      (smooth α (fun u => angleRate (Surface.entropy τ) p (u,x)) t) := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (continuous_exp.continuousAt
    (gt_mem_nhds hx))
  obtain ⟨C,_,hc⟩ := profile_bounds hI τ hp
  refine rates (F := Equator.Loop.Time.profile (Surface.entropy τ) p) (A := angleRate (Surface.entropy τ) p)
    (G := driver (Surface.entropy τ) p x) (g := fun u => (2*p)*(C+C*|u|))
    ha hr (fun z _ => profile_measurable (Surface.strip τ) hp z)
    (angle_measurable (Surface.strip τ) hp x) (profile_weighted hI τ ha hp hx.le)
    ((weighted_linear ha C C).scale _) (by fun_prop) ?_ ?_
    (driver_measurable hI τ hp x) (driver_weighted hI τ ha hp hx.le)
    (driver_increment hI τ hp hx.le) t
  · exact fun u _ hz => profile_derivative hI τ hp (hu hz) u
  · exact fun u z hz => (hc u z (le_of_lt (hu hz))).2

theorem potential_direction (hI : Input) (τ : Length.Band) (ha : 0 < α) (hp : 0 < p)
    (hx : exp x < 1/16) {c e t : ℝ}
    (hl : -e ≤ smooth α (driver (Surface.entropy τ) p x) t -
      c * smooth α (fun u => angleRate (Surface.entropy τ) p (u,x)) t) :
    Window.Direction (potential (Surface.entropy τ) α p) c e t x :=
  (potential_rates hI τ ha hp hx t).direction
    (smooth_nonneg ha (profile_order hI τ hp hx.le) t) hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift
end
