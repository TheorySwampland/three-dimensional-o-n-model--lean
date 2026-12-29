module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Driver
import UniqueCFT.Selection.Loop.Envelope

/-! Joint differentiation of the angular and time averages in the physical plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open Filter MeasureTheory Real Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open scoped Topology
open StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x α : ℝ}

theorem potential_rates (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (hp : 0 < p)
    (hx : exp x < 1/16) (t : ℝ) :
    Rates (potential (entropy ν) α p) t x
      (smooth α (driver (entropy ν) p x) t)
      (smooth α (fun u => angleRate (entropy ν) p (u,x)) t) := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (continuous_exp.continuousAt
    (gt_mem_nhds hx))
  obtain ⟨C,_,hc⟩ := profile_bounds hν hp
  refine rates (F := profile (entropy ν) p) (A := angleRate (entropy ν) p)
    (G := driver (entropy ν) p x) (g := fun u => (2*p)*(C+C*|u|))
    ha hr (fun z _ => profile_measurable (Plane.strip hν) hp z)
    (angle_measurable (Plane.strip hν) hp x) (profile_weighted hν ha hp hx.le)
    ((weighted_linear ha C C).scale _) (by fun_prop) ?_ ?_
    (driver_measurable hν hp x) (driver_weighted hν ha hp hx.le)
    (driver_increment hν hp hx.le) t
  · exact fun u _ hz => profile_derivative hν hp (hu hz) u
  · exact fun u z hz => (hc u z (le_of_lt (hu hz))).2

theorem potential_direction (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (hp : 0 < p)
    (hx : exp x < 1/16) {c e t : ℝ}
    (hl : -e ≤ smooth α (driver (entropy ν) p x) t -
      c * smooth α (fun u => angleRate (entropy ν) p (u,x)) t) :
    Window.Direction (potential (entropy ν) α p) c e t x :=
  (potential_rates hν ha hp hx t).direction
    (smooth_nonneg ha (profile_order hν hp hx.le) t) hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
