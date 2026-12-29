module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Lower.Charge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Lower.Secant
public import UniqueCFT.Selection.Loop.Straight
import UniqueCFT.Selection.Loop.Envelope

/-! Exponential smoothing of the actual straight-arm readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open Filter MeasureTheory Real Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Window.Pulse

namespace Prefix

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α v : ℝ}

theorem straight (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (t : ℝ) :
    Weighted α (straightLog (entropy ν)) t := by
  obtain ⟨_,_,_,h⟩ := log_estimate hν
  exact (straight_prefix h).weighted ha t

theorem secant (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (hv : 0 < v) (t : ℝ) :
    Weighted α (Probe.Straight.arm (entropy ν) v) t := by
  have hs := Plane.strip hν
  refine weighted_between ha (Probe.Straight.Edge.measurable_arm hs hv)
    (weighted_const ha 0 t) (straight hν ha t) ?_ ?_
  · intro u
    rw [neg_zero]
    exact (Probe.Straight.Edge.arm_bounds hs hv u).1
  exact fun u => (Probe.Straight.Edge.arm_bounds hs hv u).2

theorem arm (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (t : ℝ) :
    Weighted α (Tube.arm (entropy ν) 1) t := by
  have h := secant hν ha zero_lt_one t
  unfold Probe.Straight.arm at h
  simpa only [div_one] using h

end Prefix

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
