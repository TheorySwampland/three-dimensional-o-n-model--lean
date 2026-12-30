module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Prefix.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Prefix.Control
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Lower.Secant
import UniqueCFT.Selection.Loop.Envelope

/-! The weighted straight slope controls every fixed positive arm of the thermal row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Prefix

open Equator Equator.Loop Equator.Loop.Time
open Filter MeasureTheory Real Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics
open Equator.Window.Pulse

variable {α v : ℝ}

theorem straight (hI : Input) (τ : Length.Band) (ha : 0 < α) (t : ℝ) :
    Weighted α (straightLog (Surface.entropy τ)) t := by
  obtain ⟨_,_,_,h⟩ := log_estimate hI τ
  exact (straight_prefix h).weighted ha t

theorem secant (hI : Input) (τ : Length.Band) (ha : 0 < α) (hv : 0 < v) (t : ℝ) :
    Weighted α (Equator.Loop.Probe.Straight.arm (Surface.entropy τ) v) t := by
  have hs := Surface.strip τ
  refine weighted_between ha (Equator.Loop.Probe.Straight.Edge.measurable_arm hs hv)
    (weighted_const ha 0 t) (straight hI τ ha t) ?_ ?_
  · intro u
    rw [neg_zero]
    exact (Equator.Loop.Probe.Straight.Edge.arm_bounds hs hv u).1
  exact fun u => (Equator.Loop.Probe.Straight.Edge.arm_bounds hs hv u).2

theorem arm (hI : Input) (τ : Length.Band) (ha : 0 < α) (t : ℝ) :
    Weighted α (Tube.arm (Surface.entropy τ) 1) t := by
  have h := secant hI τ ha zero_lt_one t
  unfold Equator.Loop.Probe.Straight.arm at h
  simpa only [div_one] using h

variable {C : ℝ}

theorem smooth_bound_of (hI : Input) (τ : Length.Band) (ha : 0 < α)
    (hc : ∀ t, Tube.arm (Surface.entropy τ) 1 t ≤ C) (t : ℝ) :
    smooth α (Tube.arm (Surface.entropy τ) 1) t ≤ C := by
  have h := integral_mono (arm hI τ ha t) ((kernel_integrable ha).mul_const C)
    (fun v => mul_le_mul_of_nonneg_left (hc (t+v)) (timeKernel_nonneg ha v))
  rw [integral_mul_const,kernel_mass ha,one_mul] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Prefix
end
