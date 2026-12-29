module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Invariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Shoulder
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box.Strip
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The same free-plane entropy supplies the reflection, exterior
decay, half-disk bound and the strip estimate at every positive width.
For the last estimate the logarithmic argument is half the width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Envelope

open MeasureTheory Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem inputs (hν : IsFreeBoundaryState betaChi ν) :
    ExteriorDecay (entropy ν) ∧ Inner.FlipInvariant (entropy ν) ∧
    (∃ K ≥ (0:ℝ), Step.HalfBound (entropy ν) K) ∧
    ∃ G ≥ (0:ℝ), ∀ r > (0:ℝ), r * stripGap (entropy ν) r ≤ G := by
  obtain ⟨_,_,hc,hd,hw⟩ := Prior.rectangle
  have hs := Plane.strip hν
  have hb := Plane.box hν
  have he := Loop.Probe.Straight.Side.exterior hν
  refine ⟨he,Plane.reflection hν,Loop.Radial.half_bound hb hs he hc hw,?_⟩
  obtain ⟨D,hD,hu⟩ := Loop.Probe.Straight.strip_bound hs
    (Tube.bound hs (hb.buffered hc hd hw) (hb.separated hd hw))
  refine ⟨2*D,by positivity,fun r hr => ?_⟩
  have h := hu (log (r/2))
  rw [Tube.reading,exp_log (half_pos hr),mul_div_cancel₀ _ two_ne_zero] at h
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Envelope
end
