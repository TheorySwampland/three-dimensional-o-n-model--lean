module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Control

/-! # From the single-corner window to the physical arm estimates

The flat band and all finite-box information bounds are used here with
their measured constants. Only the span of the stated angular moment
remains as a scale input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step Arm.Slot.Step.Jump
open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Variation.Wedge (budget Span)
open Arm.Buffer (Tips Slit)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C : ℝ} {m : ℕ}

theorem flat (hν : IsFreeBoundaryState betaChi ν) : FlatPrice (entropy ν) := by
  obtain ⟨B,hB,h⟩ := Flat.Envelope.thin hν
  exact ⟨B,hB,1,one_pos,fun r hr => h r (zero_lt_one.trans_le hr)⟩

variable (hν : IsFreeBoundaryState betaChi ν) (hc : 0 ≤ C)
    (h : Span (entropy ν) (future (budget (entropy ν))) m C)

include hν hc h

theorem recurrence : Recurrence (entropy ν) := by
  obtain ⟨_,_,hk,_,hw⟩ := Prior.rectangle
  have hs := Plane.strip hν
  have he := Probe.Straight.Side.exterior hν
  obtain ⟨_,hK,hh⟩ := Radial.half_bound (Plane.box hν) hs he hk hw
  have hf := finite_budget hν
  exact h.window hs (Plane.reflection hν) he hK hh hc (fun _ hr => hf.le hr)
    (hf.mono (budget_order hν).1) (Flat.Envelope.plane hν)

theorem physical :
    (∃ B ≥ (0:ℝ), ∀ r > (0:ℝ), excess (entropy ν) r (8*r) ≤ B) ∧
      ∃ K ≥ (0:ℝ), ∀ r > (0:ℝ),
        r^2 * TwoSided.pressure (entropy ν) (Step.halfDisk r) 0 ≤ K := by
  obtain ⟨_,_,hk,_,hw⟩ := Prior.rectangle
  have hs := Plane.strip hν
  have he := Probe.Straight.Side.exterior hν
  obtain ⟨_,hK,hh⟩ := Radial.half_bound (Plane.box hν) hs he hk hw
  exact h.control hs (Plane.reflection hν) he hK hh hc (Flat.Envelope.plane hν)

theorem contact :
    Tips (entropy ν) ∧ Slit (entropy ν) ∧ Arm.Sublinear (entropy ν) ∧ Arm.Fine (entropy ν) :=
  control hν (flat hν) (recurrence hν hc h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap
end
