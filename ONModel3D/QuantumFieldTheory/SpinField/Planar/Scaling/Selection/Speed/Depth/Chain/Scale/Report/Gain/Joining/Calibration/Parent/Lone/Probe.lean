module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Trace.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Arc

/-! Read both copies of the singleton at the actual moving table.
The high-band replacement uses exactly the measured socket identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone

open Network Network.Flow Acceleration
open Network.Eliminate (low)
open Slot (Room Mass pairing)
open Letter.Period.Magnetic.Initial (Tested)
open Symmetry.Cube (probe)

variable {κ : Type} {F : Frame κ} {η : Wide} {u γ r : ℝ}

theorem filled (h : Room F u η γ) (o : F.Tables) (v : Table.Map F.Tone)
    (O : Family) : probe h (F.put o η.width v) O = pairing h.fit.one h.upper η O o v := by
  apply ContinuousLinearMap.ext
  intro y
  have ha : Tested (probe h (F.put o η.width v) O) := ⟨_,fun _ => rfl⟩
  have hb : Tested (pairing h.fit.one h.upper η O o v) := ⟨_,fun _ => rfl⟩
  refine congrFun (ha.ext_point η hb fun w => ?_) y
  rw [probe,Slot.pairing_point,Slot.pairing_point,F.put_slice]

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X : High.Supply κ Q Δ p d u η)
    {gap : High.Supply.Gap σ Q Δ d} {j : ℕ}
    {v : Table.Map X.F.Tone} {s : High.Interpret.Stamp X.h X.m.a X.o v}

theorem aligned (hs : X.Observed gap j v s) (k : ℕ) (x : Bundle.Activity X.F u r) (y : Site) :
    Aligned X.h (X.F.put X.o η.width v) k
      (Bundle.duplicate X.F u r (X.arc k v) x) y := by
  rw [Bundle.duplicate_apply]
  intro O ho
  rw [filled]
  exact hs.renewal O ho k (x.1 y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone
end
