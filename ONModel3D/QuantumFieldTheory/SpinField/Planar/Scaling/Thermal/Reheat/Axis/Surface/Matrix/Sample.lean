module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Patch

/-! The digit Hilbert spaces stay fixed as the temperature varies.
Only the law of the finite sample enters the vacuum vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time.Light

def sample (β : ℝ) (n : ℕ) : ProbabilityMeasure (SpinConfiguration 2) :=
  XY.freeLaw β (box n)

def state (b : ℕ → Length.Band) : Ultra.sections Wave.Layer :=
  ⟨fun p => Wave.full (Equator.Plane.data (sample (b p.1) p.2.1))
    (Equator.Loop.Time.Light.Patch.total p),1,fun _ => (Wave.norm_full _ _).le⟩

theorem norm_state (b : ℕ → Length.Band) (V : Ultrafilter Index) :
    ‖Ultra.vector V (state b)‖ = 1 :=
  tendsto_nhds_unique (Ultra.norm_vector V (state b))
    (tendsto_const_nhds.congr fun _ => (Wave.norm_full _ _).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end
