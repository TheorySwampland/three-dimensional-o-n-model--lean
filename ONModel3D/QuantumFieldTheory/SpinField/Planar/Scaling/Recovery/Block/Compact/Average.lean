module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Definition
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Compact spaces of wall samples -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact

open MeasureTheory Filter

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] {μ : Measure X} {ν : Measure Y} {c : ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
theorem continuous_mean [T2Space X] [FirstCountableTopology X] [IsFiniteMeasure ν] {f : X × Y → ℝ}
    (hf : Continuous f) : Continuous (fun x => ∫ y, f (x,y) ∂ν) := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := ν)
      (f := fun x y => f (x,y)) hf isCompact_univ

theorem compact_integrable [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ := hf.integrable_of_hasCompactSupport (.of_compactSpace _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact
end
