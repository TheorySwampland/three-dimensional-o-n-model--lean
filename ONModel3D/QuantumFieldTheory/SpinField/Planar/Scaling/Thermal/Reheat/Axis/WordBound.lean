module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wick

/-! Each row of a thermal realization has the same-color Wick bound
in its own positive field unit. The joint field limit preserves it. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Filter NonGaussian.Pairing

variable {S : LatticeFamily} {Q : FieldLaw 2}

theorem wordBound (hS : IsRawField S) (hQ : Q ∈ family S) : WordBound Q := by
  obtain ⟨b, a, z, h⟩ := hQ
  exact WordBound.of_tendsto h.field (Eventually.of_forall fun i =>
    Infrared.wordBound (Length.in_band (b i).property).1.le (Length.input (b i)) hS
      (fun _ => z i) (a i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
