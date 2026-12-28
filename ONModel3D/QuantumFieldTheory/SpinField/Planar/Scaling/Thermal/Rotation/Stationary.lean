module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Stationary.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Spectrum

/-! Stationarity and continuity of the varying-temperature two-point function. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical OrderedPhase OrderedPhase.Rotation

variable {D : ℝ} {P : FieldLaw 2}

theorem InWindow.stationary (h : InWindow D P) : Stationary (fieldPair P first) :=
  stationary_of_moment_shift (fun x f => h.moment_shift x f) first

theorem InWindow.continuous_smear_all (h : InWindow D P) (f : RealTest) :
    Continuous (smear (fieldPair P first) f) :=
  continuous_smear_of_moment (h.moment_continuous 2) first f

theorem InWindow.continuous_smear (h : InWindow D P) (f : RealTest)
    (_hf : HasCompactSupport ⇑f) : Continuous (smear (fieldPair P first) f) :=
  h.continuous_smear_all f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
