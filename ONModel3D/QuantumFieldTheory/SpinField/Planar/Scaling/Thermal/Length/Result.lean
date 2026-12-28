module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Definition

/-! Both powers in the correlation-length window using the true
fourth-moment deficit of the heated boxes. Rotation and Newton
exclusion are applied to the very same moving field limits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

variable {D M : ℝ}

theorem WindowGap.upper (hg : WindowGap D) :
    ∃ δ B : ℝ, 0 < δ ∧ Upper D (2-δ) B :=
  upper_of_not_newton fun _ h => h.not_newton hg

theorem growth_of_gap (hw : Wire.Input) (h : Meeting 1) (hM : 0 ≤ M)
    (hcomp : Comparison 1 M) (hp : NoPlateau) (hg : WindowGap 1) :
    ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), Reheat.Growth η c C :=
  growth hw h hM hcomp hp (fun _ _ _ _ _ hP => hP.rotationalVariance)
    (fun _ _ _ _ _ hP => hP.not_newton hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
