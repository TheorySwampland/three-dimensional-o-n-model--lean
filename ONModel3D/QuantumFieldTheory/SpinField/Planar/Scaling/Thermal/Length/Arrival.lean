module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Twist

/-! The thermal growth estimates from ordinary hits, finite graph
two-point estimates, the two-charge comparison and the return
obstruction. The upper exponent can use the critical twist alone. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

variable {D M : ℝ}

theorem growth_of_twist (hw : Wire.Input) (h : Meeting 1) (hM : 0 ≤ M)
    (hcomp : Comparison 1 M) (hp : NoPlateau) (ht : Current.BoundedTwist) :
    ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), Reheat.Growth η c C :=
  growth hw h hM hcomp hp (fun _ _ _ _ _ hP => hP.rotationalVariance)
    (fun _ _ _ _ _ hP => hP.not_newton_of_bounded_twist ht)

theorem Arrival.Input.growth (h : Arrival.Input 1) (hw : Wire.Input) (hM : 0 ≤ M)
    (hcomp : Comparison 1 M) (hp : NoPlateau) (ht : Current.BoundedTwist) :
    ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), Reheat.Growth η c C := by
  obtain ⟨c,hc,hd⟩ := hw.density 1
  obtain ⟨hm⟩ := h.meeting hd hc
  exact growth_of_twist hw hm hM hcomp hp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
