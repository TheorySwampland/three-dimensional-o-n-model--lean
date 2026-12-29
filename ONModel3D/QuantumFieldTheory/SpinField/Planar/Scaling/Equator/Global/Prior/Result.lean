module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Master

/-! # Rectangles after an arbitrary record of angles in the free cube -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior

/-- The information between a rectangle and its exterior at distance d is
bounded by a constant times one plus the ratio of the side to d. The
constant does not depend on the frame, the rectangle, the measured sites
or the cube. -/
theorem rectangle : Rectangle := rectangle_of amplitude_bound Sheet.bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior
end
