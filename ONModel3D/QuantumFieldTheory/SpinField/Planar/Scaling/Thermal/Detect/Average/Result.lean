module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Place.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Row.Stability
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Design

/-! Uniform shell averages and a single mesh design for the heated family. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

namespace Detect.Mesh.Root.Block

open Detect.Window.Ramp

/-- Choose the shell parameters and the replacement thresholds before the thermal row. -/
theorem shellAverage (ht : Current.BoundedTwist) : ShellAverage := by
  obtain ⟨o⟩ := Shell.Origin.choose ht
  have h := Budget.Plan.regular_of_current ht o.growth.pos o.growth.constant o.calibration o.mesh
  have hp := o.depth.trans (o.a.order.trans o.a.relative)
  refine o.average ht (Budget.Plan.Reserve.finite_of_regular o.growth o.a o.calibration o.finiteCover
    o.positive.le o.mesh o.margin_le o.narrow hp o.l (h _)) ?_
  intro U hU
  exact Budget.Plan.Reserve.shell_of_regular o.growth o.a o.calibration o.mesh o.margin_le o.narrow
    (zero_le_one.trans hU) (h _)

end Detect.Mesh.Root.Block

namespace Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical

/-- One design and one bound work for the whole family of laws. -/
theorem settled (ht : Current.BoundedTwist) (S : LatticeFamily) (K : Set (FieldLaw 2)) :
    ∃ (d : Design) (H : ℝ), 0 ≤ H ∧ d.Settled S K H 0 1 :=
  settled_of_shellAverage ht S K (Detect.Mesh.Root.Block.shellAverage ht)

end Reheat.Axis.Scalar.Root.Gaussian.Design

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
