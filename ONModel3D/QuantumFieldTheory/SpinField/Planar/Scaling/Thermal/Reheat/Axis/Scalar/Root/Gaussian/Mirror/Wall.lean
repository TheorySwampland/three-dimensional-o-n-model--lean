module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Assembly
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The wall transfer needed by the tensor rule holds in every row of the
band, starting at radius one and with no use of the mass window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror

open Critical MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction

/-- The two ways of writing the prediction on the wall of a free cube. -/
theorem prediction_eq (b : Length.Band) (X : SpinConfiguration 2 → ℝ) (n : ℕ) :
    Volume.prediction b X n = Detect.prediction b X n := by
  unfold Volume.prediction Detect.prediction Volume.cube XY.freeLaw Detect.freeCube
  rw [ContactGrid.aligned_exterior]
  rfl

theorem wallTransfer : WallTransfer := by
  intro p hp
  obtain ⟨C,hC,h⟩ := Detect.transfer Current.bounded_twist hp
  refine ⟨1,1,C,zero_lt_one,hC,?_⟩
  intro b r L X A hr _ hL _ hX hs hA hm
  rw [prediction_eq,prediction_eq]
  exact h b _ (.of_band b) r L X A hr hL hX hs hA hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror
