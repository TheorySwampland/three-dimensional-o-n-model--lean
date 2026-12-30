module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Odd
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Wall

/-! The scalar bounds of a design follow from the estimate of the
undisplaced sum. The odd gain and the transfer to the wall hold for all
rows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical

variable (d : Design) {S : LatticeFamily} {K : Set (FieldLaw 2)}

theorem scalarBounds_of_undisplaced {H q γ : ℝ} (hu : d.Undisplaced S K H q γ) (hH : 0 ≤ H)
    (hγ : 0 < γ) :
    ∃ U q' γ' : ℝ, 0 ≤ U ∧ 0 ≤ q' ∧ 0 < γ' ∧ d.ScalarBounds S K U q' γ' := by
  obtain ⟨R,θ,ε,C,hθ,hε,_,hC,ho⟩ := Mirror.oddGain
  exact d.scalarBounds ho hθ hε hC.le Mirror.wallTransfer hu hH hγ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
