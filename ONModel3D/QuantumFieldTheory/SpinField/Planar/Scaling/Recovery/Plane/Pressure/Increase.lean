module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Graph
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.RotorOrder

/-! For ferromagnetic couplings, adding the same edges has a
larger partition ratio on the stronger base graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure

open MeasureTheory StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Twist (graphWeight graphWeight_eq edgeCharge)

variable {I E : Type} [Fintype I] [Fintype E]

local notation "Z[" x "," y ";" g "]" => (∫ z, graphWeight x y g z ∂XY.product I)

theorem increase (x y : E → I) {L M J : E → ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hJ : L ≤ J) :
    Z[x,y;L+M] * Z[x,y;J] ≤ Z[x,y;J+M] * Z[x,y;L] := by
  have hLM : L ≤ L+M := fun e => le_add_of_nonneg_right (hM e)
  have hdiff : (L+M)-L ≤ (J+M)-J := by
    intro e
    simp only [Pi.sub_apply,Pi.add_apply,add_sub_cancel_left,le_refl]
  have h := OrderedPhase.Radial.rotor_partition_lattice (edgeCharge x y) hL hLM hJ hdiff
  rw [mul_comm (XY.partition (edgeCharge x y) L 1)] at h
  simpa only [graphWeight_eq, XY.partition] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure
