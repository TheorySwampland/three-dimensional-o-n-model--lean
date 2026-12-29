module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Twist
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Reference
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity

/-! Use the uniform free-volume prediction estimate with the full-lattice center. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower

open StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget.Trial

theorem square_first (ht : Current.BoundedTwist) :
    ∃ δ K : ℝ, 2 < δ ∧ δ < 3 ∧ 1 ≤ K ∧ ∀ (b : Length.Band) (r R : ℕ), 1 ≤ r →
      First b (Relay.Distance.square.score b (XY.freeState b)) (Scale.decay δ) K r R := by
  obtain ⟨δ,M,hδ,hδ',hM,h⟩ := Affinity.uniform ht
  obtain ⟨C,hC,hf⟩ := Spatial.Reference.full_first ht
  refine ⟨δ,C*M,hδ,hδ',one_le_mul_of_one_le_of_one_le hC hM,?_⟩
  intro b r R hr n o x hn _ hx
  rw [mul_div_assoc, Scale.decay_ratio hr (by omega), mul_assoc]
  exact (hf b Relay.Distance.square hr hn hx).trans
    (mul_le_mul_of_nonneg_left (h b o x r n hr hn hx) (zero_le_one.trans hC))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower
end
