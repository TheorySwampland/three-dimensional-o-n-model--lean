module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Twist
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Free
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Slice

/-!
# Uniform comparison with an exterior pin

The observation and the conditioning pins are separated by a fixed
annulus. The finite volume may omit sites from any part of the annulus.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open NonGaussian

def ExteriorPin (C : ℝ) : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∀ c : Site, ∀ Λ : Finset Site, ∀ S T : Finset ↥Λ,
    (∀ x ∈ S, ‖x.val - c‖ ≤ (2 : ℝ) * R) →
    (∀ x ∈ T, (10 : ℝ) * R ≤ ‖x.val - c‖) →
    ∀ b : ℝ, ∀ hb : 0 ≤ b, b ≤ betaChi → ∀ (t : Circle) (z : ↥Λ → Circle),
      let W := XY.angleWeight (Bridge.freeGraph hb Λ).charge (fun _ => b) 1
      Twist.given S T W (fun _ => t) z ≤ C * Twist.marginal S W (fun _ => t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate
end
