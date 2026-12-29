module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Channel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Channel

/-! The grid channel uses the full state to normalize the signal.
The same control applies with a finite free-volume prior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume

open Critical QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh

theorem controlled_channel (W : Grid.Window) (d : Length.Band) {r : ℕ}
    {Λ : Finset Site} (hΛ : box r ⊆ Λ) {k ℓ u : ℝ}
    (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2) (g : SpinGroup 3) (z : Point 2)
    (b : Option Posterior.Axis) (i : Fin 2) :
    Posterior.Controlled (XY.freeLaw d Λ) (Signal.rate (27 * W.price k ^ 2))
      (max 2 (27 * W.price k ^ 2)) (W.channel (XY.freeState d) r k ℓ g u z b i) :=
  controlled_field d hΛ (Gaussian.variance_weight W d hk hℓ hu g z b (box r)) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume
