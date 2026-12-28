module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Standard

/-! # Uniform comparison with the white tables

Fix the block multiplier and the private height spacing first.
Then the fine-mesh limit may depend on both, and finally the
physical spacing may grow with all the other parameters fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal


open Filter

def ResidualFamily (ν : Grid.Law) : Prop :=
  ∀ m D ε : ℝ, 100 ≤ m → 0 < D → D ≤ m → 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k : ℝ),
      Residual ν k (Grid.Window.standard k hk) D m ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
