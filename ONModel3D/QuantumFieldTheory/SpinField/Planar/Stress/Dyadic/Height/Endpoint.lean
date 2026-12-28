module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Removal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.TV

/-! # True spin endpoints for the retained and deleted tables

The stationary-height reduction, the posterior comparison, and the
physical grid use the same measured spin windows. The two endpoint
orders can be exchanged before choosing the isolated coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Endpoint

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open NonGaussian

theorem mean_change (N : Root.Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ) (p : Part)
    (hc : N.Comparable) (a : Bool) (ω : Root.Nets.Sample) (k : Root.Nets.Label)
    {d : ℝ} (hd : 0 ≤ d) (h : N.SpinBudget W ν r a ω k d) :
    (∫ η, N.affineChange W ν r p (Root.Nets.replaceHeight a ω η) k ∂law.toMeasure) ≤
      9 * (Root.Nets.capacity N.k * 5 ^ 3) * 500 * N.depth k.1 ^ 4 * d :=
  N.affineChange_height W ν r p hc a ω k hd (N.heightBudget_of_spin W ν r a ω k h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Endpoint
end
