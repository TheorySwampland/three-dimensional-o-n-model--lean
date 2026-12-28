module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Near.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Decay

/-!
# From the sector estimate to the original lattice source
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain

open Critical NonGaussian MeasureTheory Filter
open scoped Topology
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Posterior StatisticalMechanics.PhaseDiagram


variable {ν : Grid.Law} {W : Grid.Window} {k : ℕ} {d a D p : ℝ}

/-- All polynomial factors are absorbed uniformly over the two radii.
The coarse meshes below the sector threshold use the universal upper
bound on variation. -/
theorem source_of_sector (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
    (ha : 0 < a) (hD : 1 ≤ D) (hsec : Root.Nets.SectorBound ν W k d a D p) :
    Source ν W k d := by
  refine Near.uniform hk ha (zero_le_one.trans hD) hsec (pairCost_pos W k).le
    (measurable_row W ν k d) ?_
  intro L M ℓ E hL hle hℓ h
  exact pair_bound hν hk hL hle hℓ h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain
end
