module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Cube

/-!
# The fixed-ratio deletion estimate implies prediction comparison
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open NonGaussian Filter

theorem PredictionComparison.of_cube {D : ℝ} (hD : 0 < D)
    (hc : ∀ᶠ r : ℕ in atTop,
      WallGate.Cost betaChi (box (4 * r)) (box r) (cubeWall (4 * r)) D) :
    PredictionComparison IsBoundedObservable := by
  apply PredictionComparison.of_wall hD
  filter_upwards [eventually_gt_atTop 0, hc] with r hr hcost k hrk X hX hs
  exact WallGate.cube_comparison hcost hD hr hrk hX
    (hs.mono (Finset.coe_subset.mpr Finset.sdiff_subset))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
