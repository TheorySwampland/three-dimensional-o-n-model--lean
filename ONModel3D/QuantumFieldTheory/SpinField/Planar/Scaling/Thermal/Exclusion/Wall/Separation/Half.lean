module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Reset

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Transfer

/-! The two full half-space redraws at every lattice coordinate
plane preserve the critical XY vacuum law exactly. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open StatisticalMechanics Stiffness.Markov
open CenterPlane (measurable_observed)
open NonGaussian.Threshold (betaChi_pos)

theorem reset_lower (i : Fin 3) (c : ℤ) : Resets (lower i c) (level i c) := by
  refine Resets.of_given (B := upper i c) (fun x => le_total (x i) c) fun Y hy hd => ?_
  exact given_lower betaChi_pos Detection.Positive.Transfer.phase i c (hy.int vacuum)
    (measurable_observed hy.1 hd).stronglyMeasurable

theorem reset_upper (i : Fin 3) (c : ℤ) : Resets (upper i c) (level i c) := by
  refine Resets.of_given (B := lower i c) (fun x => le_total c (x i)) fun Y hy hd => ?_
  exact given_upper betaChi_pos Detection.Positive.Transfer.phase i c (hy.int vacuum)
    (measurable_observed hy.1 hd).stronglyMeasurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
