module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Group

/-! Integer reductions for the odd channel at magnetic dimensions up to 12/20. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate

set_option maxHeartbeats 5000000
set_option maxRecDepth 2048

private theorem fixed0 : small (coeff 1 .odd) (upper 1) (cut 1) .odd 0 = true := by
  decide +kernel

private theorem fixed1 : small (coeff 1 .odd) (upper 1) (cut 1) .odd 1 = true := by
  decide +kernel

private theorem fixed2 : small (coeff 1 .odd) (upper 1) (cut 1) .odd 2 = true := by
  decide +kernel

private theorem fixed3 : small (coeff 1 .odd) (upper 1) (cut 1) .odd 3 = true := by
  decide +kernel

private theorem high0 : band (coeff 1 .odd) (upper 1) 9 0 = true := by
  decide +kernel

private theorem high4 : band (coeff 1 .odd) (upper 1) 9 4 = true := by
  decide +kernel

private theorem high8 : band (coeff 1 .odd) (upper 1) 9 8 = true := by
  decide +kernel

theorem odd12 : Checked (coeff 1 .odd) (upper 1) (cut 1) .odd where
  vacuum he := by cases he
  fixed := four fixed0 fixed1 fixed2 fixed3
  high := high_of_bands high0 high4 high8

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate
