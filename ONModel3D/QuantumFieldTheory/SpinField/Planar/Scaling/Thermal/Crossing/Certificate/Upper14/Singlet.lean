module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Group

/-! Integer reductions for the singlet channel at magnetic dimensions up to 14/20. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate

set_option maxHeartbeats 5000000
set_option maxRecDepth 2048

private theorem vacuum : checkVacuum (coeff 3 .singlet) (upper 3) = true := by
  decide +kernel

private theorem fixed0 : small (coeff 3 .singlet) (upper 3) (cut 3) .singlet 0 = true := by
  decide +kernel

private theorem fixed1 : small (coeff 3 .singlet) (upper 3) (cut 3) .singlet 1 = true := by
  decide +kernel

private theorem fixed2 : small (coeff 3 .singlet) (upper 3) (cut 3) .singlet 2 = true := by
  decide +kernel

private theorem fixed3 : small (coeff 3 .singlet) (upper 3) (cut 3) .singlet 3 = true := by
  decide +kernel

private theorem high0 : band (coeff 3 .singlet) (upper 3) 8 0 = true := by
  decide +kernel

private theorem high4 : band (coeff 3 .singlet) (upper 3) 8 4 = true := by
  decide +kernel

private theorem high8 : band (coeff 3 .singlet) (upper 3) 8 8 = true := by
  decide +kernel

theorem singlet14 : Checked (coeff 3 .singlet) (upper 3) (cut 3) .singlet where
  vacuum _ := vacuum
  fixed := four fixed0 fixed1 fixed2 fixed3
  high := high_of_bands high0 high4 high8

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate
