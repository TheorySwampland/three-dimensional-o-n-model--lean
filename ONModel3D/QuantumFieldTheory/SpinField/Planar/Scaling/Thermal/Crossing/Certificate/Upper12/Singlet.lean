module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Group

/-! Integer reductions for the singlet channel at magnetic dimensions up to 12/20. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate

set_option maxHeartbeats 5000000
set_option maxRecDepth 2048

private theorem vacuum : checkVacuum (coeff 1 .singlet) (upper 1) = true := by
  decide +kernel

private theorem fixed0 : small (coeff 1 .singlet) (upper 1) (cut 1) .singlet 0 = true := by
  decide +kernel

private theorem fixed1 : small (coeff 1 .singlet) (upper 1) (cut 1) .singlet 1 = true := by
  decide +kernel

private theorem fixed2 : small (coeff 1 .singlet) (upper 1) (cut 1) .singlet 2 = true := by
  decide +kernel

private theorem fixed3 : small (coeff 1 .singlet) (upper 1) (cut 1) .singlet 3 = true := by
  decide +kernel

private theorem high0 : band (coeff 1 .singlet) (upper 1) 8 0 = true := by
  decide +kernel

private theorem high4 : band (coeff 1 .singlet) (upper 1) 8 4 = true := by
  decide +kernel

private theorem high8 : band (coeff 1 .singlet) (upper 1) 8 8 = true := by
  decide +kernel

theorem singlet12 : Checked (coeff 1 .singlet) (upper 1) (cut 1) .singlet where
  vacuum _ := vacuum
  fixed := four fixed0 fixed1 fixed2 fixed3
  high := high_of_bands high0 high4 high8

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate
