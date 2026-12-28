module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Group

/-! Integer reductions for the charged channel at magnetic dimensions up to 15/20. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate

set_option maxHeartbeats 5000000
set_option maxRecDepth 2048

private theorem fixed0 : small (coeff 4 .charged) (upper 4) (cut 4) .charged 0 = true := by
  decide +kernel

private theorem fixed1 : small (coeff 4 .charged) (upper 4) (cut 4) .charged 1 = true := by
  decide +kernel

private theorem fixed2 : small (coeff 4 .charged) (upper 4) (cut 4) .charged 2 = true := by
  decide +kernel

private theorem fixed3 : small (coeff 4 .charged) (upper 4) (cut 4) .charged 3 = true := by
  decide +kernel

private theorem high0 : band (coeff 4 .charged) (upper 4) 8 0 = true := by
  decide +kernel

private theorem high4 : band (coeff 4 .charged) (upper 4) 8 4 = true := by
  decide +kernel

private theorem high8 : band (coeff 4 .charged) (upper 4) 8 8 = true := by
  decide +kernel

theorem charged15 : Checked (coeff 4 .charged) (upper 4) (cut 4) .charged where
  vacuum he := by cases he
  fixed := four fixed0 fixed1 fixed2 fixed3
  high := high_of_bands high0 high4 high8

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate
