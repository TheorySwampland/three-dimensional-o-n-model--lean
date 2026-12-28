module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Sound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Upper11.Singlet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Upper11.Odd
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Upper11.Charged
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Upper12.Singlet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Upper12.Odd
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Upper12.Charged
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Upper13.Singlet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Upper13.Odd
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Upper13.Charged
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Upper14.Singlet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Upper14.Odd
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Upper14.Charged
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Upper15.Singlet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Upper15.Odd
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Upper15.Charged
import Mathlib.Tactic.FinCases

/-! The five crossing certificates. Each channel is checked in a separate
module. The polynomial identity is independent of the sign computations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Certificate

/-- Zipping the coefficients with the 63 derivative rows drops no entries. -/
theorem data_length (i : Fin 5) :
    rows.length = 63 ∧ (weights i).length = 63 ∧ (data i).length = 63 := by
  fin_cases i <;> decide +kernel

theorem checked (i : Fin 5) (g : Sector) :
    Checked (coeff i g) (upper i) (cut i) g := by
  fin_cases i <;> cases g
  · exact singlet11
  · exact odd11
  · exact charged11
  · exact singlet12
  · exact odd12
  · exact charged12
  · exact singlet13
  · exact odd13
  · exact charged13
  · exact singlet14
  · exact odd14
  · exact charged14
  · exact singlet15
  · exact odd15
  · exact charged15

theorem valid_of_polynomial (i : Fin 5)
    (he : ∀ (g : Sector) (Δ E : ℝ) (l : ℕ), polynomial (coeff i g) Δ E (l:ℝ) =
      ((4:ℝ)^11 * Nat.factorial 11) * combine (data i) g Δ E l) :
    Valid (data i) (upper i) (cut i) :=
  Certificate.sound i (checked i) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
