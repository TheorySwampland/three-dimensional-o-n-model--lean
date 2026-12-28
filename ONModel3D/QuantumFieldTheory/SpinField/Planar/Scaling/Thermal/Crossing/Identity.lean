module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Expression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Data
import Mathlib.Tactic.FinCases

/-! Verification of the five integer functionals against their coefficient
tables. All three channels are checked separately in the kernel. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Expression

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem tables (i : Fin 5) (g : Sector) :
    agrees (coeff i g) (data i) g = true := by
  fin_cases i <;> cases g <;> decide +kernel

/-- Equality on arbitrary real energy and dimension and every spin.
No positivity or spectral assumptions enter this computation. -/
theorem polynomial_eq (i : Fin 5) (g : Sector) (Δ E : ℝ) (l : ℕ) :
    polynomial (coeff i g) Δ E l =
      (4 ^ 11 * (Nat.factorial 11 : ℝ)) * combine (data i) g Δ E l :=
  agrees_sound E Δ (tables i g) (admissible i) l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
