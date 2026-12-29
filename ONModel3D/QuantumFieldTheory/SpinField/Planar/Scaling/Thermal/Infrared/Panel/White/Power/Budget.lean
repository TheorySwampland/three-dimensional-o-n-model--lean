module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Resolution
import Mathlib.Tactic.FieldSimp

/-! Exponentiating two recorded heights on the same thermal row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Row

open Equator.Window.Ramp.Budget.Plan.Scale
open NonGaussian.Threshold NonGaussian.Qualification

variable {ν : State} {N : ℝ}

private theorem ratio {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hn : 1 < N) (r i j : ℕ) :
    N^(Real.logb N (a r / a j) - Real.logb N (a r / a i)) = a i / a j := by
  have hp := zero_lt_one.trans hn
  rw [Real.rpow_sub hp,Real.rpow_logb hp hn.ne' (div_pos (ha r) (ha j)),
    Real.rpow_logb hp hn.ne' (div_pos (ha r) (ha i))]
  have hr := ha r
  have hi := ha i
  have hj := ha j
  field_simp

theorem magnetic_power (hν : Length.Return.Active ν) (hn : 1 < N) (r : ℕ) (x y : ℝ) :
    N^(Q ν r N y - Q ν r N x) = axial ν (radius r N x) / axial ν (radius r N y) :=
  ratio hν.axial_pos hn _ _ _

theorem harmonic_power (hν : Length.Return.Active ν) (hn : 1 < N) (r : ℕ) (x y : ℝ) :
    N^(D ν r N y - D ν r N x) = amplitude ν (radius r N x) / amplitude ν (radius r N y) :=
  ratio hν.amplitude_pos hn _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Row
