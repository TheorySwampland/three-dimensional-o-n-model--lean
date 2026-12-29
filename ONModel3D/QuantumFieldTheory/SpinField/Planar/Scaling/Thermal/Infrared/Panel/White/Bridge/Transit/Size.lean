module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Transit.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Size
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare charge-two clock units without using power growth
outside the thermal history. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Transit

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Window.Bridge.Mesh (unit)
variable {j R : ℕ} {N P η : ℝ}

theorem unit_pos (β : Length.Band) {s : ℕ} (hs : 1 ≤ s) :
    0 < unit (XY.freeState β) s :=
  mul_pos (by positivity) (Length.Ratio.amplitude_pos (Length.in_band β.property).1 _)

theorem scale_unit (β : Length.Band) (hj : 2^j ≤ R) :
    unit (XY.freeState β) R ≤ ((R:ℝ)/2^j)^3 * unit (XY.freeState β) (2^j) := by
  unfold unit
  refine (mul_le_mul_of_nonneg_left (Length.Ratio.amplitude_antitone (Length.in_band β.property).1.le hj)
    (by positivity)).trans_eq ?_
  rw [Nat.cast_pow,Nat.cast_two]
  field_simp

theorem cutoff (β : Length.Band) (hn : 1 ≤ N)
    (he : N^(η/16) = P) (hp : 32 ≤ P) (hj : 2^j ≤ R)
    (hu : (R:ℝ)/2^j ≤ 2*P^4) :
    1/P/unit (XY.freeState β) (2^j) * (unit (XY.freeState β) R/N^η) ≤ 1 := by
  have hp' : 1 ≤ P := by linarith only [hp]
  have hΓ := unit_pos β (s := 2^j) (one_le_pow₀ one_le_two)
  have hN : N^η = P^16 := by
    rw [← he,← Real.rpow_mul_natCast (zero_le_one.trans hn)]
    congr 1
    norm_num
  rw [hN,div_mul_div_comm,div_le_one (by positivity),div_mul_eq_mul_div,one_mul,
    div_le_iff₀ (by positivity)]
  refine (scale_unit β hj).trans ?_
  have h : ((R:ℝ)/2^j)^3 ≤ P^17 := by
    refine (pow_le_pow_left₀ (by positivity) hu 3).trans ?_
    have h₁ := le_self_pow₀ hp' (by decide : (5:ℕ) ≠ 0)
    linarith only [mul_le_mul_of_nonneg_left (show 8 ≤ P^5 by linarith only [hp,h₁])
      (show 0 ≤ P^12 by positivity)]
  exact (mul_le_mul_of_nonneg_right h hΓ.le).trans_eq (by ring)

theorem expand_unit (β : Length.Band) (i d : ℕ) :
    unit (XY.freeState β) (2^(i+d)) ≤ ((2:ℝ)^d)^3 * unit (XY.freeState β) (2^i) := by
  unfold unit
  refine (mul_le_mul_of_nonneg_left (Length.Ratio.amplitude_antitone (Length.in_band β.property).1.le
    (show (2:ℕ)^i ≤ 2^(i+d) from pow_le_pow_right₀ one_le_two (by omega))) (by positivity)).trans_eq ?_
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_two,pow_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Transit
