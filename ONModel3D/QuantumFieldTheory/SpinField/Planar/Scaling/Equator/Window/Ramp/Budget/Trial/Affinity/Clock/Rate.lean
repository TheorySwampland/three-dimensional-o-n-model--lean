module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Rates at the integer clock radii. The unused gap gives four
powers of the contraction exponent after squaring, and each past
failure gives the single-end exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open Shift (Pair Test)

namespace Grid

variable (g : Grid) {a α γ : ℝ} {i j : ℕ}

def rate (α : ℝ) : ℝ := (1/(g.m:ℝ))^α

theorem step_pos : 0 < (g.m:ℝ) := Nat.cast_pos.mpr g.step

theorem rate_pos (α : ℝ) : 0 < g.rate α :=
  Real.rpow_pos_of_pos (one_div_pos.mpr g.step_pos) _

theorem ratio_eq (i d : ℕ) :
    (g.radius i:ℝ) / g.radius (i+d) = (1/(g.m:ℝ))^d := by
  have hr : 0 < (g.r:ℝ) := Nat.cast_pos.mpr g.start
  have hm := g.step_pos
  rw [radius,radius,pow_add]
  push_cast
  field_simp
  rw [← mul_pow,mul_one_div,div_self hm.ne',one_pow]

theorem exponent (ha : α ≤ a) (d : ℕ) :
    ((1/(g.m:ℝ))^d)^a ≤ g.rate α ^ d := by
  have he := one_div_pos.mpr g.step_pos
  have hh : 1/(g.m:ℝ) ≤ 1 := (div_le_one g.step_pos).mpr (by exact_mod_cast g.step)
  rw [← Real.rpow_natCast_mul he.le,rate,← Real.rpow_mul_natCast he.le,mul_comm _ a]
  exact Real.rpow_le_rpow_of_exponent_ge he hh
    (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg d))

theorem inner_ratio (ha : α ≤ a) (i : ℕ) :
    ((g.r:ℝ) / g.radius i)^a ≤ g.rate α ^ i := by
  have he := g.ratio_eq 0 i
  rw [show g.radius 0 = g.r by simp [radius],zero_add] at he
  rw [he]
  exact g.exponent ha i

theorem outer_ratio (ha : α ≤ a) (ha₀ : 0 ≤ a) (hj : j ≤ g.l+2) :
    ((g.reverse j:ℝ) / g.n)^a ≤ g.rate α ^ j := by
  have he := g.ratio_eq (g.l+2-j) j
  rw [Nat.sub_add_cancel hj] at he
  refine (Real.rpow_le_rpow (by positivity : 0 ≤ (g.reverse j:ℝ)/g.n)
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Nat.cast_pos.mpr (g.start.trans (g.start_le (g.l+2)))) (Nat.cast_le.mpr g.length)) ha₀).trans ?_
  rw [reverse,he]
  exact g.exponent ha j

theorem gap_ratio (hg : α ≤ 4*γ) (C : ℝ) (hij : i+j < g.l) :
    (C * ((g.radius (i+1):ℝ) / g.reverse (j+1))^(2*γ))^2 ≤
      C^2 * g.rate α ^ (g.l-(i+j)) := by
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
  have he : g.reverse (j+1) = g.radius (i+1+(g.l-(i+j))) :=
    congrArg g.radius (show g.l+2-(j+1) = i+1+(g.l-(i+j)) by omega)
  rw [he,g.ratio_eq,← Real.rpow_mul_natCast (by positivity),Nat.cast_two,
    show 2*γ*2 = 4*γ by ring]
  exact g.exponent hg _

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock
end
