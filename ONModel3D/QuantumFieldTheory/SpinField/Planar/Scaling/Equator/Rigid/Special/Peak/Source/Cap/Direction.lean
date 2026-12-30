module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Modulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The three logarithms form a direction with exact cancellation
at the fixed insertion and a controlled value at the moving one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

open scoped ContDiff

def direction (ρ : ℝ) (z q : Point 2) :=
  chordLog ρ 0 z + (chordLog ρ 0 q - chordLog ρ z q)

def omitted (n ρ : ℝ) (z q : Point 2) := (1 - window n q) * direction ρ z q

def singular (d : ℝ) := d ^ (-(13 / 8) : ℝ)

theorem singular_nonneg (p q : Point 2) : 0 ≤ singular (chord p q) :=
  Real.rpow_nonneg (chord_mem _ _).1 _

theorem singular_swing {d : ℝ} (hd : 0 < d) : singular d * swing d = contactCost d := by
  rw [singular, contactCost, swing, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hd.le, ← Real.rpow_add hd]
  norm_num

variable {ρ : ℝ} {z q : Point 2}

theorem direction_smooth (hρ : 0 < ρ) (z : Point 2) :
    ContDiff ℝ ∞ (direction ρ z) :=
  contDiff_const.add ((chordLog_smooth hρ 0).sub (chordLog_smooth hρ z))

theorem direction_first (ρ : ℝ) (z : Point 2) : direction ρ z 0 = 0 := by
  simp [direction, chordLog, chord_self, chord_comm z 0]

theorem direction_second (ρ : ℝ) (z : Point 2) :
    direction ρ z z = 2 * chordLog ρ 0 z := by
  rw [direction, show chordLog ρ z z = 0 by simp [chordLog, chord_self]]
  ring

theorem direction_size (hρ : 0 ≤ ρ) (z : Point 2) :
    |direction ρ z z| ≤ 4 * √(oppositeCost (chord 0 z)) := by
  rw [direction_second, abs_mul, abs_of_pos two_pos]
  linarith only [log_size hρ (chord_lt z)]

theorem omitted_eventually (z q : Point 2) :
    ∀ᶠ n in atTop, ∀ ρ, omitted n ρ z q = 0 := by
  by_cases hq : q = 0
  · exact Eventually.of_forall fun n ρ => by rw [omitted, hq, direction_first, mul_zero]
  filter_upwards [window_eventually hq] with n hn ρ
  rw [omitted, hn, sub_self, zero_mul]

theorem omitted_le (n ρ : ℝ) (z q : Point 2) :
    |omitted n ρ z q| ≤ |direction ρ z q| := by
  have h := window_range n q
  rw [omitted, abs_mul, abs_of_nonneg (sub_nonneg.mpr h.2)]
  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ h.1)

theorem sqrt_bound {a : ℝ} (ha : 0 ≤ a) : √a ≤ 1 + a := by
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by linarith only [sq_nonneg a, ha]⟩

theorem omitted_size (n : ℝ) (hρ : 0 ≤ ρ) (z : Point 2) :
    |omitted n ρ z z| ≤ 4 * (1 + oppositeCost (chord 0 z)) :=
  (omitted_le n ρ z z).trans ((direction_size hρ z).trans
    (mul_le_mul_of_nonneg_left (sqrt_bound (opposite_nonneg 0 z)) (by norm_num)))

private theorem root_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    √a + √b + (√c + 1) ≤ 4 * (1 + c + a + b) := by
  linarith only [sqrt_bound ha, sqrt_bound hb, sqrt_bound hc, ha, hb, hc]

theorem direction_bound (hρ : 0 ≤ ρ) (hz : chord z q < 4) :
    |direction ρ z q - direction ρ z z| ≤ 8 * swing (chord z q) *
      (1 + oppositeCost (chord z q) + oppositeCost (chord 0 q) + oppositeCost (chord 0 z)) := by
  have h₁ := log_modulus hρ (chord_lt q) (chord_lt z)
  have h₂ := log_modulus hρ hz (by rw [chord_self]; norm_num : chord z z < 4)
  have he : oppositeCost (chord z z) = 1 := by simp [oppositeCost, chord_self]
  rw [he, Real.sqrt_one] at h₂
  rw [direction, direction, add_sub_add_left_eq_sub, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← mul_add, chord_comm q z]
  exact (mul_le_mul_of_nonneg_left (root_le (opposite_nonneg _ _) (opposite_nonneg _ _)
    (opposite_nonneg _ _)) (mul_nonneg zero_le_two (swing_nonneg _))).trans_eq (by ring)

theorem direction_first_bound (hρ : 0 ≤ ρ) (hz : chord z q < 4) :
    |direction ρ z q| ≤ 8 * swing (chord 0 q) *
      (1 + oppositeCost (chord 0 q) + oppositeCost (chord z q) + oppositeCost (chord 0 z)) := by
  have h₁ := log_modulus hρ (chord_lt q) (chord_lt 0)
  have h₂ := log_modulus hρ hz (by rw [chord_comm]; exact chord_lt z : chord z 0 < 4)
  have he : oppositeCost (chord 0 0) = 1 := by simp [oppositeCost, chord_self]
  rw [he, Real.sqrt_one] at h₁
  rw [chord_comm z 0] at h₂
  rw [← sub_zero (direction ρ z q), ← direction_first ρ z,
    direction, direction, add_sub_add_left_eq_sub, sub_sub_sub_comm, abs_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add h₂ h₁).trans ?_)
  rw [← mul_add, chord_comm q 0]
  exact (mul_le_mul_of_nonneg_left (root_le (opposite_nonneg _ _) (opposite_nonneg _ _)
    (opposite_nonneg _ _)) (mul_nonneg zero_le_two (swing_nonneg _))).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap
end
