module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two short increments before and after a trial use only
radii in the mass window. They leave a power saving in the full loss. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Scale

open Equator.Window.Ramp.Budget.Plan.Scale
open NonGaussian.Qualification (amplitude)
open NonGaussian.Threshold (axial)

variable {β α C N h x y : ℝ} {ν : State} {r : ℕ}

theorem D_power (hν : Row β ν) (hn : 1 < N) (r : ℕ) (x y : ℝ) :
    N^(D ν r N y - D ν r N x) =
      amplitude ν (radius r N x) / amplitude ν (radius r N y) := by
  rw [D_change hν,Real.rpow_logb (zero_lt_one.trans hn) hn.ne'
    (div_pos (hν.amplitude_pos _) (hν.amplitude_pos _))]

theorem Resolution.short (t : Resolution β ν α C N h r) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 1) (hs : y ≤ x + sigma α h) :
    2 * (D ν r N y - D ν r N x) - (Q ν r N y - Q ν r N x) ≤ 3 * sigma α h := by
  have b := t.increment hx hxy hy
  linarith only [b.harmonic,b.magnetic,hs,t.reserve,
    mul_nonneg t.growth.pos.le (sub_nonneg.mpr hxy)]

namespace Level

variable (t : Level β ν α C N h r x)
include t

theorem full_bound :
    (amplitude ν (wallRadius r N α h x) / amplitude ν (trialRadius r N α h x))^2 *
      (axial ν (trialRadius r N α h x) / axial ν (wallRadius r N α h x)) ≤
        keep α h (Q ν r N) (D ν r N) N x * N^(-(epsilon α*h)/2) := by
  have hl := t.short t.start t.order.1.le t.half le_rfl
  have hw := (t.start.trans t.order.1.le).trans t.order.2.1.le
  have hu := t.short hw t.order.2.2.le t.finish (by linarith only)
  rw [trialRadius,wallRadius,← D_power t.growth.free t.large,← Q_power t.growth.free t.large,
    ← Real.rpow_mul_natCast t.pos.le,← Real.rpow_add t.pos,keep,← Real.rpow_add t.pos]
  apply Real.rpow_le_rpow_of_exponent_le t.large.le
  unfold k
  push_cast
  linarith only [hl,hu,sigma_eq α h,t.reserve]

/-- A prescribed separation factor fits between the two moving radii. -/
theorem trial_room {L : ℕ} (hL : (L:ℝ) ≤ N^(sigma α h)) :
    L * trialRadius r N α h x ≤ wallRadius r N α h x := by
  apply Nat.le_floor
  rw [Nat.cast_mul,mul_comm]
  refine (mul_le_mul (radius_bound t.inner t.large.le (t.start.trans t.order.1.le)).2 hL
    (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg t.pos.le _))).trans ?_
  rw [mul_assoc,← Real.rpow_add t.pos]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le t.large.le (by linarith only [t.narrow,t.reserve]))
    (Nat.cast_nonneg _)

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Scale
