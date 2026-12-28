module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Row
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith

/-! Transfer the old-window boundary estimate to the smaller integer
radius used by the resampling box at each exposed site. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid.Prepared

open Finset StatisticalMechanics Scale
open NonGaussian.Threshold (axial axial_pos)

variable {ν : State} {R : ℕ} {N U B : ℝ} {t : Grid ν R N} {i : ℕ}
    {W : Finset Site} {ω : t.Ω W} {z : t.Stops W} {b : ↥(t.B W)}
    (p : t.Prepared U B)

include p

theorem reopen_axial (i : ℕ) :
    axial ν (t.reopen i) ≤ t.C^2 * 2048^2 *
      axial ν (max 1 (radius t.r N (t.height i - t.σ))) := by
  have h := t.reopen_pos p.room i
  have hl := (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 1024)).trans (t.reopen_bound i)
  rw [max_eq_right (h.trans hl),← div_le_iff₀ (axial_pos t.resolution.growth.free _)]
  have hi : (0:ℝ) < t.reopen i := Nat.cast_pos.mpr h
  have hv : 1 ≤ (t.r:ℝ) * N^(t.height i - t.σ) / 1024 :=
    (Nat.one_le_floor_iff _).mp h
  have hx : (t.r:ℝ) * N^(t.height i - t.σ) / 1024 / 2 < t.reopen i :=
    Nat.div_two_lt_floor hv
  have hr : (radius t.r N (t.height i - t.σ) : ℝ) ≤ t.r * N^(t.height i - t.σ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg t.size.base.le _))
  have hu : (radius t.r N (t.height i - t.σ) : ℝ) / t.reopen i ≤ 2048 :=
    (div_le_iff₀ hi).mpr (by linarith only [hx,hr])
  have hone := (one_le_div hi).mpr (Nat.cast_le.mpr hl)
  refine (t.resolution.growth.magnetic_upper h hl).trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hone
      (by linarith only [t.stop.pos] : 3/2-2*t.α ≤ 2)).trans ?_) (sq_nonneg _))
  rw [Real.rpow_two]
  exact pow_le_pow_left₀ (zero_le_one.trans hone) hu 2

theorem old_reopen (hi : i < t.f) (hz : z ∈ t.good ω i)
    (hb : b ∈ t.selected ω ∩ t.alive i z) :
    (∑ j ∈ t.past ω z i b, (t.strength (z j).val)^2 * axial ν (t.reopen i)) ≤
      t.C^2 * 2048^2 * N^(-(separation t.α/8)) := by
  have ha : 0 ≤ t.pairFee ω z i b :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hm := (le_add_of_nonneg_right ha).trans (p.past ω i hi z hz b hb)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [boundaryFee,mul_sum]
  exact sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (p.reopen_axial i)
    (sq_nonneg _)).trans_eq (mul_left_comm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid.Prepared
