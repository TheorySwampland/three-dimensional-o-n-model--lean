module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Sensor.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Restore the reciprocal speed in the two averaged tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion

namespace Raw.Tile

variable {P T : Tile} {B L R a C D₀ H : ℝ} {q z p x : Point 2}

def reduced (P : Tile) (z w : Point 2) := P.test z w / P.speed^3

variable {A : ℝ}

namespace Shallow

variable (h : Shallow P B a R) (f : P.Regular B L q)
    (hc : 0 ≤ C) (hd : TestBound L C) (hz : ‖z‖ ≤ 1)

include h f hd hz in
theorem reduced_bound (w : Point 2) : |P.reduced z w| ≤ C := by
  rw [reduced,abs_div,abs_of_pos (pow_pos f.fast _)]
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ h.speed_bounds.1)).trans ((hd f z hz).1 w)

include h f hc hd hz in
theorem reduced_distance (w y : Point 2) :
    |P.reduced z w-P.reduced z y| ≤ C*P.side⁻¹*‖w-y‖ := by
  rw [reduced,reduced,← sub_div,abs_div,abs_of_pos (pow_pos f.fast _)]
  refine (div_le_self (abs_nonneg _) (one_le_pow₀ h.speed_bounds.1)).trans
    (((hd f z hz).2 w y).trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le f.positive (le_mul_of_one_le_right f.positive.le h.speed_bounds.1) |> (fun hv => by simpa only [one_div] using hv)) hc) (norm_nonneg _)

end Shallow

namespace Paired

variable (e : Paired P T B a R)
include e

theorem speed_diff : |P.speed^3-T.speed^3| ≤ 1152*(a*R^3) := by
  obtain ⟨hp,hp',he⟩ := e.left.speed_bounds
  obtain ⟨ht,ht',hf⟩ := e.right.speed_bounds
  rw [e.time] at he
  have hh := abs_sub_le P.speed (exp T.t) T.speed
  rw [abs_sub_comm (exp T.t)] at hh
  have hi : |P.speed-T.speed| ≤ 24*(a*R^3) := by
    linarith only [hh,he,hf,mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ e.left.large (by decide : 2 ≤ 3)) e.left.pos.le]
  have h₀ := zero_le_one.trans hp
  have h₁ := zero_le_one.trans ht
  have hm : |P.speed^2+P.speed*T.speed+T.speed^2| ≤ 48 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [pow_le_pow_left₀ h₀ hp' 2,pow_le_pow_left₀ h₁ ht' 2,
      mul_le_mul hp' ht' h₁ (by norm_num)]
  rw [show P.speed^3-T.speed^3 = (P.speed-T.speed)*(P.speed^2+P.speed*T.speed+T.speed^2) by ring,
    abs_mul]
  exact (mul_le_mul hi hm (abs_nonneg _) ((abs_nonneg _).trans hi)).trans_eq (by ring)

theorem reduced_diff (f : P.Regular B L q) (g : T.Regular B L q)
    (hd : TestBound L C) (ha : Compare L A) (hz : ‖z‖ ≤ 1) (w : Point 2) :
    |P.reduced z w-T.reduced z w| ≤ (A+1152*C)*(a*R^3) := by
  have hp := pow_pos f.fast 3
  have ht := pow_pos g.fast 3
  have h₁ := one_le_pow₀ e.left.speed_bounds.1 (n := 3)
  have h₂ := one_le_pow₀ e.right.speed_bounds.1 (n := 3)
  unfold reduced
  refine (abs_sub_le _ (T.test z w/P.speed^3) _).trans ?_
  rw [← sub_div,abs_div,abs_of_pos hp,div_sub_div _ _ hp.ne' ht.ne',mul_comm (P.speed^3) (T.test z w),← mul_sub,
    abs_div,abs_mul,abs_sub_comm (T.speed^3),abs_of_pos (mul_pos hp ht)]
  refine (add_le_add ((div_le_self (abs_nonneg _) h₁).trans (ha e f g z hz w))
    ((div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le h₁ h₂)).trans
      (mul_le_mul ((hd g z hz).1 _) e.speed_diff (abs_nonneg _) ((abs_nonneg _).trans
        ((hd g z hz).1 w))))).trans_eq ?_
  ring

end Paired

end Raw.Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
