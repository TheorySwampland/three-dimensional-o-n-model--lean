module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Coefficient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two-step dimension recurrence of the radial spin partition
function and its logarithmic derivative, continuity/star.md, lines 28–42. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

variable {n : ℕ}

private theorem coeff_difference (hn : 0 < n) (k : ℕ) :
    coeff n (k+1) - coeff (n+2) (k+1) = coeff (n+4) k / ((n:ℝ)*(n+2)) := by
  have hs := coeff_shift (n+2) k
  rw [Nat.cast_add, Nat.cast_ofNat] at hs
  rw [coeff_succ, div_mul_eq_div_div_swap, ← coeff_shift, coeff_succ,
    Nat.cast_add, Nat.cast_ofNat, div_mul_eq_div_div_swap (coeff (n+4) k), hs]
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  field_simp
  ring

theorem part_step (hn : 0 < n) (t : ℝ) :
    part n t = part (n+2) t + t * part (n+4) t / ((n:ℝ)*(n+2)) := by
  have ha := coeff_summable hn t
  have hb := coeff_summable (show 0 < n+2 by omega) t
  rw [← sub_eq_iff_eq_add', part, part, part, ← ha.tsum_sub hb,
    (ha.sub hb).tsum_eq_zero_add, coeff_zero, coeff_zero, sub_self, zero_add,
    ← tsum_mul_left, ← tsum_div_const]
  refine tsum_congr fun k => ?_
  rw [← sub_mul, coeff_difference hn, pow_succ]
  ring

theorem gain_step (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    1 = n * gain n t + t * gain n t * gain (n+2) t := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha := part_pos hn ht
  have hb := part_pos (show 0 < n+2 by omega) ht
  calc
    1 = (part (n+2) t + t * part (n+4) t / ((n:ℝ)*(n+2))) / part n t := by
      rw [← part_step hn, div_self ha.ne']
    _ = _ := by
      rw [gain, gain, Nat.cast_add, Nat.cast_ofNat]
      field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
