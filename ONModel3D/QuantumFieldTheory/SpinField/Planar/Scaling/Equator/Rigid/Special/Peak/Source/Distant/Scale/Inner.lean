module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Scale.Signal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The price near a remote direction is summable in distance from
either mark, up to the chosen small radial loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Scale

open Real Set Filter
variable {δ k r X H K B T φ : ℝ}
namespace Range
variable (h : Range δ k)
include h

theorem inside (hr : 1 ≤ r) (hk : r ≤ k) :
    signal δ H k ^ 2 * thin δ k * r^δ ≤ inner δ H k r := by
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (one_pos.trans_le hr).le hk h.small.1.le)
    (mul_nonneg (sq_nonneg _) h.decay.1.le)).trans ((h.total le_rfl).trans ?_)
  rw [outer,one_rpow,mul_one,inner,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg H)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (one_pos.trans_le hr) hk (by norm_num : -(3:ℝ) ≤ 0))
      (rpow_nonneg h.pos.le _))
  rw [← rpow_add h.pos]
  exact rpow_le_rpow_of_exponent_le h.mark (by linarith only [h.small.1])

theorem plain (hH : 1 ≤ H) (hr : 1 ≤ r) (hk : r ≤ k) :
    signal δ H k*r^(-3+2*δ) ≤ inner δ H k r := by
  have hp := (one_pos.trans_le hr)
  rw [signal,rpow_add hp,mul_comm (r^(-(3:ℝ))),← mul_assoc,mul_assoc H]
  unfold inner
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul (le_self_pow₀ hH (by decide)) ?_
      (mul_nonneg (rpow_nonneg h.pos.le _) (rpow_nonneg hp.le _)) (sq_nonneg _))
    (rpow_nonneg hp.le _)
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow hp.le hk
    (show 0 ≤ 2*δ by linarith only [h.small.1])) (rpow_nonneg h.pos.le _)).trans ?_
  rw [← rpow_add h.pos]
  exact rpow_le_rpow_of_exponent_le h.mark (by linarith only [h.small.1])

theorem close (hr : 1 ≤ r) (ht : r ≤ T) :
    (signal δ H k)^2 ≤ T^3 * inner δ H k r := by
  have hp := one_pos.trans_le hr
  rw [signal,mul_pow,← rpow_mul_natCast h.pos.le]
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h.mark
    (by push_cast; linarith only [h.small.1] : δ*((2:ℕ):ℝ) ≤ 8*δ)) (sq_nonneg H)).trans ?_
  have he := h.pos
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le ht 3)
    (show 0 ≤ inner δ H k r by unfold inner; positivity))
  rw [inner,rpow_neg hp.le,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast]
  field_simp

end Range

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Scale
end
