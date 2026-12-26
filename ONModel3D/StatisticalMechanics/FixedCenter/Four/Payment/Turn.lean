module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment.Coefficient
import Mathlib.Tactic

/-! The pressure accumulated along the quarter turn is paid by the
slack on a common upper gain and a fixed power-small charge per site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment

open Regime (b Small)
open Four.Closure (power)
open Five.Closure (p slack)

def turnPrice (D W P : ℝ) := p * (Real.pi / 2) * (workPrice D + restPrice D W P)

variable {β t D W P n g g' g'' : ℝ}

theorem p_pos : 0 < p := zero_lt_one.trans Five.Closure.p_gt

theorem turnPrice_pos (hD : 0 ≤ D) (hW : 0 ≤ W) (hP : 0 ≤ P) : 0 < turnPrice D W P := by
  have hp := p_pos
  unfold turnPrice workPrice restPrice
  positivity

theorem work_product (h : Small β t) (hD : 0 ≤ D) (hn : 0 ≤ n)
    (hd : decay t ≤ 1) (hg : g ≤ g'') :
    decay t * Pay.work β D t n (6*n) g ≤
      2^36 * decay t * g'' + workPrice D * t^power * n := by
  have ht := h.pos
  have he : 0 ≤ decay t := by unfold decay; positivity
  have hu : 0 ≤ workPrice D * t^power * n := by unfold workPrice; positivity
  refine (mul_le_mul_of_nonneg_left (work_le h hD hn g) he).trans ?_
  rw [mul_add,← mul_assoc,mul_comm (decay t) ((2:ℝ)^36)]
  exact add_le_add (mul_le_mul_of_nonneg_left hg (by positivity)) (mul_le_of_le_one_left hu hd)

theorem turn_le (h : Small β t) (hD : 0 ≤ D) (hW : 0 ≤ W) (hP : 0 ≤ P)
    (hd : decay t ≤ 1) (hr : ratio β t ≤ 1) (hc : coefficient β P t ≤ slack)
    (hn : 0 ≤ n) (hg : 0 ≤ g) (hg' : g ≤ g') (hg'' : g' ≤ g'') :
    p * Pay.turn β D W P t n (6*n) g g' ≤
      slack * g'' + turnPrice D W P * t^power * n := by
  have hp := p_pos
  have h₁ := work_product h hD hn hd (hg'.trans hg'')
  have h₂ := rest_le h hD hW hP hn hr g'
  have h₃ := ratio_nonneg h
  have h₄ := h₂.trans (add_le_add (mul_le_mul_of_nonneg_left hg''
    (show 0 ≤ 2^34 * P * ratio β t by positivity)) le_rfl)
  rw [Pay.turn, ← mul_assoc, err_eq h]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₄)
    (show 0 ≤ p * (Real.pi / 2) by positivity)).trans ?_
  exact (le_of_eq (by unfold coefficient turnPrice; ring)).trans
    (add_le_add (mul_le_mul_of_nonneg_right hc ((hg.trans hg').trans hg'')) le_rfl)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment
end
