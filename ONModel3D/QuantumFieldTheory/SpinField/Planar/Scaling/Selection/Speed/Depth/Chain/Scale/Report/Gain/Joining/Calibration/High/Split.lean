module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Past
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The low block contracts in reverse time and the high block contracts
forward. On the past half-line, only the low value at zero is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network.Flow.Slot

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {t P : H →L[ℝ] H} {x : Line H} {α β b : ℝ}

structure Split (t P : H →L[ℝ] H) (α β : ℝ) : Prop where
  back : α ∈ Set.Ico 0 1
  front : β ∈ Set.Ico 0 1
  commute : ∀ y, P (t y) = t (P y)
  low : ∀ y, ‖P y‖ ≤ α * ‖t (P y)‖
  high : ∀ y, ‖t (y - P y)‖ ≤ β * ‖y - P y‖

namespace Split

variable (s : Split t P α β)
    (hb : 0 ≤ b) (he : ∀ n ≤ (0:ℤ), ‖x n - t (x (n-1))‖ ≤ b)

private theorem absorb {z c d : ℝ} (hd : d < 1) (h : z ≤ d*z + c) :
    z ≤ c/(1-d) := (le_div_iff₀ (sub_pos.mpr hd)).mpr (by linarith only [h])

include s hb he

theorem low_bound (hz : P (x 0) = 0) :
    ‖past (Line.move 0 P x)‖ ≤ (α*‖P‖*b)/(1-α) := by
  let y := Line.move 0 P x
  have hy (n : ℤ) : y n = P (x n) := by
    unfold y
    rw [Line.move_apply,sub_zero]
  have ha := s.back.1
  refine absorb s.back.2 (past_le y (by positivity) fun n hn => ?_)
  rw [hy]
  rcases hn.eq_or_lt with rfl|hn
  · rw [hz,norm_zero]
    positivity
  have h₀ := P.le_opNorm_of_le (he (n+1) (by omega))
  rw [add_sub_cancel_right,map_sub,s.commute,norm_sub_rev] at h₀
  have h₁ := norm_le_norm_sub_add (t (P (x n))) (P (x (n+1)))
  have h₂ := le_past y (show n+1 ≤ 0 by omega)
  rw [hy] at h₂
  refine (s.low _).trans ((mul_le_mul_of_nonneg_left
    (h₁.trans (add_le_add h₀ h₂)) ha).trans_eq ?_)
  ring

theorem high_bound :
    ‖past (Line.move 0 (1-P) x)‖ ≤ (‖1-P‖*b)/(1-β) := by
  let y := Line.move 0 (1-P) x
  have hy (n : ℤ) : y n = x n - P (x n) := by
    unfold y
    rw [Line.move_apply,sub_zero]
    rfl
  have ha := s.front.1
  refine absorb s.front.2 (past_le y (by positivity) fun n hn => ?_)
  rw [hy]
  have h₀ := (1-P).le_opNorm_of_le (he n hn)
  change ‖(x n - t (x (n-1))) - P (x n - t (x (n-1)))‖ ≤ _ at h₀
  rw [map_sub P,s.commute,sub_sub_sub_comm,← map_sub t] at h₀
  have h₁ := norm_le_norm_sub_add (x n-P (x n)) (t (x (n-1)-P (x (n-1))))
  have h₂ := le_past y (show n-1 ≤ 0 by omega)
  rw [hy] at h₂
  exact h₁.trans ((add_le_add h₀ ((s.high _).trans
    (mul_le_mul_of_nonneg_left h₂ ha))).trans_eq (add_comm ..))

def cost (P : H →L[ℝ] H) (α β : ℝ) :=
  α*‖P‖/(1-α) + ‖1-P‖/(1-β)

omit hb he in
theorem cost_nonneg : 0 ≤ cost P α β := by
  have := s.back.1
  have := sub_pos.mpr s.back.2
  have := sub_pos.mpr s.front.2
  unfold cost
  positivity

theorem estimate (hz : P (x 0) = 0) : ‖past x‖ ≤ cost P α β * b := by
  refine past_le _ (mul_nonneg s.cost_nonneg hb) fun n hn => ?_
  have h₀ := (le_past _ hn).trans (s.low_bound hb he hz)
  have h₁ := (le_past _ hn).trans (s.high_bound hb he)
  rw [Line.move_apply,sub_zero] at h₀ h₁
  refine (le_of_eq (congrArg norm ?_)).trans ((norm_add_le _ _).trans
    ((add_le_add h₀ h₁).trans_eq (by unfold cost; ring)))
  change x n = P (x n) + (x n - P (x n))
  abel

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
