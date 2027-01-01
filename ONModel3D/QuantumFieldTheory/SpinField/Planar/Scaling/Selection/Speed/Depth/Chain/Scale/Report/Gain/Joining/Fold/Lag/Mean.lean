module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Sweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Take the average before taking the absolute value of the coarse row. A signed sum of child measurements represents one parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Finset
open scoped Classical

variable {Y : Type} [Fintype Y] [Nonempty Y] {u G M : ℝ}

theorem mean_bound (p : Y → ℝ) (h : ∀ c, |u - p c| ≤ G)
    (hp : |∑ c, p c| ≤ Fintype.card Y * M) :
    |u| ≤ G + M := by
  have hn : 0 < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add,← abs_of_pos hn,← abs_mul]
  have hs : (∑ c, (u - p c)) + ∑ c, p c = Fintype.card Y * u := by
    rw [sum_sub_distrib,sub_add_cancel,sum_const,card_univ,nsmul_eq_mul]
  rw [← hs,abs_of_pos hn]
  refine (abs_add_le _ _).trans (add_le_add ?_ hp)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun c _ => h c)).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem mean_parent (p : Y → ℝ) {v : ℝ} (h : ∀ c, |u - p c| ≤ G)
    (hp : |(∑ c, p c) - Fintype.card Y * v| ≤ Fintype.card Y * M) :
    |u-v| ≤ G + M := by
  refine mean_bound (fun c => p c - v) (fun c => ?_) ?_
  · rw [sub_sub_sub_cancel_right]
    exact h c
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  exact hp

theorem absorb_half {I : Type} [Fintype I] (v : I → ℝ)
    (hM : 0 ≤ M) (h : ∀ i, |v i| ≤ M + ‖v‖ / 2) :
    ‖v‖ ≤ 2 * M := by
  have ha : ‖v‖ ≤ M + ‖v‖ / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact h i
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
