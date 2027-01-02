module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Report
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Convert between the physical powers and the logarithmic window. The common length is fixed after the target rate and before the final measurement depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost

open Filter Real Asymptotics
open scoped Topology

variable {δ ε : ℝ}


open Meet (PositiveScale window depth)

variable {l : Filter ℕ} {w : ℕ → ℝ} (hw : PositiveScale l w)
include hw

theorem fixed (hε : 0 < ε) (A : ℝ) :
    ∀ᶠ s in l, A ≤ exp (ε*window w s) := by
  filter_upwards [hw.window_top.eventually_ge_atTop (A/ε)] with s hs
  exact le_trans (by linarith only [(div_le_iff₀ hε).mp hs]) (Real.add_one_le_exp _)

theorem short (hε : 0 < ε) (A : ℝ) (hA : 0 ≤ A) (D : ℕ) :
    ∀ᶠ s in l, A*depth w D s ≤ exp (ε*window w s) := by
  have hl := ((isLittleO_pow_exp_pos_mul_atTop 1 hε).const_mul_left
    (A*((D:ℝ)+1))).comp_tendsto hw.window_top
  filter_upwards [hw.upper_depth D,hl.bound one_pos] with s hs hv
  change ‖A*((D:ℝ)+1)*window w s^1‖ ≤ 1*‖exp (ε*window w s)‖ at hv
  rw [pow_one,one_mul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_assoc] at hv
  exact (mul_le_mul_of_nonneg_left hs hA).trans ((le_abs_self _).trans hv)

theorem precision (A R : ℝ) :
    ∃ m : ℕ, ∀ᶠ s in l, A*w s^m ≤ exp (-R*window w s) := by
  obtain ⟨m,hm⟩ := exists_nat_ge (2*(R+1))
  refine ⟨m,?_⟩
  filter_upwards [hw.pos,hw.window_top.eventually_ge_atTop 2,fixed hw one_pos A] with s hp hs ha
  have he : w s^m = exp ((m:ℝ)*(1-window w s)) := by
    rw [Meet.window,sub_sub_cancel,Real.exp_natCast_mul,Real.exp_log hp]
  refine (mul_le_mul_of_nonneg_right ha (pow_pos hp m).le).trans ?_
  rw [he,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_right hm (zero_le_one.trans (one_le_two.trans hs))]

theorem target (hδ : 0 < δ) (A R : ℝ) :
    ∀ᶠ B : ℕ in atTop, ∀ᶠ s in l,
      exp (A*window w s-δ/2*depth w B s) ≤ exp (-R*window w s) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((A+R)/(δ/2))] with B hb
  filter_upwards [hw.large] with s hs
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (half_pos hδ)).mp hb)
    (zero_le_one.trans hs),mul_le_mul_of_nonneg_left (Meet.lower_depth w B s) (half_pos hδ).le]

theorem refund (m : ℕ) :
    ∀ᶠ s in l, exp (-(m:ℝ)*window w s) ≤ w s^m := by
  filter_upwards [hw.pos] with s hs
  have he : exp (m*log (w s)) = w s^m := by rw [Real.exp_natCast_mul,Real.exp_log hs]
  rw [← he,Real.exp_le_exp,Meet.window]
  linarith only [Nat.cast_nonneg (α := ℝ) m]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost
end
