module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Screen
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! The nonconstant logarithmic contribution is continuous as the mass tends to zero from above. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}

theorem shifted_zero (r : ℕ) (k : Mode) :
    shifted r 0 k = Real.log (1 - Real.exp (-(r : ℝ) * omega k)) := by
  rw [shifted, add_zero, Real.sqrt_sq (omega_pos k).le]

theorem shifted_norm (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) (k : Mode) :
    ‖shifted r t k‖ ≤ ‖Real.log (1 - Real.exp (-(r : ℝ) * omega k))‖ := by
  have hk : omega k ≤ √(omega k ^ 2 + t) :=
    (Real.sqrt_sq (omega_pos k).le).symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right ht))
  have hu := sub_le_sub_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hk (neg_nonpos.mpr (Nat.cast_nonneg r)))) 1
  have hl := (mode_pos hr k).trans_le hu
  rw [shifted, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (Real.log_nonpos hl.le (sub_le_self _ (Real.exp_pos _).le)),
    abs_of_nonpos (Real.log_nonpos (mode_pos hr k).le (sub_le_self _ (Real.exp_pos _).le))]
  exact neg_le_neg (Real.log_le_log (mode_pos hr k) hu)

theorem summable_shifted (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) : Summable (shifted r t) :=
  Summable.of_norm_bounded (summable_log hr).norm (shifted_norm hr ht)

theorem shifted_limit (hr : 0 < r) :
    Tendsto (fun t => -2 * ∑' k : Mode, shifted r t k) (𝓝[>] 0) (𝓝 (B r)) := by
  unfold B
  refine Tendsto.const_mul _
    (tendsto_tsum_of_dominated_convergence (f := shifted r) (summable_log hr).norm ?_ ?_)
  · intro k
    have h : ContinuousAt (fun t => 1 - Real.exp (-(r : ℝ) * √(omega k ^ 2 + t))) 0 := by fun_prop
    have hc : ContinuousAt (fun t => shifted r t k) 0 :=
      h.log (by rw [add_zero, Real.sqrt_sq (omega_pos k).le]; exact (mode_pos hr k).ne')
    rw [← shifted_zero]
    exact hc.continuousWithinAt.tendsto
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact shifted_norm hr (le_of_lt ht)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
