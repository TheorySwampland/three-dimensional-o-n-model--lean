module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Mean
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Set the height of the one-sided cutoff by the scale of the
readings and the requested accuracy. A sufficiently close finite
sum then approximates the projected exponential to order one over k. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Fan

open Critical Filter MeasureTheory Real

variable {Q : FieldLaw 2} {N : ℕ} {σ k : ℝ}
    {V : Lp ℝ 2 Q.toMeasure} {U : Fin N → Lp ℝ 2 Q.toMeasure}

def mass (σ : ℝ) : ℝ := (π*σ)^2/(2*rate)

def height (σ k : ℝ) : ℝ := 5 * mass σ + 2 * log k

def capCost : ℝ := √(4 * (1 + 2 * π))

theorem capCost_pos : 0 < capCost := by unfold capCost; positivity

theorem mass_pos (hσ : 0 < σ) : 0 < mass σ := by
  have := rate_pos
  unfold mass
  positivity

theorem height_gt (hσ : 0 < σ) (hk : 1 ≤ k) : log k < height σ k := by
  unfold height
  linarith only [log_nonneg hk,mass_pos hσ]

theorem height_pos (hσ : 0 < σ) (hk : 1 ≤ k) : 0 < height σ k :=
  (log_nonneg hk).trans_lt (height_gt hσ hk)

theorem shift_error (σ : ℝ) (hk : 0 < k) :
    4 * ((1+2*π) * exp (mass σ - height σ k)) * exp (4 * mass σ) = (capCost / k)^2 := by
  rw [capCost,div_pow,sq_sqrt (by positivity),mul_assoc,mul_assoc (1+2*π),← exp_add]
  have he : mass σ - height σ k + 4 * mass σ = -(log k + log k) := by unfold height; ring
  rw [he,exp_neg,exp_add,exp_log hk]
  ring

theorem compare (hN : 0 < N) (hσ : 0 < σ) (hk : 1 ≤ k) (hl : 0 ≤ height σ k)
    (hU : ∀ i, Tame Q.toMeasure rate σ (U i))
    (hV : Tame Q.toMeasure rate σ V)
    (he : ‖V - total U‖ ≤ exp (mass σ - height σ k))
    (hv : MemLp (fun w => exp (V w)) 2 Q.toMeasure)
    (hw : MemLp (fun w => exp (total (fun i => cap hl (U i)) w)) 2 Q.toMeasure) :
    ‖expVector hv - expVector hw‖ ≤ capCost / k := by
  have hp := zero_lt_one.trans_le hk
  have hπ : σ ≤ π * σ := le_mul_of_one_le_left hσ.le (by linarith only [pi_gt_three])
  have hb : σ^2/(2*rate) ≤ mass σ :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hσ.le hπ 2) (mul_pos two_pos rate_pos).le
  have hd : ‖V - total (fun i => cap hl (U i))‖ ≤ (1+2*π) * exp (mass σ - height σ k) := by
    have hh := dist_triangle V (total U) (total (fun i => cap hl (U i)))
    simp only [dist_eq_norm] at hh
    refine hh.trans ?_
    rw [add_mul,one_mul]
    refine add_le_add he ((total_cap_le hN hl hσ hU).trans ?_)
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_sub hb le_rfl)) (by positivity)
  refine le_of_sq_le_sq ?_ (div_pos capCost_pos hp).le
  rw [← shift_error σ hp]
  exact expVector_compare hv hw (mul_pos pi_pos hσ) (hV.mono rate_pos hσ hπ)
    (total_cap_tame hN hl hU) (by positivity) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Fan
end
