module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The stretched exponential comparison at the first scale beats every fixed inverse power of the gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade

open Filter Real
open scoped Topology

variable {b D ε γ c C T α₀ A B K η H : ℝ} {p j n : ℕ}

theorem exponential (he : 0 < ε) (hc : 0 < c) (A D : ℝ) :
    ∀ᶠ T : ℝ in atTop, A * exp (-(c * T^ε)) ≤ T ^ (-D) := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (D/ε) c hc).comp
    (tendsto_rpow_atTop he)).const_mul A
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const one_pos,eventually_gt_atTop (0:ℝ)] with T h hT
  change A * ((T^ε)^(D/ε) * exp (-c * T^ε)) ≤ 1 at h
  rw [← Real.rpow_mul hT.le,mul_div_cancel₀ _ he.ne',neg_mul] at h
  rw [Real.rpow_neg hT.le,← one_div,le_div_iff₀ (Real.rpow_pos_of_pos hT _)]
  rwa [mul_assoc,mul_comm (exp _)]

theorem half_exp (T : ℝ) :
    Real.sqrt (exp (-T)) = exp (-((1/2:ℝ)*T)) := by
  rw [Real.sqrt_eq_iff_eq_sq (exp_pos _).le (exp_pos _).le,sq,← Real.exp_add]
  congr 1
  ring

theorem initial_cost (he : 0 < ε) (hg : 0 < γ) (hc : 0 < c) (A D : ℝ) :
    ∀ᶠ T : ℝ in atTop, A * exp (-(c * (T^ε/2)^γ)) ≤ (T ^ (-D))^2 := by
  filter_upwards [exponential (mul_pos he hg)
    (show 0 < c/(2:ℝ)^γ by positivity) A (D*2),eventually_gt_atTop (0:ℝ)] with T h hT
  rw [Real.div_rpow (by positivity : 0 ≤ T^ε) (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul hT.le,← Real.rpow_mul_natCast hT.le]
  push_cast
  rwa [neg_mul,show c*(T^(ε*γ) / (2:ℝ)^γ) = c/(2:ℝ)^γ * T^(ε*γ) by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end
