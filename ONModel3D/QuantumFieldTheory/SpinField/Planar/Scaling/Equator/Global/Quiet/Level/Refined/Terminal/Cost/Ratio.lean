module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Cost.Collect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Cost.Choice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Factor the exact radial bound into a common power times four elementary decaying functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost

open Real Set Filter
open scoped Topology

variable {C h B γ D K R A a b α σ μ ν : ℝ}

def basis (a b h : ℝ) := h^a - b*(log h*h^a)

theorem basis_zero (ha : 0 < a) (b : ℝ) :
    Tendsto (basis a b) (𝓝[>] 0) (𝓝 0) := by
  unfold basis
  simpa only [mul_zero,sub_zero] using
    (power_zero ha).sub ((tendsto_log_mul_rpow_nhdsGT_zero ha).const_mul b)

def ratio (C B γ A D K R α σ h : ℝ) :=
  4*B*2000^γ*2000 * basis (α*(γ+1)-σ) 0 h +
    (12*10^100*A^2*D)*basis (2-α-σ) α h +
    16*C^2*R*basis (2-α-σ) 0 h +
    multiplier*K*basis (α*2-σ) α h

theorem ratio_eq (hh : 0 < h) (C B γ A D K R α σ : ℝ) :
    total C h (h^α) B γ (A*h) D K R = ratio C B γ A D K R α σ h * h^σ := by
  have hx := rpow_pos_of_pos hh α
  have hs := rpow_pos_of_pos hh σ
  unfold total error price Integral.weight ratio basis
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2000) hx.le,log_div (exp_pos _).ne' hx.ne',
    log_exp,log_rpow hh,div_div_eq_mul_div]
  rw [rpow_sub hh (α*(γ+1)),rpow_sub hh (2-α),rpow_sub hh (α*2),
    rpow_mul hh.le α (γ+1),rpow_add hx,rpow_one,rpow_sub hh 2 α,rpow_mul hh.le α 2,
    rpow_two,rpow_two]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost
end
