module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Cost.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The power scale meets the microscopic separation and the macroscopic support requirements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost

open Real Set Filter
open scoped Topology

variable {C h B γ D K R A a b α σ μ ν : ℝ}

def pad (C : ℝ) := 10^12*C^2

theorem Gain.size (g : Gain γ μ) (hc : 1 ≤ C) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Size C h (h^(1-μ)) (pad C*h) := by
  have hp := zero_lt_one.trans_le hc
  have ha : 0 < pad C := by unfold pad; positivity
  have hi : 1-μ < 1 := by linarith only [g.pos]
  have h₁ := power_gain hi (show (0:ℝ) < 1/2 by norm_num) C
  have h₂ := power_gain hi (show (0:ℝ) < 1/10^10 by norm_num) (pad C)
  have h₃ := power_gain (show (1:ℝ) < (1-μ)*2 by linarith only [g.small]) ha 1
  have h₄ := power_gain (show (3:ℝ) < (1-μ)*4 by linarith only [g.small])
    zero_lt_one (2000^4)
  have h₅ := power_zero g.exponent
  have h₆ := h₅.const_mul (2*C*2000)
  rw [mul_zero] at h₆
  filter_upwards [h₁,h₂,h₃,h₄,h₅.eventually_le_const (by norm_num : (0:ℝ) < 1/10^80),
    h₆.eventually_le_const zero_lt_one,self_mem_nhdsWithin] with h h1 h2 h3 h4 h5 h6 hh
  have hh' : 0 < h := hh
  rw [rpow_one] at h1 h2 h3
  rw [one_mul] at h3 h4
  refine ⟨hc,hh',⟨rpow_pos_of_pos hh' _,h5⟩,by linarith only [h1],?_,?_,?_,?_,
    ⟨?_,by linarith only [h2]⟩⟩
  · rw [mul_pow,← rpow_mul_natCast hh'.le,Nat.cast_ofNat,← rpow_natCast h 3,Nat.cast_ofNat]
    exact h4
  · linarith only [h6]
  · unfold pad
    linarith only [mul_le_mul_of_nonneg_right (show C ≤ C^2 by nlinarith only [hc]) hh'.le,
      mul_pos hp hh']
  · unfold pad
    linarith only [mul_nonneg (pow_nonneg hp.le 4) (sq_nonneg h)]
  rw [← rpow_mul_natCast hh'.le,Nat.cast_ofNat]
  exact h3

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost
end
