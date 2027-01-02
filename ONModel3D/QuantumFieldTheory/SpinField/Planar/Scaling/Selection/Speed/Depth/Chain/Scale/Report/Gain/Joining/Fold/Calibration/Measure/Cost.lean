module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorb the terminal cost of the tested sites by the logarithmic diameter normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Network Network.Flow
open Shield.Frontier.Letter.Physical.TreeLaw (gross)
open Packet (price)
open Real (exp)

variable {θ : Wide} {v χ b s B ρ : ℝ} {a k n : ℕ}

theorem gross_price (hv : v ∈ Set.Icc (0:ℝ) 1) (hχ : 0 ≤ χ)
    (hb : 0 ≤ b) (hs : 0 ≤ s) (hρ : s ≤ ρ) (hB : 2*b*k ≤ B)
    (hn : n ≤ k*(a+1)) :
    2*gross θ v χ b s n/4 ≤ 16*exp θ.val * Translation.Packet.price B ρ a := by
  have hv' := Real.rpow_le_one hv.1 hv.2 hχ
  have he : 2*b*s*n ≤ B*ρ*((a:ℝ)+1) := by
    calc
      _ ≤ 2*b*s*((k:ℝ)*(a+1:ℝ)) := mul_le_mul_of_nonneg_left
        (by exact_mod_cast hn) (by positivity)
      _ = 2*b*k*s*((a:ℝ)+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul hB hρ hs (le_trans (by positivity) hB)) (by positivity)
  rw [gross,abs_of_nonneg hs,Translation.Packet.price]
  calc
    _ = 16*exp θ.val * (v^χ * exp (2*b*s*n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (Real.exp_pos _).le hv').trans (Real.exp_le_exp.mpr he))
      (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
