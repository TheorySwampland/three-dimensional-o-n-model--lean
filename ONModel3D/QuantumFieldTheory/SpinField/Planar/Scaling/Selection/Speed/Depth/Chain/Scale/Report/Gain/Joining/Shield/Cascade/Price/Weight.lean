module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Price.Scale

/-! The selected subset pays one common list cost. All individual powers are measured in the original scale ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.Stationary.Measured

open Finset Real
open scoped Classical

variable {x v γ χ t u z ε θ K P p D : ℝ} {m n r : ℕ}

theorem Compared.weight (h : Compared x v γ χ u (slack P t m))
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hc : 0 < χ) (hc' : χ ≤ 1)
    (ht : 100 ≤ t) (hu : 0 ≤ u) (hP : 0 < P)
    (hn : 1 ≤ n) (hn' : n ≤ m)
    (he : v ≤ t ^ (-(request P χ * (n:ℝ)))) :
    x ≤ exp u * (t^(-P))^n := by
  have ht₁ : 1 ≤ t := by linarith only [ht]
  have ht₀ := zero_lt_one.trans_le ht₁
  have h₁ := Real.one_le_exp hu
  have h₂ : 1 + γ * exp u ≤ 2*exp u := by
    linarith only [h₁,mul_le_of_le_one_left (exp_pos u).le hg']
  refine (h.family hg hc.le hc').trans ?_
  refine (add_le_add ((slack_le hP ht₁ hn').trans
    (le_mul_of_one_le_left (slack_pos P ht₀ n).le h₁))
    (mul_le_mul h₂ (slack_compare ht₀ hc h.1.1 he) (Real.rpow_nonneg h.1.1 _)
      (by positivity))).trans ?_
  calc
    _ = exp u * (3 * slack P t n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (slack_three ht hn P) (exp_pos u).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.Stationary.Measured
end
