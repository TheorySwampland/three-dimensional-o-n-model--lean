module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Cost.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The logarithmic losses disappear strictly before the chosen superlinear power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost

open Real Set Filter
open scoped Topology

variable {C h B γ D K R A a b α σ μ ν : ℝ}

theorem Gain.limit (g : Gain γ μ) (C B A D K R : ℝ) :
    Tendsto (ratio C B γ A D K R (1-μ) (1+μ/2)) (𝓝[>] 0) (𝓝 0) := by
  have h₁ := basis_zero (sub_pos.mpr g.saving) 0
  have h₂ : 0 < 2-(1-μ)-(1+μ/2) := by linarith only [g.pos]
  have h₃ : 0 < (1-μ)*2-(1+μ/2) := by linarith only [g.small]
  unfold ratio
  simpa only [mul_zero,add_zero] using
    (((h₁.const_mul (4*B*2000^γ*2000)).add
      ((basis_zero h₂ (1-μ)).const_mul (12*10^100*A^2*D))).add
        ((basis_zero h₂ 0).const_mul (16*C^2*R))).add
          ((basis_zero h₃ (1-μ)).const_mul (multiplier*K))

theorem Gain.bound (g : Gain γ μ) (C B A D K R : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      total C h (h^(1-μ)) B γ (A*h) D K R ≤ h^(1+μ/2) := by
  filter_upwards [(g.limit C B A D K R).eventually_le_const zero_lt_one,self_mem_nhdsWithin]
    with h he hh
  have hp : 0 < h := hh
  rw [ratio_eq hp C B γ A D K R (1-μ) (1+μ/2)]
  exact mul_le_of_le_one_left (by positivity) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost
end
