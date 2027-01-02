module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Reserve

/-! Both the inherited price and the new mirror price fit into one factor for the new index, including the two initial cases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade

open Filter Real
open scoped Topology

variable {b D ε γ c C T α₀ A B K η H : ℝ} {p j n : ℕ}

variable {k : ℕ}

theorem Reserve.step (h : Reserve T D η A B C K c γ p n H α₀) (hb : 0 ≤ B)
    (hj : 1 ≤ j) :
    B * ((2/T)^p * α₀^(j+1) + 2 * (α₀^4)^j) ≤ α₀^(j+2) := by
  have h₁ := mul_le_mul_of_nonneg_right h.transfer (pow_nonneg h.pos.le (j+1))
  rw [← pow_succ'] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h.residual (pow_nonneg h.pos.le (j+2))
  rw [one_mul,mul_assoc (4*B),← pow_succ'] at h₂
  have h₃ := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one h.pos.le h.unit (show j+2+1 ≤ 4*j by omega))
    (show 0 ≤ 4*B by positivity)
  rw [← pow_mul]
  linarith only [h₁,h₂,h₃]

theorem Reserve.charge (h : Reserve T D η A B C K c γ p n H α₀) (hA : 1 ≤ A)
    (hk : 0 < k) :
    A*α₀^k ≤ (T^(-D))^k := by
  have ha := zero_le_one.trans hA
  refine (mul_le_mul_of_nonneg_right (le_self_pow₀ hA hk.ne') (pow_nonneg h.pos.le k)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg ha h.pos.le) h.root _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end
