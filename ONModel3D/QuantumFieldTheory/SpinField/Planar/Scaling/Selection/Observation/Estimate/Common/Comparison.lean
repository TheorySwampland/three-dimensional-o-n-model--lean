module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Decay

/-! Scalar estimates for the three possible locations of a shell.
The two spin products use different prediction radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common

variable {B M K P R S U V Y μ γ b : ℝ}

theorem comparison (hB : 0 ≤ B) (hM : 1 ≤ M) (hK : 1 ≤ K)
    (hP : 0 ≤ P) (hR : 0 ≤ R) (hS : 0 ≤ S) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hμ : |μ| ≤ M) (hγ : |γ| ≤ 1) (hb : |b| ≤ B * P)
    (h : (μ = γ ∧ |Y-b*S| ≤ B*P*R*V) ∨
      (|μ*Y| ≤ M*(B*P*U) ∧ 1 ≤ 10000*K*R) ∨
      (γ = 0 ∧ |Y| ≤ B*(K*R)*P*U)) :
    |μ*Y - γ*b*S| ≤ 10000*B * (K*M*(S+U+V)) * (P*R) := by
  have hm : 0 < M := zero_lt_one.trans_le hM
  have hk : 0 < K := zero_lt_one.trans_le hK
  rcases h with ⟨rfl,h⟩ | ⟨hu,hr⟩ | ⟨rfl,h⟩
  · rw [mul_assoc μ b,← mul_sub,abs_mul]
    refine (mul_le_mul hμ h (abs_nonneg _) hm.le).trans ?_
    calc
      _ ≤ (10000*K) * (M*(B*P*R*(S+U+V))) := by
        apply le_trans _ (le_mul_of_one_le_left (by positivity) (by linarith))
        gcongr
        linarith
      _ = _ := by ring
  · refine (abs_sub _ _).trans ?_
    have hγ' := hγ.trans hM
    rw [abs_mul (γ*b),abs_mul γ,abs_of_nonneg hS]
    have hg := mul_le_mul (mul_le_mul hγ' hb (abs_nonneg _) hm.le) le_rfl hS
      (mul_nonneg hm.le (mul_nonneg hB hP))
    refine (add_le_add hu hg).trans ?_
    calc
      _ ≤ M * (B * P * (S+U+V)) := by
        rw [show M * (B * P * U) + M * (B * P) * S = M * (B * P * (S+U)) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hV)
          (mul_nonneg hB hP)) hm.le
      _ ≤ 10000*K*R * (M * (B * P * (S+U+V))) := le_mul_of_one_le_left (by positivity) hr
      _ = _ := by ring
  · rw [zero_mul,zero_mul,sub_zero,abs_mul]
    refine (mul_le_mul hμ h (abs_nonneg _) hm.le).trans ?_
    calc
      _ ≤ 10000 * (M*(B*(K*R)*P*(S+U+V))) := by
        apply le_trans _ (le_mul_of_one_le_left (by positivity) (by norm_num))
        gcongr
        linarith
      _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common
