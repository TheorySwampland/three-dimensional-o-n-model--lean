module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip.Allowance.Base

/-! One adjustable linear slope absorbs the perturbation. Quadratic control is needed only in the compact core. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip

open Strip

theorem allowance {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ D : ℝ → ℝ, (∀ t, |D t| ≤ δ) →
      (∀ t, |t| ≤ 1 → |deriv D t| ≤ δ ∧ |deriv (deriv D) t| ≤ δ ∧
        DifferentiableAt ℝ D t ∧ DifferentiableAt ℝ (deriv D) t) →
      ∃ b : ℝ, |b| ≤ ε ∧ ∀ t, D t ≤ D 0 + b*base t + ε * base t^2 := by
  obtain ⟨c,hc,C,hC,hs⟩ := disk_scale
  let δ := min (ε/4) (ε*c^2/(6+4*C))
  have hd : 0 < δ := by unfold δ; positivity
  have hp : δ*(6+4*C) ≤ ε*c^2 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have h₆ : 6*δ ≤ ε*c^2 := by nlinarith only [hp,mul_nonneg hd.le hC]
  refine ⟨δ,hd,?_⟩
  intro D hD h
  let b := 4*deriv D 0
  have hb : |b| ≤ 4*δ := by
    unfold b
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact mul_le_mul_of_nonneg_left (h 0 (by simp)).1 (by norm_num)
  refine ⟨b,hb.trans (by linarith only [show δ ≤ ε/4 from min_le_left ..]),fun t => ?_⟩
  by_cases ht : |t| ≤ 1
  · obtain ⟨h₁,h₂⟩ := (hs t).1 ht
    have hv := error_le ht (fun x hx => (h x hx).2.2.1) (fun x hx => (h x hx).2.2.2)
      (fun x hx => (h x hx).2.1)
    have hi : |b * (base t-t/4)| ≤ 4*δ*(C*t^2) := by
      rw [abs_mul]
      exact mul_le_mul hb h₂ (abs_nonneg _) (by positivity)
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2) he.le
    rw [mul_pow,sq_abs,sq_abs] at hh
    rw [show deriv D 0 * t = b*(t/4) by unfold b; ring] at hv
    linarith only [(abs_le.mp hv).2,(abs_le.mp hi).1,hh,
      mul_le_mul_of_nonneg_right hp (sq_nonneg t),mul_nonneg hd.le (sq_nonneg t)]
  have hu := (hs t).2 (le_of_not_ge ht)
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hu 2) he.le
  rw [sq_abs] at hh
  have hi : |b*base t| ≤ 4*δ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg b) (abs_le.mpr (base_mem t))).trans hb
  linarith only [(abs_le.mp (hD t)).2,(abs_le.mp (hD 0)).1,(abs_le.mp hi).1,hh,h₆]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip
end
