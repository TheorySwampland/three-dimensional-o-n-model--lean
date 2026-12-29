module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip.Allowance.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Multiplier.Packet

/-! Positive slope in the compact core and separation of the two tails in the strip coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip

open Set Strip
open scoped ContDiff

private theorem smooth_base : ContDiff ℝ ∞ base := by
  unfold base
  fun_prop (disch := intros; positivity)

private theorem base_deriv (t : ℝ) :
    deriv base t = Real.exp (t/2) / (Real.exp (t/2)+1)^2 := by
  have h := ((hasDerivAt_id' t).div_const 2).exp
  refine ((h.sub_const 1).div (h.add_const 1) (by positivity)).deriv.trans ?_
  field_simp
  ring

theorem disk_scale :
    ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ t : ℝ,
      (|t| ≤ 1 → c*|t| ≤ |base t| ∧ |base t - t/4| ≤ C*t^2) ∧
      (1 ≤ |t| → c ≤ |base t|) := by
  have hp (t : ℝ) : 0 < deriv base t := by rw [base_deriv]; positivity
  have h₁ := (contDiff_infty_iff_deriv.mp smooth_base).2
  have h₂ := h₁.continuous_deriv (by simp)
  have hi : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by simp
  obtain ⟨u,_,hu⟩ := isCompact_Icc.exists_isMinOn ⟨_,hi⟩ h₁.continuous.continuousOn
  obtain ⟨v,_,hv⟩ := isCompact_Icc.exists_isMaxOn ⟨_,hi⟩ h₂.abs.continuousOn
  let c := deriv base u
  let C := |deriv (deriv base) v|
  have hz : base 0 = 0 := by simp [base]
  have hd : deriv base 0 = (1:ℝ)/4 := by rw [base_deriv]; norm_num
  have hf (x : ℝ) (_ : |x| ≤ 1) := smooth_base.differentiable (by simp) x
  have lower (t : ℝ) (ht : |t| ≤ 1) : c * |t| ≤ |base t| := by
    obtain ⟨s,hs,he⟩ := intermediate ht hf
    rw [hz,sub_zero] at he
    rw [he,abs_mul,abs_of_pos (hp s)]
    exact mul_le_mul_of_nonneg_right (hu (abs_le.mp (hs.trans ht))) (abs_nonneg _)
  have hm := (strictMono_of_deriv_pos hp).monotone
  refine ⟨c,hp _,C,abs_nonneg _,fun t => ⟨fun ht => ⟨lower t ht,?_⟩,?_⟩⟩
  · have he := error_le ht hf (fun x _ => h₁.differentiable (by simp) x)
      (fun _ hx => hv (abs_le.mp hx))
    simpa only [hz,sub_zero,hd,one_div,← div_eq_inv_mul] using he
  intro ht
  rcases le_abs.mp ht with h | h
  · have hx := lower 1 (by simp)
    rw [abs_one,mul_one,abs_of_nonneg (hz ▸ hm (by norm_num : (0:ℝ) ≤ 1))] at hx
    exact hx.trans ((hm h).trans (le_abs_self _))
  have hx := lower (-1) (by simp)
  have he : base (-1) ≤ 0 := (hm (by norm_num : (-1:ℝ) ≤ 0)).trans_eq hz
  rw [abs_neg,abs_one,mul_one,abs_of_nonpos he] at hx
  exact hx.trans ((neg_le_neg (hm (by linarith only [h] : t ≤ -1))).trans (neg_le_abs _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip
end
