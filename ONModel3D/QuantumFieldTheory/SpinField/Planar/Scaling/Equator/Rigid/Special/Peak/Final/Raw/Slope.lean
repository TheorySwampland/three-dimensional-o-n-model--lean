module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Halving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Choose one normalized slope throughout the small curvature band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Real Set

namespace Raw

theorem slope {f : ℝ → ℝ} {C z a : ℝ} (hc : 0 ≤ C) (hz : 0 ≤ z)
    (ha : a ∈ Ioc 0 1) (h₁ : |f 1| ≤ C*z)
    (h : ∀ s ∈ Icc a 1, ∀ t ∈ Icc a s, s/2 ≤ t →
      |f s/s-f t/t| ≤ C*z*s^(3/4:ℝ)) :
    ∃ b : ℝ, |b| ≤ 100*C ∧ ∀ s ∈ Icc a 1,
      |f s-z*(b*s)| ≤ 100*C*z*s^(7/4:ℝ) := by
  let d := f a/a
  have he := halving (g := fun s => f s/s) (mul_nonneg hc hz) ha.1 h
  have hm := he 1 ⟨ha.2,le_rfl⟩
  rw [div_one,one_rpow,mul_one,abs_sub_comm] at hm
  have hd : |d| ≤ 100*C*z := by
    have ht := abs_sub_le d (f 1) 0
    rw [sub_zero,sub_zero] at ht
    unfold d at *
    linarith only [ht,hm,h₁,mul_nonneg hc hz]
  have hb : ∃ b, |b| ≤ 100*C ∧ z*b = d := by
    rcases hz.eq_or_lt with hz|hz
    · rw [← hz,mul_zero] at hd
      exact ⟨0,by rw [abs_zero]; positivity,by rw [mul_zero,abs_nonpos_iff.mp hd]⟩
    exact ⟨d/z,by rw [abs_div,abs_of_pos hz,div_le_iff₀ hz]; exact hd,
      mul_div_cancel₀ _ hz.ne'⟩
  obtain ⟨b,hb,hz'⟩ := hb
  refine ⟨b,hb,?_⟩
  intro s hs
  have hp := ha.1.trans_le hs.1
  rw [← mul_assoc z,hz',show f s-d*s = (f s/s-d)*s by
    rw [sub_mul,div_mul_cancel₀ _ hp.ne'],abs_mul,abs_of_pos hp,
    show (7/4:ℝ) = 3/4+1 by norm_num,rpow_add hp,rpow_one,← mul_assoc (100*C*z)]
  exact mul_le_mul_of_nonneg_right ((he s hs).trans
    (mul_le_mul_of_nonneg_right (by linarith only [mul_nonneg hc hz]) (by positivity))) hp.le

end Raw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
