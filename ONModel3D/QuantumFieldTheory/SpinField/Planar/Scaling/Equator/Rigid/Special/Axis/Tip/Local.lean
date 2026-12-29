module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip.Flow

/-! Express derivatives by the interval share and its complementary share. Both estimates hold on the entire lower boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
include ha hb

private def share (a b t : ℝ) := a*Real.exp t / (a*Real.exp t+b)

private theorem share_mem (t : ℝ) : share a b t ∈ Set.Ioo (0:ℝ) 1 := by
  unfold share
  refine ⟨by positivity,?_⟩
  rw [div_lt_iff₀ (by positivity),one_mul]
  exact lt_add_of_pos_right _ hb

private theorem share_diff (t : ℝ) :
    HasDerivAt (share a b) (share a b t*(1-share a b t)) t := by
  have hd := (Real.hasDerivAt_exp t).const_mul a
  convert! hd.div (hd.add_const b) (by positivity) using 1
  unfold share
  field_simp

private theorem rate_d (t : ℝ) : deriv (logRate a b) t = 1 - 2*share a b t := by
  have hc := ((((Real.hasDerivAt_exp t).const_mul a).add_const b).div_const (a+b)).log
    (by positivity)
  have hp := (hasDerivAt_id' t).sub (hc.const_mul 2)
  rw [show logRate a b = _ from funext (logRate_eq ha hb)]
  refine hp.deriv.trans ?_
  unfold share
  field_simp

private theorem bend_d (t : ℝ) :
    deriv (bend a b) t = (a⁻¹+b⁻¹) * (share a b t*(1-share a b t)) := by
  have hp := ((Real.hasDerivAt_exp t).sub_const 1).div
    (((Real.hasDerivAt_exp t).const_mul a).add_const b) (by positivity)
  refine hp.deriv.trans ?_
  unfold share
  field_simp
  ring

theorem local_rate (t : ℝ) :
    |deriv (logRate a b) t| ≤ 1 ∧ |deriv (deriv (logRate a b)) t| ≤ 1 := by
  have hr := share_mem ha hb t
  have hp := (hasDerivAt_const t (1:ℝ)).sub ((share_diff ha hb t).const_mul 2)
  rw [show deriv (logRate a b) = _ from funext (rate_d ha hb)]
  erw [hp.deriv]
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [hr.1,hr.2]

theorem local_bend (t : ℝ) :
    |deriv (bend a b) t| ≤ a⁻¹+b⁻¹ ∧ |deriv (deriv (bend a b)) t| ≤ a⁻¹+b⁻¹ := by
  obtain ⟨hl,hu⟩ := share_mem ha hb t
  have hr := share_diff ha hb t
  have hp := (hr.mul (hr.const_sub 1)).const_mul (a⁻¹+b⁻¹)
  let r := share a b t
  have hr₁ : |r*(1-r)| ≤ 1 := by
    have h₀ : 0 < r := hl
    have h₁ : r < 1 := hu
    rw [abs_of_pos (mul_pos h₀ (sub_pos.mpr h₁))]
    exact (mul_le_of_le_one_right h₀.le (sub_le_self _ h₀.le)).trans h₁.le
  have hr₂ : |1-2*r| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hq := (mul_le_of_le_one_right (abs_nonneg (r*(1-r))) hr₂).trans hr₁
  rw [← abs_mul] at hq
  have hB : 0 < a⁻¹+b⁻¹ := by positivity
  erw [show deriv (bend a b) = _ from funext (bend_d ha hb),hp.deriv,
    abs_mul,abs_of_pos hB,abs_mul (a⁻¹+b⁻¹),abs_of_pos hB]
  refine ⟨mul_le_of_le_one_right hB.le hr₁, mul_le_of_le_one_right hB.le ?_⟩
  convert! hq using 2
  unfold r
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip
end
