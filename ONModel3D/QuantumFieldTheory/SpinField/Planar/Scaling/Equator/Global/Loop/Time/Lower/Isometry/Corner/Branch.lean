module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Corner.Geometry
public import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic

/-! The normalized principal square root on the corner disc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner

def base (a b : ℝ) (ζ : ℂ) : ℂ := z a 1 ζ ^ 2 + w b 1 ζ ^ 2

def P (a b : ℝ) (ζ : ℂ) : ℂ := Complex.sqrt (base a b ζ) / (distance a b:ℂ)

open scoped ComplexOrder in
@[simp] theorem P_zero {a b : ℝ} (ha : 0 < a) : P a b 0 = 1 := by
  have h : base a b 0 = ((a^2+b^2:ℝ):ℂ) := by simp [base,z,w]
  rw [P,h,Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by positivity)),Complex.ofReal_re]
  exact div_self (Complex.ofReal_ne_zero.mpr (distance_pos ha).ne')

private theorem base_real_cases {a b : ℝ} {ζ : ℂ} (ha : 0 < a) (hb : 0 < b)
    (h : (base a b ζ).im = 0) :
    0 < (base a b ζ).re ∨ (base a b ζ).re = (a^2+b^2)*(1-‖ζ‖^2) := by
  have hI : (base a b ζ).im = (2*ζ.im)*(a^2*(1+ζ.re)-b^2*(1-ζ.re)) := by
    simp only [base,Complex.add_im,pow_two,Complex.mul_im,z_re,z_im,w_re,w_im,one_mul]
    ring
  have hR : (base a b ζ).re = (a*(1+ζ.re))^2+(b*(1-ζ.re))^2-(a^2+b^2)*ζ.im^2 := by
    simp only [base,Complex.add_re,pow_two,Complex.mul_re,z_re,z_im,w_re,w_im,one_mul]
    ring
  rw [hI,mul_eq_zero] at h
  rcases h with hy | hx
  · left
    have hy' : ζ.im = 0 := (mul_eq_zero.mp hy).resolve_left (by norm_num)
    rw [hR,hy',zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
    rcases le_total 0 ζ.re with hζ | hζ
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (mul_pos ha (by linarith))) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos hb (by linarith)))
  · right
    rw [hR,norm_sq]
    linear_combination 2*ζ.re*hx

theorem base_slit {a b : ℝ} {ζ : ℂ} (ha : 0 < a) (hb : 0 < b) (hζ : ‖ζ‖ < 1) :
    base a b ζ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hi : (base a b ζ).im = 0
  · left
    rcases base_real_cases ha hb hi with h | h
    · exact h
    rw [h]
    have hn : ‖ζ‖^2 < 1 := by
      simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg ζ) zero_le_one).2 hζ
    exact mul_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg _)) (sub_pos.mpr hn)
  · exact Or.inr hi

theorem continuousOn_P {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (P a b) (Metric.closedBall 0 1) := by
  intro ζ hζ
  have hbase : Continuous (base a b) := by unfold base z w; fun_prop
  rw [Metric.mem_closedBall,dist_zero_right] at hζ
  have hbnd : 0 ≤ (base a b ζ).re ∨ (base a b ζ).im ≠ 0 := by
    by_cases hi : (base a b ζ).im = 0
    · left
      rcases base_real_cases ha hb hi with h | h
      · exact h.le
      rw [h]
      have hn : ‖ζ‖^2 ≤ 1 := by
        simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg ζ) zero_le_one).2 hζ
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hn)
    · exact Or.inr hi
  exact (((Complex.continuousAt_sqrt hbnd).comp hbase.continuousAt).div_const
    (distance a b:ℂ)).continuousWithinAt

theorem differentiableOn_P {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    DifferentiableOn ℂ (P a b) (Metric.ball 0 1) := by
  intro ζ hζ
  have hbase : DifferentiableAt ℂ (base a b) ζ := by unfold base z w; fun_prop
  rw [Metric.mem_ball,dist_zero_right] at hζ
  exact (((Complex.differentiableAt_sqrt (base_slit ha hb hζ)).comp ζ hbase).div_const
    (distance a b:ℂ)).differentiableWithinAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner
end
