module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Bound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A square-root bound for the change of radii suffices. On
the rapidity line this amounts to half-exponential growth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log

open Real Set Filter
open scoped Topology

variable {a f : ℝ → ℂ} {K R d : ℝ}

theorem growth (hf : Continuous f) (hk : 1 < K) (hr : 0 < R)
    (h : ∀ x : ℝ, R ≤ |x| → ‖K • f (2*x) - f x‖ ≤ √|x|) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B + √|x| / (K-1) := by
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-(2*R)) (2*R)).Nonempty from ⟨0,by constructor <;> linarith⟩)
    hf.norm.continuousOn
  refine ⟨‖f z‖,norm_nonneg _,fun x => ?_⟩
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-|x|) |x|).Nonempty from ⟨x,abs_le.mp le_rfl⟩) hf.norm.continuousOn
  refine (hm (show x ∈ Icc (-|x|) |x| from abs_le.mp le_rfl)).trans ?_
  have hp := sub_pos.mpr hk
  by_cases hu : |y| ≤ 2*R
  · exact (hz (abs_le.mp hu)).trans (le_add_of_nonneg_right (by positivity))
  have he : R ≤ |y/2| := by rw [abs_div,show |(2:ℝ)| = 2 by norm_num]; linarith
  have hh : |y/2| ≤ |x| := by
    rw [abs_div,show |(2:ℝ)| = 2 by norm_num]
    linarith only [abs_le.mpr hy,abs_nonneg x]
  have ht := (h (y/2) he).trans (sqrt_le_sqrt hh)
  rw [mul_div_cancel₀ _ two_ne_zero] at ht
  have hv := norm_sub_norm_le (K • f y) (f (y/2))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hk)] at hv
  have hw : ‖f (y/2)‖ ≤ ‖f y‖ := hm (show y/2 ∈ Icc (-|x|) |x| from abs_le.mp hh)
  refine le_trans ((le_div_iff₀ hp).mpr ?_) (le_add_of_nonneg_left (norm_nonneg _))
  linarith only [ht,hv,hw]

theorem bound (ha : Continuous a) (hd : 0 < d) (hr : 0 < R)
    (h : ∀ x : ℝ, R ≤ |x| → ‖change a d x‖ ≤ √|x|) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, ‖a t‖ ≤ B * exp (|t|/2) := by
  have hk := one_lt_rpow (by norm_num : (1:ℝ) < 2) hd
  obtain ⟨B,hp,hB⟩ := growth (ha.comp Real.continuous_arsinh) hk hr h
  have hv := sub_pos.mpr hk
  refine ⟨B + 1/((2:ℝ)^d-1),by positivity,fun t => ?_⟩
  have hh := hB (sinh t)
  rw [Function.comp_apply,arsinh_sinh] at hh
  have he : √|sinh t| ≤ exp (|t|/2) := by
    rw [sqrt_le_iff,abs_sinh,Real.sinh_eq,pow_two,← Real.exp_add,add_halves]
    exact ⟨(exp_pos _).le,by linarith only [(exp_pos |t|).le,(exp_pos (-|t|)).le]⟩
  rw [add_mul,one_div,inv_mul_eq_div]
  exact hh.trans (add_le_add (le_mul_of_one_le_right hp (Real.one_le_exp (by positivity)))
    (div_le_div_of_nonneg_right he hv.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log
end
