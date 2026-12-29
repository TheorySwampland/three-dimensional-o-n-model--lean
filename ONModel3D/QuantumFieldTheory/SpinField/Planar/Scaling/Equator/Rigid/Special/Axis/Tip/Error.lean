module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip.Local

/-! Transport the perturbation estimates through the lower boundary without any loss depending on the interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip

open Filter

variable {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b)
include ha hb

theorem local_abs (t : ℝ) : |logRate a b t| ≤ |t| := by
  have hp := Real.exp_pos t
  have hm := add_pos ha hb
  have hc := center_pos ha hb hp
  rw [logRate_eq ha hb]
  rcases le_total 0 t with h | h
  · have ht := Real.one_le_exp_iff.mpr h
    have lo : 1 ≤ center a b (Real.exp t) := by
      rw [center,le_div_iff₀ hm,one_mul]
      exact add_le_add (le_mul_of_one_le_right ha.le ht) le_rfl
    have hi : center a b (Real.exp t) ≤ Real.exp t := by
      rw [center,div_le_iff₀ hm]
      nlinarith only [mul_le_mul_of_nonneg_left ht hb.le]
    have hu := Real.log_le_log hc hi
    rw [Real.log_exp] at hu
    rw [abs_of_nonneg h,abs_le]
    constructor <;> linarith only [hu,Real.log_nonneg lo]
  have ht := Real.exp_le_one_iff.mpr h
  have lo : Real.exp t ≤ center a b (Real.exp t) := by
    rw [center,le_div_iff₀ hm]
    nlinarith only [mul_le_mul_of_nonneg_left ht hb.le]
  have hi : center a b (Real.exp t) ≤ 1 := by
    rw [center,div_le_iff₀ hm,one_mul]
    exact add_le_add (mul_le_of_le_one_right ha.le ht) le_rfl
  have hl := Real.log_le_log hp lo
  rw [Real.log_exp] at hl
  rw [abs_of_nonpos h,abs_le]
  constructor <;> linarith only [hl,Real.log_nonpos hc.le hi]

theorem compose_error {D : ℝ → ℝ}
    (hD : ∀ s, |D s| ≤ δ ∧ |deriv D s| ≤ δ ∧ |deriv (deriv D) s| ≤ δ ∧
      DifferentiableAt ℝ D s ∧ DifferentiableAt ℝ (deriv D) s) (t : ℝ) :
    let U := D ∘ logRate a b
    |deriv U t| ≤ δ ∧ |deriv (deriv U) t| ≤ δ+δ ∧
      DifferentiableAt ℝ U t ∧ DifferentiableAt ℝ (deriv U) t := by
  intro U
  let f := logRate a b
  have hf : Differentiable ℝ f := (logRate_smooth ha hb).differentiable (by simp)
  have hg := (contDiff_infty_iff_deriv.mp (logRate_smooth ha hb)).2.differentiable (by simp)
  have hu : deriv U = fun x => deriv D (f x) * deriv f x :=
    funext fun x => deriv_comp x (hD (f x)).2.2.2.1 (hf x)
  have hl := local_rate ha hb t
  obtain ⟨_,h₁,h₂,hd,hd'⟩ := hD (f t)
  have hc := (hd'.hasDerivAt.comp t (hf t).hasDerivAt).mul (hg t).hasDerivAt
  refine ⟨?_,?_,hd.comp t (hf t),hu.symm ▸ hc.differentiableAt⟩
  · rw [hu,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hl.1).trans h₁
  rw [hu]
  refine (congrArg abs hc.deriv).le.trans ?_
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) hl.1).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hl.1).trans h₂)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hl.2).trans h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip
end
