module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two local factors may be measured in the same graph, even when
their supports overlap. They retain their separate window scales. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price

open Stress.Fixed Real Set

variable {D : Finset Site} {a : Site → ℝ} {X Y H : Observable} {r s C L M : ℝ}

private theorem product_exp (x y : ℝ) (r s : ℝ) :
    exp (|x|/r) * exp (|y|/s) ≤ exp (2/r*|x|) + exp (2/s*|y|) := by
  rw [← exp_add,div_mul_eq_mul_div,div_mul_eq_mul_div, mul_div_assoc,mul_div_assoc]
  rcases le_total (|x|/r) (|y|/s) with h | h
  · exact (exp_le_exp.mpr (show |x|/r + |y|/s ≤ 2*(|y|/s) by linarith only [h])).trans
      (le_add_of_nonneg_left (exp_pos _).le)
  exact (exp_le_exp.mpr (show |x|/r + |y|/s ≤ 2*(|x|/r) by linarith only [h])).trans
    (le_add_of_nonneg_right (exp_pos _).le)

theorem Exponential.mixed (h : Exponential D a X r C) (k : Exponential D a Y s L)
    (hH : IsBoundedObservable H) (hm : 0 ≤ M)
    (hh : ∀ σ, |H σ| ≤ M * (r * exp (|X σ|/r)) * (s * exp (|Y σ|/s))) :
    mean D a (fun σ => |H σ|) ≤ M*r*s*(C+L) := by
  have hr := h.range.1
  have hs := k.range.1
  have hx := envelope_bounded h.bounded r
  have hy := envelope_bounded k.bounded s
  refine (mean_mono D a hH.abs ((hx.add hy).smul (M*r*s)) ?_).trans ?_
  · intro σ
    refine (hh σ).trans ?_
    change _ ≤ M*r*s*(exp (2/r * |X σ|) + exp (2/s * |Y σ|))
    exact le_trans (by exact le_of_eq (by ring) :
      M * (r * exp (|X σ|/r)) * (s * exp (|Y σ|/s)) ≤
        M*r*s*(exp (|X σ|/r) * exp (|Y σ|/s)))
      (mul_le_mul_of_nonneg_left (product_exp _ _ _ _) (by positivity))
  rw [mean_smul,mean_add D a hx hy]
  exact mul_le_mul_of_nonneg_left (add_le_add h.bound k.bound) (by positivity)

theorem Exponential.remove (h : Exponential D a X r C) (k : Exponential D a Y s L)
    (hH : IsBoundedObservable H) (hm : 0 ≤ M)
    (hh : ∀ σ, |H σ| ≤ M * |X σ| * |exp (-Y σ) - 1|) :
    mean D a (fun σ => |H σ|) ≤ M*r*s*(C+L) := by
  refine h.mixed k hH hm fun σ => (hh σ).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (linear_le h.range.1 _) hm) ?_ (abs_nonneg _)
      (mul_nonneg hm (mul_nonneg h.range.1.le (exp_pos _).le)))
  simpa only [abs_neg] using increment_le k.range (-Y σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price
