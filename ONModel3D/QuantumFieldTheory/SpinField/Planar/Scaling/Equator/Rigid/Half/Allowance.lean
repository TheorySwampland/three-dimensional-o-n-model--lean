module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half.Norm
import Mathlib.Tactic.Ring

/-! A quadratic allowance on the diameter, with a constant of the
same size on the upper edge. Its cost is linear in the allowance and
independent of the angle or of the unperturbed norm profiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half

open MeasureTheory Set Strip

variable {f g F G : ℝ → ℝ}

def allowance := totalCost (fun u => u^2) (fun _ => 1)

theorem quadratic : Excess (fun u => u^2) (fun _ => 1) :=
  ⟨by simp, by fun_prop, by fun_prop, continuousOn_const, by simp, by norm_num⟩

theorem Excess.add (h : Excess f g) (h' : Excess F G) :
    Excess (fun u => f u + F u) (fun r => g r + G r) :=
  ⟨by rw [h.zero, h'.zero, add_zero], h.bottom.add h'.bottom, h.center.add h'.center,
    h.top.add h'.top, by rw [h.left, h'.left], by rw [h.right, h'.right]⟩

theorem Excess.mul (h : Excess f g) (b : ℝ) :
    Excess (fun u => b * f u) (fun r => b * g r) :=
  ⟨by rw [h.zero, mul_zero], continuousOn_const.mul h.bottom, contDiffAt_const.mul h.center,
    continuousOn_const.mul h.top, by rw [h.left], by rw [h.right]⟩

theorem Excess.cost_add (h : Excess f g) (h' : Excess F G) :
    totalCost (fun u => f u + F u) (fun r => g r + G r) = totalCost f g + totalCost F G := by
  have he : folded (fun u => f u + F u) = fun u => folded f u + folded F u := by
    funext u
    unfold folded
    ring
  rw [totalCost, totalCost, totalCost, he, integral_add h.diameter h'.diameter,
    integral_add h.arc h'.arc]
  ring

theorem cost_mul (b : ℝ) (f g : ℝ → ℝ) :
    totalCost (fun u => b * f u) (fun r => b * g r) = b * totalCost f g := by
  have he : folded (fun u => b * f u) = fun u => b * folded f u := by
    funext u
    unfold folded
    ring
  rw [totalCost, totalCost, he, integral_const_mul, integral_const_mul, mul_add]

theorem Excess.adjust (h : Excess f g) (N ε : ℝ) :
    Excess (fun u => N * (f u + ε * u^2)) (fun r => N * (g r + ε)) := by
  simpa only [mul_one] using (h.add (quadratic.mul ε)).mul N

theorem Excess.adjust_cost (h : Excess f g) (N ε : ℝ) :
    totalCost (fun u => N * (f u + ε * u^2)) (fun r => N * (g r + ε)) =
      N * (totalCost f g + ε * allowance) := by
  have he := h.cost_add (quadratic.mul ε)
  rw [cost_mul ε] at he
  simp only [mul_one] at he
  rw [cost_mul N, he, allowance]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half
end
