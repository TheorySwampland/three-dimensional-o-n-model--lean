module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Kernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! A unit Cauchy circle dominates the derivative by the same
integrable weight as the kernel on a larger ball. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist

open Metric Complex Filter MeasureTheory
open scoped Topology

variable {a : ℝ → ℂ} {n : ℕ}

theorem Moderate.entire (h : Moderate a) (hn : 0 < n) :
    Differentiable ℂ (test a n) := by
  obtain ⟨ha,B,hp,hB⟩ := h
  let F (z : ℂ) (x : ℝ) := kernel z x * a (x/n)
  have hc (z : ℂ) : Continuous (F z) := by unfold F kernel; fun_prop
  have hd (x : ℝ) : Differentiable ℂ (fun z => F z x) := by unfold F kernel; fun_prop
  have hi : Differentiable ℂ (fun z => ∫ x : ℝ, F z x) := by
    intro z
    let R := ‖z‖ + 2
    let C := Real.exp (2*R^2+B+B^2)
    let b (x : ℝ) := Real.exp (-(1/4)*x^2) * C
    have hb : Integrable b := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)).mul_const C
    have he : Integrable (F z) := hb.mono' (hc z).aestronglyMeasurable
      (.of_forall fun x => dominate hp hB hn x (by unfold R; linarith))
    have hs (x : ℝ) (w : ℂ) (hw : w ∈ ball z 1) : ‖deriv (fun u => F u x) w‖ ≤ b x := by
      rw [← div_one (b x)]
      refine norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (hd x).diffContOnCl ?_
      intro u hu
      apply dominate hp hB hn
      unfold R
      linarith only [norm_le_norm_add_const_of_dist_le (dist_triangle u w z),mem_sphere.mp hu,mem_ball.mp hw]
    have hm : AEStronglyMeasurable (fun x => deriv (fun u => F u x) z) := by
      apply Continuous.aestronglyMeasurable
      have hd' (x : ℝ) : deriv (fun u => F u x) z =
          kernel z x * ((-1:ℂ) * (2 * ((x:ℂ)-z)^1 * (-1))) * a (x/n) := by
        have hv := (((((hasDerivAt_id' z).const_sub (x:ℂ)).pow 2).neg).cexp).mul_const (a (x/n))
        refine hv.deriv.trans ?_
        simp [kernel,Pi.pow_apply]
      simp_rw [hd']
      unfold kernel
      fun_prop
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F)
      (F' := fun w x => deriv (fun u => F u x) w) (ball_mem_nhds z one_pos)
      (.of_forall fun w => (hc w).aestronglyMeasurable) he hm (.of_forall hs) hb
      (.of_forall fun x w _ => (hd x w).hasDerivAt)).2.differentiableAt
  rw [show test a n = fun z => ∫ x : ℝ, F (n*z) x from funext (test_eq a hn)]
  exact hi.comp (differentiable_id.const_mul _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist
