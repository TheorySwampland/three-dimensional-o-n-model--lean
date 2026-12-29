module

public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! # A uniform interior bound for complex-time contractions -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc

open Metric

/-- Cauchy's estimate bounds the change of an entire contraction along any segment
at height at least `t` in the upper half-plane. -/
theorem interior_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → F} (hf : Differentiable ℂ f) (hb : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ 1)
    {t : ℝ} (ht : 0 < t) {z w : ℂ} (hz : t ≤ z.im) (hw : t ≤ w.im) :
    ‖f z - f w‖ ≤ (2/t)*‖z-w‖ := by
  have hc : Convex ℝ {v : ℂ | t ≤ v.im} := convex_halfSpace_ge Complex.imCLM.isLinear t
  refine Convex.norm_image_sub_le_of_norm_deriv_le (fun v _ => hf v) ?_ hc hw hz
  intro v hv
  have hvi : t ≤ v.im := hv
  rw [show (2:ℝ)/t = 1/(t/2) by rw [div_div_eq_mul_div,one_mul]]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos ht) hf.diffContOnCl ?_
  intro u hu
  apply hb
  have hi := (le_abs_self ((v-u).im)).trans (Complex.abs_im_le_norm (v-u))
  rw [Complex.sub_im,← dist_eq_norm,dist_comm,mem_sphere.mp hu] at hi
  linarith only [ht,hvi,hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc
